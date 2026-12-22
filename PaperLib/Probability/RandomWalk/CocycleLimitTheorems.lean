/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.AdditiveCocycle

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.StrongLaw

/-!
# Breiman's Ergodic Theorem and Benoist–Quint Cocycle Law of Large Numbers

Uniform-over-starting-point and almost-sure ergodic and law-of-large-numbers theorems for random
walks on compact spaces and continuous additive cocycles under standard Lean axioms, without
assuming second-countability or local compactness of the acting monoid `G`:

1. **Prefix-product conditional expectations and fourth-moment martingale bounds**: conditional
   expectation identities along cylinder filtrations on `(ℕ → G, Measure.infinitePi (fun _ ↦ μ))`
   and `L²` / `L⁴` bounds for bounded martingale differences.
2. **Breiman's ergodic theorem (`ProbabilityTheory.breiman_ergodic_ae_and_iSup_L1`)**: under
   `HasUniqueActionStationaryProb μ X` on a compact Hausdorff second-countable space `X`,
   empirical averages `(l : ℝ)⁻¹ * ∑_{k < l} f (walkTrajectory ω x k)` converge `P`-a.e. and
   uniformly over `x : X` in `L¹(P)` to `∫ f ∂ν` for every `f : C(X, ℝ)`.
3. **Benoist–Quint Law of Large Numbers (`ProbabilityTheory.cocycle_lln_ae_and_iSup_L1`)**: for an
   `L¹(μ)`-bounded continuous additive cocycle `c` under unique stationarity,
   `(l : ℝ)⁻¹ * c (prefixProd ω l) x` converges `P`-a.e. and uniformly over `x : X` in `L¹(P)` to
   `cocycleLyapunovExponent μ ν c`, with pointwise a.e. and uniform `L¹` projections.

## Main declarations

* `ProbabilityTheory.breiman_ergodic_ae_and_iSup_L1`,
  `ProbabilityTheory.breiman_ergodic_ae_tendsto`,
  `ProbabilityTheory.breiman_ergodic_tendsto_iSup_L1`: Breiman's ergodic theorem on compact
  spaces.
* `ProbabilityTheory.cocycle_lln_ae_and_iSup_L1`,
  `ProbabilityTheory.cocycle_lln_ae_tendsto`,
  `ProbabilityTheory.cocycle_lln_tendsto_iSup_L1`: Benoist–Quint Law of Large Numbers for
  continuous additive cocycles.

## References

* Constantin Kogler, Tassilo Schwarz, Samuel Kittle, *Optimal Initialization in Depth: Lyapunov
  Initialization and Limit Theorems for Deep Leaky ReLU Networks*, arXiv:2602.10949 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Cylinder Filtration and Conditional Expectations on Infinite Product Spaces -/

section PrefixProductFiltration

private def prefixFiltration {G : Type*} [MeasurableSpace G] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → G)) where
  seq k := ⨆ j < k, MeasurableSpace.comap (fun ω : ℕ → G ↦ ω j) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun j hj ↦ ⟨j, lt_of_lt_of_le hj hmn, le_rfl⟩
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma measurable_eval_prefixFiltration {G : Type*} [MeasurableSpace G] {j k : ℕ}
    (hjk : j < k) :
    Measurable[prefixFiltration (G := G) k] (fun ω : ℕ → G ↦ ω j) :=
  (comap_measurable (fun ω : ℕ → G ↦ ω j)).mono (le_iSup₂ (f := fun j (_ : j < k) ↦
    MeasurableSpace.comap (fun ω : ℕ → G ↦ ω j) inferInstance) j hjk) le_rfl

private lemma measurable_walkTrajectory_prefixFiltration {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (x₀ : X) (k : ℕ) :
    Measurable[prefixFiltration (G := G) k] (fun ω : ℕ → G ↦ walkTrajectory ω x₀ k) := by
  induction k with
  | zero => simp only [walkTrajectory_zero]; exact measurable_const
  | succ k ih =>
    simp only [walkTrajectory_succ]
    exact (measurable_action_uncurry (G := G) (X := X)).comp
      ((measurable_eval_prefixFiltration (Nat.lt_succ_self k)).prodMk
        (ih.mono ((prefixFiltration (G := G)).mono (Nat.le_succ k)) le_rfl))

private lemma stronglyMeasurable_step_comp_prefixFiltration {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X]
    {F : G → X → ℝ} (hF : Measurable (Function.uncurry F)) (x₀ : X) (k : ℕ) :
    StronglyMeasurable[prefixFiltration (G := G) (k + 1)]
      (fun ω : ℕ → G ↦ F (ω k) (walkTrajectory ω x₀ k)) :=
  (hF.comp ((measurable_eval_prefixFiltration (Nat.lt_succ_self k)).prodMk
    ((measurable_walkTrajectory_prefixFiltration x₀ k).mono
      ((prefixFiltration (G := G)).mono (Nat.le_succ k)) le_rfl))).stronglyMeasurable

private lemma indep_eval_prefixFiltration {G : Type*} [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → G ↦ ω k) inferInstance)
      (prefixFiltration (G := G) k) (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hi : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → G ↦ ω i) inferInstance)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    have hfun : iIndepFun (fun i (ω : ℕ → G) ↦ ω i) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (g : G) ↦ g) fun _ ↦ measurable_id
    simpa only [iIndepFun] using hfun.iIndep
  have hind := indep_iSup_of_disjoint (μ := Measure.infinitePi (fun _ : ℕ ↦ μ))
    (m := fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → G ↦ ω i) inferInstance)
    (fun i ↦ (measurable_pi_apply i).comap_le) hi
    (S := {k}) (T := {j : ℕ | j < k}) (by rw [Set.disjoint_singleton_left]; simp)
  have hL : (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → G ↦ ω i) inferInstance) =
      MeasurableSpace.comap (fun ω : ℕ → G ↦ ω k) inferInstance := by simp
  have hR : (⨆ j ∈ {j : ℕ | j < k}, MeasurableSpace.comap (fun ω : ℕ → G ↦ ω j) inferInstance) =
      prefixFiltration (G := G) k := by
    change (⨆ j ∈ {j : ℕ | j < k}, _) = ⨆ j < k, _
    simp only [Set.mem_ofPred_eq]
  rw [hL, hR] at hind
  exact hind

private lemma integrable_step_of_bound {G X : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G) [IsProbabilityMeasure μ]
    {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : G → ℝ} (hB_int : Integrable B μ)
    (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B g) (x₀ : X) (k : ℕ) :
    Integrable (fun ω : ℕ → G ↦ Δ (ω k) (walkTrajectory ω x₀ k))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hB' : Integrable B (P.map (fun ω : ℕ → G ↦ ω k)) := by
    dsimp only [P]
    rw [Measure.infinitePi_map_eval]
    exact hB_int
  have hB_comp : Integrable (fun ω : ℕ → G ↦ B (ω k)) P :=
    hB'.comp_measurable (measurable_pi_apply k)
  refine hB_comp.mono' ((hΔ.comp ((measurable_pi_apply k).prodMk
    (measurable_walkTrajectory x₀ k))).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using hΔ_bdd (ω k) (walkTrajectory ω x₀ k)

private lemma condExp_prefix_step_eq {G X : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G) [IsProbabilityMeasure μ]
    {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : G → ℝ} (hB_int : Integrable B μ)
    (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B g) (x₀ : X) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ))[fun ω : ℕ → G ↦ Δ (ω k) (walkTrajectory ω x₀ k) |
      prefixFiltration (G := G) k] =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ μ)]
      fun ω ↦ ∫ g, Δ g (walkTrajectory ω x₀ k) ∂μ := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((prefixFiltration (G := G)).le k) (measurable_walkTrajectory_prefixFiltration x₀ k)
    (measurable_pi_apply k) (indep_eval_prefixFiltration μ k)
    (hΔ.comp measurable_swap).stronglyMeasurable
    (integrable_step_of_bound μ hΔ hB_int hΔ_bdd x₀ k)
  refine hcond.trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Measure.infinitePi_map_eval]
  rfl

private lemma integral_abs_le_sqrt_of_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hZ_int : Integrable (fun ω ↦ |Z ω|) P) (hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P)
    (hZ2_le : ∫ ω, Z ω ^ 2 ∂P ≤ c ^ 2) :
    ∫ ω, |Z ω| ∂P ≤ c := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have h2_eq : ∫ ω, Z ω ^ 2 ∂P = 0 :=
      le_antisymm (by simpa using hZ2_le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2_ae : (fun ω ↦ Z ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hZ2_int).mp h2_eq
    have habs_ae : (fun ω ↦ |Z ω|) =ᵐ[P] 0 :=
      h2_ae.mono fun ω hω ↦ by simp only [Pi.zero_apply, sq_eq_zero_iff] at hω ⊢; simp [hω]
    rw [integral_congr_ae habs_ae]
    exact le_of_eq (integral_zero Ω ℝ)
  · have h_amgm (ω : Ω) : |Z ω| ≤ c / 2 + (2 * c)⁻¹ * Z ω ^ 2 := by
      rw [← div_eq_inv_mul, ← sub_nonneg,
        show c / 2 + Z ω ^ 2 / (2 * c) - |Z ω| = (c - |Z ω|) ^ 2 / (2 * c) by
          rw [← sq_abs (Z ω)]; field_simp [hc_pos.ne']; ring]
      exact div_nonneg (sq_nonneg _) (by positivity)
    have hle := integral_mono hZ_int ((integrable_const (c / 2)).add (hZ2_int.const_mul _)) h_amgm
    change ∫ ω, |Z ω| ∂P ≤ ∫ ω, c / 2 + (2 * c)⁻¹ * Z ω ^ 2 ∂P at hle
    rw [integral_add (integrable_const _) (hZ2_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hle
    have hcancel : (2 * c)⁻¹ * ∫ ω, Z ω ^ 2 ∂P ≤ c / 2 := by
      calc (2 * c)⁻¹ * ∫ ω, Z ω ^ 2 ∂P ≤ (2 * c)⁻¹ * c ^ 2 :=
            mul_le_mul_of_nonneg_left hZ2_le (by positivity)
        _ = c / 2 := by field_simp [hc_pos.ne']
    linarith

private lemma integral_prefix_mul_step_eq_zero {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G)
    [IsProbabilityMeasure μ] {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : G → ℝ}
    (hB_int : Integrable B μ) (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B g)
    (hΔ_zero : ∀ y : X, ∫ g, Δ g y ∂μ = 0) (x₀ : X) (k : ℕ) {H : (ℕ → G) → ℝ}
    (hH_sm : StronglyMeasurable[prefixFiltration (G := G) k] H)
    (hH_int : Integrable (fun ω ↦ H ω * Δ (ω k) (walkTrajectory ω x₀ k))
      (Measure.infinitePi (fun _ : ℕ ↦ μ))) :
    ∫ ω, H ω * Δ (ω k) (walkTrajectory ω x₀ k) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) = 0 := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hpull : P[fun ω ↦ H ω * Δ (ω k) (walkTrajectory ω x₀ k) | prefixFiltration (G := G) k]
      =ᵐ[P] fun ω ↦ H ω * (P[fun ω' ↦ Δ (ω' k) (walkTrajectory ω' x₀ k) |
        prefixFiltration (G := G) k]) ω :=
    condExp_mul_of_stronglyMeasurable_left hH_sm hH_int
      (integrable_step_of_bound μ hΔ hB_int hΔ_bdd x₀ k)
  have hce0 : P[fun ω' ↦ Δ (ω' k) (walkTrajectory ω' x₀ k) | prefixFiltration (G := G) k]
      =ᵐ[P] 0 :=
    (condExp_prefix_step_eq μ hΔ hB_int hΔ_bdd x₀ k).trans (.of_forall fun ω ↦ hΔ_zero _)
  have h0 : P[fun ω ↦ H ω * Δ (ω k) (walkTrajectory ω x₀ k) | prefixFiltration (G := G) k]
      =ᵐ[P] 0 :=
    hpull.trans (hce0.mono fun ω hω ↦ by simp [hω])
  rw [← integral_condExp (μ := P) ((prefixFiltration (G := G)).le k), integral_congr_ae h0]
  exact integral_zero (ℕ → G) ℝ

private lemma integrable_step_pow_of_const_bound {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G)
    [IsProbabilityMeasure μ] {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : ℝ}
    (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B) (x₀ : X) (k p : ℕ) :
    Integrable (fun ω : ℕ → G ↦ Δ (ω k) (walkTrajectory ω x₀ k) ^ p)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hm : Measurable (fun ω : ℕ → G ↦ Δ (ω k) (walkTrajectory ω x₀ k) ^ p) :=
    (hΔ.comp ((measurable_pi_apply k).prodMk (measurable_walkTrajectory x₀ k))).pow_const p
  refine Integrable.of_bound hm.aestronglyMeasurable (B ^ p) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd (ω k) (walkTrajectory ω x₀ k)) p

private lemma integrable_partialSum_pow_of_const_bound {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G)
    [IsProbabilityMeasure μ] {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : ℝ}
    (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B) (x₀ : X) (l p : ℕ) :
    Integrable (fun ω : ℕ → G ↦ (∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)) ^ p)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hm : Measurable (fun ω : ℕ → G ↦
      (∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)) ^ p) :=
    (Finset.measurable_sum _ fun k _ ↦
      hΔ.comp ((measurable_pi_apply k).prodMk (measurable_walkTrajectory x₀ k))).pow_const p
  refine Integrable.of_bound hm.aestronglyMeasurable (((l : ℝ) * B) ^ p) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range l, |Δ (ω k) (walkTrajectory ω x₀ k)|
      ≤ ∑ _ ∈ Finset.range l, B :=
        Finset.sum_le_sum fun k _ ↦ hΔ_bdd (ω k) (walkTrajectory ω x₀ k)
    _ = (l : ℝ) * B := by simp

private lemma integral_bounded_martingaleDiff_sq_and_pow_four {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G)
    [IsProbabilityMeasure μ] {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : ℝ}
    (hB0 : 0 ≤ B) (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B) (hΔ_zero : ∀ y : X, ∫ g, Δ g y ∂μ = 0)
    (x₀ : X) (l : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)) ^ 2
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) ≤ (l : ℝ) * B ^ 2 ∧
      ∫ ω, (∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)) ^ 4
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) ≤ 6 * B ^ 4 * (l : ℝ) * ((l : ℝ) + 1) := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let M : ℕ → (ℕ → G) → ℝ := fun l ω ↦ ∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)
  let d : ℕ → (ℕ → G) → ℝ := fun k ω ↦ Δ (ω k) (walkTrajectory ω x₀ k)
  have hd_sm (k : ℕ) : StronglyMeasurable[prefixFiltration (G := G) (k + 1)] (d k) :=
    stronglyMeasurable_step_comp_prefixFiltration hΔ x₀ k
  have hM_sm (n : ℕ) : StronglyMeasurable[prefixFiltration (G := G) n] (M n) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hd_sm k).mono
        ((prefixFiltration (G := G)).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hM_int (n p : ℕ) : Integrable (fun ω ↦ M n ω ^ p) P :=
    integrable_partialSum_pow_of_const_bound μ hΔ hΔ_bdd x₀ n p
  have hd_int (n p : ℕ) : Integrable (fun ω ↦ d n ω ^ p) P :=
    integrable_step_pow_of_const_bound μ hΔ hΔ_bdd x₀ n p
  have hM_bdd (n : ℕ) (ω : ℕ → G) : |M n ω| ≤ (n : ℝ) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range n, |d k ω|
        ≤ ∑ _ ∈ Finset.range n, B := Finset.sum_le_sum fun k _ ↦ hΔ_bdd (ω k) _
      _ = (n : ℝ) * B := by simp
  have hprod_int (n a b : ℕ) : Integrable (fun ω ↦ M n ω ^ a * d n ω ^ b) P := by
    have hm : Measurable (fun ω ↦ M n ω ^ a * d n ω ^ b) :=
      ((hM_sm n).mono ((prefixFiltration (G := G)).le n)).measurable.pow_const a |>.mul
        (((hd_sm n).mono ((prefixFiltration (G := G)).le (n + 1))).measurable.pow_const b)
    refine Integrable.of_bound hm.aestronglyMeasurable (((n : ℝ) * B) ^ a * B ^ b)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hM_bdd n ω) a)
      (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd (ω n) _) b) (pow_nonneg (abs_nonneg _) b)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) hB0) a)
  induction l with
  | zero => simp
  | succ l ih =>
    have hM_succ (ω : ℕ → G) : M (l + 1) ω = M l ω + d l ω := Finset.sum_range_succ _ l
    have hsq_exp : (fun ω ↦ M (l + 1) ω ^ 2) =
        fun ω ↦ M l ω ^ 2 + 2 * (M l ω * d l ω) + d l ω ^ 2 := by
      ext ω; rw [hM_succ ω]; ring
    have hkill1 : ∫ ω, M l ω * d l ω ∂P = 0 :=
      integral_prefix_mul_step_eq_zero μ hΔ (integrable_const B) (fun g y ↦ hΔ_bdd g y) hΔ_zero
        x₀ l (hM_sm l) (by simpa only [pow_one] using hprod_int l 1 1)
    have hdsq_le : ∫ ω, d l ω ^ 2 ∂P ≤ B ^ 2 := by
      refine (integral_mono (hd_int l 2) (integrable_const (B ^ 2)) fun ω ↦ ?_).trans_eq
        (by simp [P])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd (ω l) _) 2
    have hsq_succ : ∫ ω, M (l + 1) ω ^ 2 ∂P ≤ ((l + 1 : ℕ) : ℝ) * B ^ 2 := by
      rw [hsq_exp]
      have hi2 : Integrable (fun ω ↦ 2 * (M l ω * d l ω)) P := by
        simpa only [pow_one] using (hprod_int l 1 1).const_mul 2
      have h_add1 : ∫ ω, (M l ω ^ 2 + 2 * (M l ω * d l ω)) + d l ω ^ 2 ∂P =
          (∫ ω, M l ω ^ 2 + 2 * (M l ω * d l ω) ∂P) + ∫ ω, d l ω ^ 2 ∂P :=
        integral_add ((hM_int l 2).add hi2) (hd_int l 2)
      have h_add2 : ∫ ω, M l ω ^ 2 + 2 * (M l ω * d l ω) ∂P =
          (∫ ω, M l ω ^ 2 ∂P) + ∫ ω, 2 * (M l ω * d l ω) ∂P :=
        integral_add (hM_int l 2) hi2
      rw [h_add1, h_add2, integral_const_mul, hkill1, mul_zero, add_zero]
      push_cast
      linarith [ih.1, hdsq_le]
    have h4_exp : (fun ω ↦ M (l + 1) ω ^ 4) =
        fun ω ↦ M l ω ^ 4 + 4 * (M l ω ^ 3 * d l ω) + 6 * (M l ω ^ 2 * d l ω ^ 2) +
          4 * (M l ω * d l ω ^ 3) + d l ω ^ 4 := by
      ext ω; rw [hM_succ ω]; ring
    have hkill3 : ∫ ω, M l ω ^ 3 * d l ω ∂P = 0 :=
      integral_prefix_mul_step_eq_zero μ hΔ (integrable_const B) (fun g y ↦ hΔ_bdd g y) hΔ_zero
        x₀ l ((hM_sm l).pow 3) (by simpa only [pow_one] using hprod_int l 3 1)
    have habs_int : Integrable (fun ω ↦ |M l ω|) P :=
      (hM_int l 1).abs.congr (.of_forall fun ω ↦ by simp)
    have h_absM_le : ∫ ω, |M l ω| ∂P ≤ B * (l : ℝ) := by
      have hsq_sqrt : (Real.sqrt (l : ℝ) * B) ^ 2 = (l : ℝ) * B ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
      have hle_sqrt := integral_abs_le_sqrt_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) hB0)
        habs_int (hM_int l 2) (hsq_sqrt ▸ ih.1)
      have hsqrt_le : Real.sqrt (l : ℝ) ≤ (l : ℝ) := by
        rcases Nat.eq_zero_or_pos l with rfl | hl_pos
        · simp
        · rw [Real.sqrt_le_iff]
          exact ⟨Nat.cast_nonneg l, le_self_pow₀ (by exact_mod_cast hl_pos) (by norm_num)⟩
      calc ∫ ω, |M l ω| ∂P ≤ Real.sqrt (l : ℝ) * B := hle_sqrt
        _ = B * Real.sqrt (l : ℝ) := mul_comm _ _
        _ ≤ B * (l : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le hB0
    have h6_le : ∫ ω, 6 * (M l ω ^ 2 * d l ω ^ 2) ∂P ≤ 6 * B ^ 4 * (l : ℝ) := by
      rw [integral_const_mul]
      have h1 : ∫ ω, M l ω ^ 2 * d l ω ^ 2 ∂P ≤ ∫ ω, M l ω ^ 2 * B ^ 2 ∂P := by
        refine integral_mono (hprod_int l 2 2) ((hM_int l 2).mul_const _) fun ω ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd (ω l) _) 2
      rw [integral_mul_const] at h1
      calc 6 * ∫ ω, M l ω ^ 2 * d l ω ^ 2 ∂P
          ≤ 6 * ((∫ ω, M l ω ^ 2 ∂P) * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 6 * ((l : ℝ) * B ^ 2 * B ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ih.1 (sq_nonneg _)) (by norm_num)
        _ = 6 * B ^ 4 * (l : ℝ) := by ring
    have h4_le : ∫ ω, 4 * (M l ω * d l ω ^ 3) ∂P ≤ 4 * B ^ 4 * (l : ℝ) := by
      rw [integral_const_mul]
      have h13 : Integrable (fun ω ↦ M l ω * d l ω ^ 3) P := by
        simpa only [pow_one] using hprod_int l 1 3
      have h1 : ∫ ω, M l ω * d l ω ^ 3 ∂P ≤ ∫ ω, |M l ω| * B ^ 3 ∂P := by
        refine integral_mono h13 (habs_int.mul_const _) fun ω ↦ ?_
        calc M l ω * d l ω ^ 3 ≤ |M l ω * d l ω ^ 3| := le_abs_self _
          _ = |M l ω| * |d l ω| ^ 3 := by rw [abs_mul, abs_pow]
          _ ≤ |M l ω| * B ^ 3 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd (ω l) _) 3) (abs_nonneg _)
      rw [integral_mul_const] at h1
      calc 4 * ∫ ω, M l ω * d l ω ^ 3 ∂P
          ≤ 4 * ((∫ ω, |M l ω| ∂P) * B ^ 3) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 4 * ((B * (l : ℝ)) * B ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h_absM_le (pow_nonneg hB0 3)) (by norm_num)
        _ = 4 * B ^ 4 * (l : ℝ) := by ring
    have hd4_le : ∫ ω, d l ω ^ 4 ∂P ≤ B ^ 4 := by
      refine (integral_mono (hd_int l 4) (integrable_const (B ^ 4)) fun ω ↦ ?_).trans_eq
        (by simp [P])
      have hpow4 : d l ω ^ 4 = |d l ω| ^ 4 := by
        calc d l ω ^ 4 = (d l ω ^ 2) ^ 2 := by ring
          _ = (|d l ω| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |d l ω| ^ 4 := by ring
      rw [hpow4]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd (ω l) _) 4
    have h4_succ : ∫ ω, M (l + 1) ω ^ 4 ∂P ≤
        6 * B ^ 4 * ((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1) := by
      have hi1 := hM_int l 4
      have hi2 : Integrable (fun ω ↦ 4 * (M l ω ^ 3 * d l ω)) P := by
        simpa only [pow_one] using (hprod_int l 3 1).const_mul 4
      have hi3 := (hprod_int l 2 2).const_mul 6
      have hi4 : Integrable (fun ω ↦ 4 * (M l ω * d l ω ^ 3)) P := by
        simpa only [pow_one] using (hprod_int l 1 3).const_mul 4
      have hi5 := hd_int l 4
      rw [h4_exp]
      change ∫ ω, ((((M l ω ^ 4 + 4 * (M l ω ^ 3 * d l ω)) + 6 * (M l ω ^ 2 * d l ω ^ 2)) +
          4 * (M l ω * d l ω ^ 3)) + d l ω ^ 4) ∂P ≤ _
      have h_e1 := integral_add (((hi1.add hi2).add hi3).add hi4) hi5
      have h_e2 := integral_add ((hi1.add hi2).add hi3) hi4
      have h_e3 := integral_add (hi1.add hi2) hi3
      have h_e4 := integral_add hi1 hi2
      simp only [Pi.add_apply] at h_e1 h_e2 h_e3 h_e4
      rw [h_e1, h_e2, h_e3, h_e4, integral_const_mul, hkill3, mul_zero, add_zero]
      have hB4_nn : 0 ≤ B ^ 4 := pow_nonneg hB0 4
      have hstep_alg : 6 * B ^ 4 * (l : ℝ) * ((l : ℝ) + 1) +
          6 * B ^ 4 * (l : ℝ) + 4 * B ^ 4 * (l : ℝ) + B ^ 4 ≤
          6 * B ^ 4 * ((l : ℝ) + 1) * (((l : ℝ) + 1) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) l]
      push_cast
      linarith [ih.2, h6_le, h4_le, hd4_le, hstep_alg]
    exact ⟨hsq_succ, h4_succ⟩

end PrefixProductFiltration

/-! ### 2. Breiman's Ergodic Theorem on Compact Spaces -/

section BreimanErgodicTheorem

private lemma bounded_martingaleDiff_ae_and_L1 {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G)
    [IsProbabilityMeasure μ] {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : ℝ}
    (hB0 : 0 ≤ B) (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B) (hΔ_zero : ∀ y : X, ∫ g, Δ g y ∂μ = 0)
    (x₀ : X) :
    (∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦
        (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)) atTop (𝓝 0)) ∧
      Tendsto (fun l : ℕ ↦ ∫ ω,
        |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)|
          ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) atTop (𝓝 0) := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let M : ℕ → (ℕ → G) → ℝ := fun l ω ↦ ∑ k ∈ Finset.range l, Δ (ω k) (walkTrajectory ω x₀ k)
  let A : ℕ → (ℕ → G) → ℝ := fun l ω ↦ (l : ℝ)⁻¹ * M l ω
  have hA_meas (l : ℕ) : Measurable (A l) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      hΔ.comp ((measurable_pi_apply k).prodMk (measurable_walkTrajectory x₀ k)))
  have hmom (l : ℕ) :=
    integral_bounded_martingaleDiff_sq_and_pow_four μ hΔ hB0 hΔ_bdd hΔ_zero x₀ l
  have hA4_int (l : ℕ) : Integrable (fun ω ↦ A l ω ^ 4) P := by
    rw [show (fun ω ↦ A l ω ^ 4) = fun ω ↦ ((l : ℝ)⁻¹) ^ 4 * M l ω ^ 4 by
      ext ω; dsimp [A]; ring]
    exact (integrable_partialSum_pow_of_const_bound μ hΔ hΔ_bdd x₀ l 4).const_mul _
  have hA4_bound (l : ℕ) (hl : 1 ≤ l) : ∫ ω, A l ω ^ 4 ∂P ≤ 12 * B ^ 4 / (l : ℝ) ^ 2 := by
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    rw [show (fun ω ↦ A l ω ^ 4) = fun ω ↦ ((l : ℝ)⁻¹) ^ 4 * M l ω ^ 4 by
      ext ω; dsimp [A]; ring, integral_const_mul]
    calc ((l : ℝ)⁻¹) ^ 4 * ∫ ω, M l ω ^ 4 ∂P
        ≤ ((l : ℝ)⁻¹) ^ 4 * (6 * B ^ 4 * (l : ℝ) * ((l : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hmom l).2 (pow_nonneg (inv_nonneg.mpr hl_pos.le) 4)
      _ ≤ ((l : ℝ)⁻¹) ^ 4 * (12 * B ^ 4 * (l : ℝ) ^ 2) := by
          have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
          have hB4 : 0 ≤ B ^ 4 := pow_nonneg hB0 4
          have hl2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
          have hpoly : 6 * B ^ 4 * (l : ℝ) * ((l : ℝ) + 1) ≤ 12 * B ^ 4 * (l : ℝ) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_left hpoly (pow_nonneg (inv_nonneg.mpr hl_pos.le) 4)
      _ = 12 * B ^ 4 / (l : ℝ) ^ 2 := by field_simp [hl_pos.ne']
  have hsum_lint : ∑' l : ℕ, ∫⁻ ω, ENNReal.ofReal (A l ω ^ 4) ∂P ≠ ∞ := by
    have hsum_real : Summable (fun l : ℕ ↦ ∫ ω, A l ω ^ 4 ∂P) := by
      have hdom : Summable (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else 12 * B ^ 4 / (l : ℝ) ^ 2) :=
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (12 * B ^ 4)).congr
          fun l ↦ by by_cases hl : l = 0 <;> simp [hl, div_eq_mul_inv]
      have hsum_tail : Summable (fun l : ℕ ↦ ∫ ω, A (l + 1) ω ^ 4 ∂P) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
          (fun l ↦ ?_) ((summable_nat_add_iff 1).mpr hdom)
        have hl1 : 1 ≤ l + 1 := Nat.succ_le_succ (Nat.zero_le l)
        simpa [Nat.succ_ne_zero] using hA4_bound (l + 1) hl1
      exact (summable_nat_add_iff 1).mp hsum_tail
    have hle : (∑' l : ℕ, ∫⁻ ω, ENNReal.ofReal (A l ω ^ 4) ∂P) =
        ∑' l : ℕ, ENNReal.ofReal (∫ ω, A l ω ^ 4 ∂P) := by
      refine tsum_congr fun l ↦ ?_
      exact (ofReal_integral_eq_lintegral_ofReal (hA4_int l)
        (.of_forall fun ω ↦ by positivity)).symm
    rw [hle, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  have htsum_lt_top : ∀ᵐ ω ∂P, ∑' l : ℕ, ENNReal.ofReal (A l ω ^ 4) < ∞ := by
    refine ae_lt_top
      (Measurable.tsum fun l ↦ ((hA_meas l).pow_const 4).ennreal_ofReal) ?_
    rw [lintegral_tsum fun l ↦ ((hA_meas l).pow_const 4).ennreal_ofReal.aemeasurable]
    exact hsum_lint
  have hae : ∀ᵐ ω ∂P, Tendsto (fun l ↦ A l ω) atTop (𝓝 0) := by
    filter_upwards [htsum_lt_top] with ω hω
    have hsum : Summable (fun l : ℕ ↦ A l ω ^ 4) := by
      let f : ℕ → ℝ≥0 := fun l ↦ (A l ω ^ 4).toNNReal
      have h_ne : ∑' l : ℕ, (f l : ℝ≥0∞) ≠ ∞ := by
        simpa [f, ENNReal.ofReal] using hω.ne
      exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h_ne)).congr
        fun l ↦ Real.coe_toNNReal _ (by positivity)
    have ht0 : Tendsto (fun l : ℕ ↦ A l ω ^ 4) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) (ε ^ 4) (pow_pos hε 4)
    refine ⟨N, fun l hl ↦ ?_⟩
    have h4 := hN l hl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h4
    rw [Real.dist_eq, sub_zero]
    by_contra hnot
    push Not at hnot
    have h4' : ε ^ 4 ≤ |A l ω| ^ 4 := pow_le_pow_left₀ hε.le hnot 4
    have hpow : |A l ω| ^ 4 = A l ω ^ 4 := by
      calc |A l ω| ^ 4 = (|A l ω| ^ 2) ^ 2 := by ring
        _ = (A l ω ^ 2) ^ 2 := by rw [sq_abs]
        _ = A l ω ^ 4 := by ring
    linarith
  have hL1 : Tendsto (fun l : ℕ ↦ ∫ ω, |A l ω| ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun l : ℕ ↦ B / Real.sqrt (l : ℝ))
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun l ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · simp [A, M]
      · have hlR : (0 : ℝ) < l := by exact_mod_cast hl_pos
        have hA_int : Integrable (fun ω ↦ |A l ω|) P :=
          ((integrable_partialSum_pow_of_const_bound μ hΔ hΔ_bdd x₀ l 1).const_mul
            (l : ℝ)⁻¹).abs.congr (.of_forall fun ω ↦ by simp [A, M])
        have hAsq_int : Integrable (fun ω ↦ A l ω ^ 2) P := by
          rw [show (fun ω ↦ A l ω ^ 2) = fun ω ↦ ((l : ℝ)⁻¹) ^ 2 * M l ω ^ 2 by
            ext ω; dsimp [A]; ring]
          exact (integrable_partialSum_pow_of_const_bound μ hΔ hΔ_bdd x₀ l 2).const_mul _
        have hAsq_le : ∫ ω, A l ω ^ 2 ∂P ≤ (B / Real.sqrt (l : ℝ)) ^ 2 := by
          rw [show (fun ω ↦ A l ω ^ 2) = fun ω ↦ ((l : ℝ)⁻¹) ^ 2 * M l ω ^ 2 by
            ext ω; dsimp [A]; ring, integral_const_mul, div_pow, Real.sq_sqrt hlR.le]
          calc ((l : ℝ)⁻¹) ^ 2 * ∫ ω, M l ω ^ 2 ∂P
              ≤ ((l : ℝ)⁻¹) ^ 2 * ((l : ℝ) * B ^ 2) :=
                mul_le_mul_of_nonneg_left (hmom l).1 (sq_nonneg _)
            _ = B ^ 2 / (l : ℝ) := by field_simp [hlR.ne']
        exact integral_abs_le_sqrt_of_sq_le (div_nonneg hB0 (Real.sqrt_nonneg _))
          hA_int hAsq_int hAsq_le
    · simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul B
  exact ⟨hae, hL1⟩

/-- **Breiman's ergodic theorem on compact spaces**: if `(G, X, μ)` has a unique stationary
probability measure `ν` on a nonempty compact Hausdorff second-countable Borel space `X` under a
continuous monoid action, then for every `f : C(X, ℝ)`:
1. For every `x : X`, `(l : ℝ)⁻¹ * ∑_{k < l} f (walkTrajectory ω x k) → ∫ y, f y ∂ν` for
   `P`-almost every `ω`, where `P = Measure.infinitePi (fun _ ↦ μ)`.
2. The `L¹(P)` deviations converge to `0` uniformly over `x : X`:
   `⨆ x : X, ∫ ω, |(l : ℝ)⁻¹ * ∑_{k < l} f (walkTrajectory ω x k) - ∫ y, f y ∂ν| ∂P → 0`. -/
theorem breiman_ergodic_ae_and_iSup_L1 {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) (f : C(X, ℝ)) :
    (∀ x : X, ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦
        (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, f (walkTrajectory ω x k))
        atTop (𝓝 (∫ y, f y ∂ν))) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
        |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν|
          ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) atTop (𝓝 0) := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let φ : C(X, ℝ) := f - ContinuousMap.const X (∫ y, f y ∂ν)
  have hφ_int : ∫ y, φ y ∂ν = 0 := by
    have hf_int : Integrable f ν := by
      obtain ⟨Mf, hMf⟩ := (isCompact_range f.continuous.abs).bddAbove
      exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable Mf
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hMf ⟨y, rfl⟩)
    change ∫ y, (f y - ∫ z, f z ∂ν) ∂ν = 0
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  obtain ⟨Kφ, hKφ⟩ := (isCompact_range φ.continuous.abs).bddAbove
  have hφ_bdd (y : X) : |φ y| ≤ Kφ := hKφ ⟨y, rfl⟩
  have hKφ0 : 0 ≤ Kφ := (abs_nonneg _).trans (hφ_bdd (Classical.arbitrary X))
  let ε : ℕ → ℝ := fun m ↦ ⨆ y : X,
    |(m : ℝ)⁻¹ * (∑ r ∈ Finset.range m, ((actionKernel μ ^ r).integralOp φ y)) - ∫ z, φ z ∂ν|
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_iSup_cesaro_actionKernel_of_hasUniqueActionStationaryProb hunique hν φ
  have hε_eq (m : ℕ) (y : X) :
      |(m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, ((actionKernel μ ^ r).integralOp φ y)| ≤ ε m := by
    have hcont : Continuous (fun z : X ↦ |(m : ℝ)⁻¹ *
        ∑ r ∈ Finset.range m, ((actionKernel μ ^ r).integralOp φ z) - ∫ w, φ w ∂ν|) := by
      have hs : Continuous (fun z : X ↦
          ∑ r ∈ Finset.range m, ((actionKernel μ ^ r).integralOp φ z)) := by
        induction m with
        | zero => simpa using continuous_const
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (continuous_integralOp_pow_actionKernel μ φ.continuous m)
      exact ((continuous_const.mul hs).sub continuous_const).abs
    simpa [ε, hφ_int] using le_ciSup (isCompact_range hcont).bddAbove y
  let ψ : ℕ → C(X, ℝ) := fun m ↦
    ⟨fun x ↦ (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range r,
      ((actionKernel μ ^ j).integralOp φ x), by
        refine continuous_const.mul ?_
        have hsum_range (r : ℕ) : Continuous (fun x : X ↦
            ∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ x)) := by
          induction r with
          | zero => simpa using continuous_const
          | succ r ih =>
            simp_rw [Finset.sum_range_succ]
            exact ih.add (continuous_integralOp_pow_actionKernel μ φ.continuous r)
        induction m with
        | zero => simpa using continuous_const
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hsum_range m)⟩
  have hψ_bdd (m : ℕ) (x : X) : |ψ m x| ≤ (m : ℝ) * Kφ := by
    dsimp [ψ]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hmR.le)]
      have hterm (r : ℕ) (hr : r ∈ Finset.range m) :
          |∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ x)| ≤ (m : ℝ) * Kφ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 (j : ℕ) : |((actionKernel μ ^ j).integralOp φ x)| ≤ Kφ :=
          Kernel.abs_integralOp_le (actionKernel μ ^ j) hKφ0 hφ_bdd x
        calc ∑ j ∈ Finset.range r, |((actionKernel μ ^ j).integralOp φ x)|
            ≤ ∑ _ ∈ Finset.range r, Kφ := Finset.sum_le_sum fun j _ ↦ h1 j
          _ = (r : ℝ) * Kφ := by simp
          _ ≤ (m : ℝ) * Kφ := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_range.mp hr).le) hKφ0
      calc (m : ℝ)⁻¹ * |∑ r ∈ Finset.range m, ∑ j ∈ Finset.range r,
              ((actionKernel μ ^ j).integralOp φ x)|
          ≤ (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
              |∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ x)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hmR.le)
        _ ≤ (m : ℝ)⁻¹ * ∑ _ ∈ Finset.range m, ((m : ℝ) * Kφ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hmR.le)
        _ = (m : ℝ) * Kφ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hmR.ne', one_mul]
  have hψ_poisson (m : ℕ) (hm : 1 ≤ m) (x : X) :
      ψ m x - ∫ g, ψ m (g • x) ∂μ =
        φ x - (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, ((actionKernel μ ^ r).integralOp φ x) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← integralOp_actionKernel_apply μ (ψ m).continuous.measurable x]
    have hP_linear (r : ℕ) :
        (actionKernel μ).integralOp
            (fun y ↦ ∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ y)) x =
          ∑ j ∈ Finset.range r, ((actionKernel μ ^ (j + 1)).integralOp φ x) := by
      rw [integralOp_actionKernel_apply μ _ x]
      · induction r with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact integral_zero G ℝ
        | succ r ih =>
          simp_rw [Finset.sum_range_succ]
          have h1 : Integrable (fun g : G ↦
              ∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ (g • x))) μ := by
            refine integrable_finsetSum _ fun j _ ↦ ?_
            have hcj := continuous_integralOp_pow_actionKernel μ φ.continuous j
            exact Integrable.of_bound (hcj.comp
              (continuous_id.smul continuous_const)).measurable.aestronglyMeasurable Kφ
              (.of_forall fun g ↦ by
                rw [Real.norm_eq_abs]
                exact Kernel.abs_integralOp_le (actionKernel μ ^ j) hKφ0 hφ_bdd _)
          have h2 : Integrable (fun g : G ↦ ((actionKernel μ ^ r).integralOp φ (g • x))) μ :=
            Integrable.of_bound ((continuous_integralOp_pow_actionKernel μ φ.continuous r).comp
              (continuous_id.smul continuous_const)).measurable.aestronglyMeasurable Kφ
              (.of_forall fun g ↦ by
                rw [Real.norm_eq_abs]
                exact Kernel.abs_integralOp_le (actionKernel μ ^ r) hKφ0 hφ_bdd _)
          rw [integral_add h1 h2, ih]
          congr 1
          rw [← integralOp_actionKernel_apply μ
            (continuous_integralOp_pow_actionKernel μ φ.continuous r).measurable x]
          have hpow : (actionKernel μ ^ (r + 1) : Kernel X X) =
              (actionKernel μ ^ r) ∘ₖ (actionKernel μ) := by
            rw [Kernel.pow_add, pow_one]
          rw [hpow]
          exact ((actionKernel μ ^ r).integralOp_comp (actionKernel μ) φ.continuous.measurable
            hφ_bdd x).symm
      · exact Finset.measurable_sum _ fun j _ ↦
          (continuous_integralOp_pow_actionKernel μ φ.continuous j).measurable
    have hP_psi : (actionKernel μ).integralOp (ψ m) x =
        (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
          ∑ j ∈ Finset.range r, ((actionKernel μ ^ (j + 1)).integralOp φ x) := by
      rw [integralOp_actionKernel_apply μ (ψ m).continuous.measurable x]
      dsimp [ψ]
      rw [integral_const_mul]
      congr 1
      have hint_r (r : ℕ) : Integrable (fun g : G ↦
          ∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ (g • x))) μ := by
        refine integrable_finsetSum _ fun j _ ↦ Integrable.of_bound
          ((continuous_integralOp_pow_actionKernel μ φ.continuous j).comp
            (continuous_id.smul continuous_const)).measurable.aestronglyMeasurable Kφ
          (.of_forall fun g ↦ by
            rw [Real.norm_eq_abs]
            exact Kernel.abs_integralOp_le (actionKernel μ ^ j) hKφ0 hφ_bdd _)
      rw [integral_finsetSum _ fun r _ ↦ hint_r r]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← integralOp_actionKernel_apply μ (Finset.measurable_sum _ fun j _ ↦
          (continuous_integralOp_pow_actionKernel μ φ.continuous j).measurable) x, hP_linear r]
    rw [hP_psi]
    dsimp [ψ]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have htele (r : ℕ) (_ : r ∈ Finset.range m) :
        (∑ j ∈ Finset.range r, ((actionKernel μ ^ j).integralOp φ x)) -
          ∑ j ∈ Finset.range r, ((actionKernel μ ^ (j + 1)).integralOp φ x) =
        φ x - ((actionKernel μ ^ r).integralOp φ x) := by
      rw [← Finset.sum_sub_distrib]
      have h := Finset.sum_range_sub' (fun j ↦ (actionKernel μ ^ j).integralOp φ x) r
      rw [(actionKernel μ).integralOp_pow_zero φ.continuous.measurable x] at h
      exact h
    rw [Finset.sum_congr rfl htele, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  let Δ : ℕ → G → X → ℝ := fun m g y ↦ ψ m (g • y) - ∫ g', ψ m (g' • y) ∂μ
  have hΔ_meas (m : ℕ) : Measurable (Function.uncurry (Δ m)) := by
    have h1 : Continuous (fun p : G × X ↦ ψ m (p.1 • p.2)) :=
      (ψ m).continuous.comp continuous_smul
    have h2 : Continuous (fun y : X ↦ ∫ g', ψ m (g' • y) ∂μ) := by
      have heq : (fun y : X ↦ ∫ g', ψ m (g' • y) ∂μ) = (actionKernel μ).integralOp (ψ m) :=
        (funext (integralOp_actionKernel_apply μ (ψ m).continuous.measurable)).symm
      rw [heq]
      exact continuous_integralOp_actionKernel μ (ψ m).continuous
    exact (h1.sub (h2.comp continuous_snd)).measurable
  have hΔ_bdd (m : ℕ) (g : G) (y : X) : |Δ m g y| ≤ 2 * ((m : ℝ) * Kφ) := by
    dsimp [Δ]
    have h1 : |ψ m (g • y)| ≤ (m : ℝ) * Kφ := hψ_bdd m (g • y)
    have h2 : |∫ g', ψ m (g' • y) ∂μ| ≤ (m : ℝ) * Kφ := by
      have hcm := (ψ m).continuous.comp
        (continuous_id.smul (continuous_const : Continuous fun _ : G ↦ y))
      have hint : Integrable (fun g' ↦ ψ m (g' • y)) μ :=
        Integrable.of_bound hcm.measurable.aestronglyMeasurable
          ((m : ℝ) * Kφ) (.of_forall fun g' ↦ by
            rw [Real.norm_eq_abs]; exact hψ_bdd m (g' • y))
      exact abs_integral_le_integral_abs.trans
        ((integral_mono hint.abs (integrable_const _) fun g' ↦ hψ_bdd m (g' • y)).trans_eq
          (by simp))
    linarith [abs_sub (ψ m (g • y)) (∫ g', ψ m (g' • y) ∂μ)]
  have hΔ_zero (m : ℕ) (y : X) : ∫ g, Δ m g y ∂μ = 0 := by
    dsimp [Δ]
    have hcm := (ψ m).continuous.comp
      (continuous_id.smul (continuous_const : Continuous fun _ : G ↦ y))
    have hint : Integrable (fun g ↦ ψ m (g • y)) μ :=
      Integrable.of_bound hcm.measurable.aestronglyMeasurable
        ((m : ℝ) * Kφ) (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd m (g • y))
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hsplit (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → G) (x : X) (l : ℕ) (hl : 1 ≤ l) :
      (l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν =
        (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k) +
          (l : ℝ)⁻¹ * (ψ m x - ψ m (walkTrajectory ω x l)) +
          (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, ((m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
            ((actionKernel μ ^ r).integralOp φ (walkTrajectory ω x k))) := by
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have htele : ∑ k ∈ Finset.range l,
        (ψ m (walkTrajectory ω x k) - ψ m (walkTrajectory ω x (k + 1))) =
        ψ m x - ψ m (walkTrajectory ω x l) := by
      simpa [walkTrajectory_zero] using
        Finset.sum_range_sub' (fun k ↦ ψ m (walkTrajectory ω x k)) l
    have hsum_phi : (l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν =
        (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, φ (walkTrajectory ω x k) := by
      have hsub : ∑ k ∈ Finset.range l, φ (walkTrajectory ω x k) =
          (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - (l : ℝ) * ∫ y, f y ∂ν := by
        simp only [φ, FunLike.coe_sub, Pi.sub_apply, ContinuousMap.const_apply,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hlR.ne', one_mul]
    rw [hsum_phi]
    have hpoint (k : ℕ) : φ (walkTrajectory ω x k) =
        Δ m (ω k) (walkTrajectory ω x k) +
          (ψ m (walkTrajectory ω x k) - ψ m (walkTrajectory ω x (k + 1))) +
          (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
            ((actionKernel μ ^ r).integralOp φ (walkTrajectory ω x k)) := by
      have hp := hψ_poisson m hm (walkTrajectory ω x k)
      rw [walkTrajectory_succ]
      dsimp [Δ]
      linarith
    simp_rw [hpoint, Finset.sum_add_distrib, htele, mul_add]
  have hpoint_bound (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → G) (x : X) (l : ℕ) (hl : 1 ≤ l) :
      |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν| ≤
        |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k)| +
          (l : ℝ)⁻¹ * (2 * ((m : ℝ) * Kφ)) + ε m := by
    rw [hsplit m hm ω x l hl]
    have hbd_step : |(l : ℝ)⁻¹ * (ψ m x - ψ m (walkTrajectory ω x l))| ≤
        (l : ℝ)⁻¹ * (2 * ((m : ℝ) * Kφ)) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg l))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg l))
      linarith [abs_sub (ψ m x) (ψ m (walkTrajectory ω x l)), hψ_bdd m x,
        hψ_bdd m (walkTrajectory ω x l)]
    have hrem : |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
        ((m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
          ((actionKernel μ ^ r).integralOp φ (walkTrajectory ω x k)))| ≤ ε m := by
      have hlR : (0 : ℝ) < l := by exact_mod_cast hl
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlR.le)]
      calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l, (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
              ((actionKernel μ ^ r).integralOp φ (walkTrajectory ω x k))|
          ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, |(m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
              ((actionKernel μ ^ r).integralOp φ (walkTrajectory ω x k))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hlR.le)
        _ ≤ (l : ℝ)⁻¹ * ∑ _ ∈ Finset.range l, ε m :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦ hε_eq m (walkTrajectory ω x k))
              (inv_nonneg.mpr hlR.le)
        _ = ε m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hlR.ne', one_mul]
    calc |_| ≤ |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k) +
              (l : ℝ)⁻¹ * (ψ m x - ψ m (walkTrajectory ω x l))| +
            |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, ((m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
              ((actionKernel μ ^ r).integralOp φ (walkTrajectory ω x k)))| := abs_add_le _ _
      _ ≤ |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k)| +
            |(l : ℝ)⁻¹ * (ψ m x - ψ m (walkTrajectory ω x l))| + _ :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hae_part (x : X) : ∀ᵐ ω ∂P,
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, f (walkTrajectory ω x k))
        atTop (𝓝 (∫ y, f y ∂ν)) := by
    have hall : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto
        (fun l : ℕ ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, Δ (m + 1) (ω k) (walkTrajectory ω x k))
        atTop (𝓝 0) := fun m ↦
      (bounded_martingaleDiff_ae_and_L1 μ (hΔ_meas (m + 1)) (by positivity)
        (hΔ_bdd (m + 1)) (hΔ_zero (m + 1)) x).1
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hε_tend) (δ / 3) (by positivity)
    let m : ℕ := max m₀ 1
    have hm1 : 1 ≤ m := le_max_right m₀ 1
    have hε_lt : ε m < δ / 3 := by
      have h1 := hm₀ m (le_max_left m₀ 1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _) (hε_eq m x))] at h1
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hω (m - 1))) (δ / 3) (by positivity)
    have hinv_tend : Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * (2 * ((m : ℝ) * Kφ))) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * ((m : ℝ) * Kφ))
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hinv_tend) (δ / 3) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun l hl ↦ ?_⟩
    have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
    have h1 := hN₁ l (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hl))
    have h2 := hN₂ l (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hl))
    rw [Real.dist_eq, sub_zero] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg l))
      (by positivity))] at h2
    have hsub_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    rw [hsub_eq] at h1
    have hpt := hpoint_bound m hm1 ω x l hl1
    rw [Real.dist_eq]
    linarith [hpt]
  have hiSup_part : Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
      |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν| ∂P)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hε_tend) (δ / 4) (by positivity)
    let m : ℕ := max m₀ 1
    have hm1 : 1 ≤ m := le_max_right m₀ 1
    have hε_lt : ε m < δ / 4 := by
      have h1 := hm₀ m (le_max_left m₀ 1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _)
        (hε_eq m (Classical.arbitrary X)))] at h1
    let B_m : ℝ := 2 * ((m : ℝ) * Kφ)
    have hB_m_nn : 0 ≤ B_m := by positivity
    have hL2_unif : Tendsto (fun l : ℕ ↦ B_m / Real.sqrt (l : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul B_m
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL2_unif) (δ / 4) (by positivity)
    have hinv_tend : Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * B_m) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B_m
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hinv_tend) (δ / 4) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun l hl ↦ ?_⟩
    have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl1
    have h1 := hN₁ l (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hl))
    have h2 := hN₂ l (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hl))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB_m_nn (Real.sqrt_nonneg _))] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hlR.le) hB_m_nn)] at h2
    have h_each (x : X) : ∫ ω,
        |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν| ∂P ≤
        B_m / Real.sqrt (l : ℝ) + (l : ℝ)⁻¹ * B_m + ε m := by
      have hf_meas : Measurable (fun ω : ℕ → G ↦
          |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν|) :=
        (((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
          f.continuous.measurable.comp (measurable_walkTrajectory x k))).sub measurable_const)).norm
      have hf_int : Integrable (fun ω : ℕ → G ↦
          |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν|) P := by
        obtain ⟨Mf, hMf⟩ := (isCompact_range f.continuous.abs).bddAbove
        refine Integrable.of_bound hf_meas.aestronglyMeasurable (Mf + |∫ y, f y ∂ν|)
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlR.le)]
        calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l, f (walkTrajectory ω x k)|
            ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, |f (walkTrajectory ω x k)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hlR.le)
          _ ≤ (l : ℝ)⁻¹ * ∑ _ ∈ Finset.range l, Mf :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hMf ⟨_, rfl⟩)
                (inv_nonneg.mpr hlR.le)
          _ = Mf := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hlR.ne', one_mul]
      let A_l : (ℕ → G) → ℝ := fun ω ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
        Δ m (ω k) (walkTrajectory ω x k)
      have hA_int : Integrable (fun ω ↦ |A_l ω|) P :=
        ((integrable_partialSum_pow_of_const_bound μ (hΔ_meas m)
          (hΔ_bdd m) x l 1).const_mul (l : ℝ)⁻¹).abs.congr (.of_forall fun ω ↦ by simp [A_l])
      have h_mono := integral_mono (g := fun ω ↦ |A_l ω| + ((l : ℝ)⁻¹ * B_m + ε m))
        hf_int (hA_int.add (integrable_const ((l : ℝ)⁻¹ * B_m + ε m)))
        (fun ω ↦ (hpoint_bound m hm1 ω x l hl1).trans_eq (add_assoc _ _ _))
      rw [integral_add hA_int (integrable_const _), integral_const,
        probReal_univ, one_smul] at h_mono
      have hAL1 : ∫ ω, |A_l ω| ∂P ≤ B_m / Real.sqrt (l : ℝ) := by
        have hAsq_int : Integrable (fun ω ↦ A_l ω ^ 2) P := by
          rw [show (fun ω ↦ A_l ω ^ 2) = fun ω ↦ ((l : ℝ)⁻¹) ^ 2 *
              (∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k)) ^ 2 by
            ext ω; dsimp [A_l]; ring]
          exact (integrable_partialSum_pow_of_const_bound μ (hΔ_meas m)
            (hΔ_bdd m) x l 2).const_mul _
        have hAsq_le : ∫ ω, A_l ω ^ 2 ∂P ≤ (B_m / Real.sqrt (l : ℝ)) ^ 2 := by
          rw [show (fun ω ↦ A_l ω ^ 2) = fun ω ↦ ((l : ℝ)⁻¹) ^ 2 *
              (∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k)) ^ 2 by
            ext ω; dsimp [A_l]; ring, integral_const_mul, div_pow, Real.sq_sqrt hlR.le]
          have hmom := (integral_bounded_martingaleDiff_sq_and_pow_four μ (hΔ_meas m) hB_m_nn
            (hΔ_bdd m) (hΔ_zero m) x l).1
          calc ((l : ℝ)⁻¹) ^ 2 *
                ∫ ω, (∑ k ∈ Finset.range l, Δ m (ω k) (walkTrajectory ω x k)) ^ 2 ∂P
              ≤ ((l : ℝ)⁻¹) ^ 2 * ((l : ℝ) * B_m ^ 2) :=
                mul_le_mul_of_nonneg_left hmom (sq_nonneg _)
            _ = B_m ^ 2 / (l : ℝ) := by field_simp [hlR.ne']
        exact integral_abs_le_sqrt_of_sq_le (div_nonneg hB_m_nn (Real.sqrt_nonneg _))
          hA_int hAsq_int hAsq_le
      linarith
    have hsup_le : (⨆ x : X, ∫ ω,
        |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν| ∂P) ≤
        B_m / Real.sqrt (l : ℝ) + (l : ℝ)⁻¹ * B_m + ε m :=
      ciSup_le h_each
    have hsup_nn : 0 ≤ ⨆ x : X, ∫ ω,
        |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν| ∂P :=
      le_ciSup_of_le (bddAbove_def.mpr ⟨B_m / Real.sqrt (l : ℝ) + (l : ℝ)⁻¹ * B_m + ε m,
        fun _ ⟨x, hx⟩ ↦ hx ▸ h_each x⟩) (Classical.arbitrary X)
        (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
    linarith
  exact ⟨hae_part, hiSup_part⟩

/-- **Pointwise almost-sure form of Breiman's ergodic theorem**. -/
theorem breiman_ergodic_ae_tendsto {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) (f : C(X, ℝ)) (x : X) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, f (walkTrajectory ω x k))
        atTop (𝓝 (∫ y, f y ∂ν)) :=
  (breiman_ergodic_ae_and_iSup_L1 hunique hν f).1 x

/-- **Uniform `L¹` form of Breiman's ergodic theorem**. -/
theorem breiman_ergodic_tendsto_iSup_L1 {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) (f : C(X, ℝ)) :
    Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
      |(l : ℝ)⁻¹ * (∑ k ∈ Finset.range l, f (walkTrajectory ω x k)) - ∫ y, f y ∂ν|
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) atTop (𝓝 0) :=
  (breiman_ergodic_ae_and_iSup_L1 hunique hν f).2

end BreimanErgodicTheorem

/-! ### 3. Benoist–Quint Law of Large Numbers for Continuous Additive Cocycles -/

section BenoistQuintCocycleLLN

private lemma measurable_cocycleSupNorm {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    {c : G → X → ℝ} (hc : IsAdditiveCocycle c) :
    Measurable (cocycleSupNorm c) := by
  have hcont : Continuous (cocycleSupNorm c) := by
    have hcomp : (cocycleSupNorm c) = fun g : G ↦ ⨆ x : X, |c g x| := funext (cocycleSupNorm_def c)
    rw [hcomp]
    simpa only [image_univ, sSup_range] using
      isCompact_univ.continuous_sSup (f := fun (g : G) (x : X) ↦ |c g x|)
        hc.continuous_uncurry.abs
  exact hcont.measurable

private lemma integrable_truncTail {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (μ : Measure G) {c : G → X → ℝ}
    (hc : IsAdditiveCocycle c) (M : ℝ) (hint : Integrable (cocycleSupNorm c) μ) :
    Integrable (fun g ↦ if cocycleSupNorm c g ≤ M then 0 else cocycleSupNorm c g) μ := by
  have hS_meas := measurable_cocycleSupNorm hc
  refine hint.mono' (Measurable.ite (measurableSet_le hS_meas measurable_const)
    measurable_const hS_meas).aestronglyMeasurable (.of_forall fun g ↦ ?_)
  split_ifs
  · simpa only [norm_zero] using hc.cocycleSupNorm_nonneg g
  · rw [Real.norm_of_nonneg (hc.cocycleSupNorm_nonneg g)]

private lemma tendsto_tail_integral_cocycleSupNorm {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (μ : Measure G)
    {c : G → X → ℝ} (hc : IsAdditiveCocycle c) (hint : Integrable (cocycleSupNorm c) μ) :
    Tendsto (fun m : ℕ ↦ ∫ g,
      (if cocycleSupNorm c g ≤ (m : ℝ) then 0 else cocycleSupNorm c g) ∂μ) atTop (𝓝 0) := by
  let F : ℕ → G → ℝ := fun m g ↦ if cocycleSupNorm c g ≤ (m : ℝ) then 0 else cocycleSupNorm c g
  have hF_pt : ∀ᵐ g ∂μ, Tendsto (fun m : ℕ ↦ F m g) atTop (𝓝 0) := .of_forall fun g ↦ by
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (cocycleSupNorm c g)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
    dsimp only [F]
    split_ifs with h
    · rfl
    · exact False.elim (h (hm₀.trans (Nat.cast_le.mpr hm)))
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (F := F) (cocycleSupNorm c)
      (.of_forall fun m ↦ (integrable_truncTail μ hc (m : ℝ) hint).aestronglyMeasurable)
      (.of_forall fun m ↦ .of_forall fun g ↦ by
        dsimp only [F]
        split_ifs
        · simpa only [norm_zero] using hc.cocycleSupNorm_nonneg g
        · rw [Real.norm_of_nonneg (hc.cocycleSupNorm_nonneg g)])
      hint hF_pt

private def truncCocycle {G X : Type*} (c : G → X → ℝ) (m : ℕ) (g : G) (y : X) : ℝ :=
  max (-(m : ℝ)) (min (m : ℝ) (c g y))

private def truncCocycleDiff {G X : Type*} [MeasurableSpace G] (μ : Measure G) (c : G → X → ℝ)
    (m : ℕ) (g : G) (y : X) : ℝ :=
  truncCocycle c m g y - ∫ g', truncCocycle c m g' y ∂μ

private lemma truncCocycleDiff_props {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure G) [IsProbabilityMeasure μ] {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hint : Integrable (cocycleSupNorm c) μ) (lam : ℝ) (m : ℕ) :
    let F_M : G → ℝ := fun g ↦ if cocycleSupNorm c g ≤ (m : ℝ) then 0 else cocycleSupNorm c g
    Measurable (Function.uncurry (truncCocycleDiff μ c m)) ∧
      (∀ g y, |truncCocycleDiff μ c m g y| ≤ 2 * (m : ℝ)) ∧
      (∀ y, ∫ g, truncCocycleDiff μ c m g y ∂μ = 0) ∧
      Integrable F_M μ ∧
      (∀ (ω : ℕ → G) (x : X) (l : ℕ),
        |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ≤
          |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
              truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)| +
            2 * ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M (ω k)) +
            2 * (∫ g, F_M g ∂μ) +
            |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) -
              lam|) := by
  intro F_M
  have hcM_cont : Continuous (Function.uncurry (truncCocycle c m)) :=
    continuous_const.max (continuous_const.min hc.continuous_uncurry)
  have hcM_bdd (g : G) (y : X) : |truncCocycle c m g y| ≤ (m : ℝ) := by
    dsimp [truncCocycle]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)⟩
  have hcM_int (y : X) : Integrable (fun g ↦ truncCocycle c m g y) μ :=
    Integrable.of_bound
      (hcM_cont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
      (m : ℝ) (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hcM_bdd g y)
  have hΔM_meas : Measurable (Function.uncurry (truncCocycleDiff μ c m)) := by
    have h2 : Continuous (fun y : X ↦ ∫ g', truncCocycle c m g' y ∂μ) :=
      MeasureTheory.continuous_of_dominated
        (fun y ↦ (hcM_cont.comp
          (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable)
        (fun y ↦ .of_forall fun g' ↦ by rw [Real.norm_eq_abs]; exact hcM_bdd g' y)
        (integrable_const (m : ℝ))
        (.of_forall fun g' ↦ hcM_cont.comp (continuous_const.prodMk continuous_id))
    exact (hcM_cont.sub (h2.comp continuous_snd)).measurable
  have hΔM_bdd (g : G) (y : X) : |truncCocycleDiff μ c m g y| ≤ 2 * (m : ℝ) := by
    dsimp [truncCocycleDiff]
    have h2 : |∫ g', truncCocycle c m g' y ∂μ| ≤ (m : ℝ) :=
      abs_integral_le_integral_abs.trans
        ((integral_mono (hcM_int y).abs (integrable_const (m : ℝ)) (hcM_bdd · y)).trans_eq
          (by simp))
    linarith [abs_sub (truncCocycle c m g y) (∫ g', truncCocycle c m g' y ∂μ), hcM_bdd g y]
  have hΔM_zero (y : X) : ∫ g, truncCocycleDiff μ c m g y ∂μ = 0 := by
    dsimp [truncCocycleDiff]
    rw [integral_sub (hcM_int y) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hFM_int : Integrable F_M μ := integrable_truncTail μ hc (m : ℝ) hint
  have hrem_pt (g : G) (y : X) : |c g y - truncCocycle c m g y| ≤ 2 * F_M g := by
    dsimp [truncCocycle, F_M]
    have hle := hc.abs_apply_le_cocycleSupNorm g y
    split_ifs with hs
    · obtain ⟨h1, h2⟩ := abs_le.mp (hle.trans hs)
      rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero, mul_zero]
    · have hcm : |max (-(m : ℝ)) (min (m : ℝ) (c g y))| ≤ cocycleSupNorm c g :=
        (hcM_bdd g y).trans (le_of_not_ge hs)
      linarith [abs_sub (c g y) (max (-(m : ℝ)) (min (m : ℝ) (c g y)))]
  have hrem_int (y : X) :
      |cocycleAverage μ c y - ∫ g, truncCocycle c m g y ∂μ| ≤ 2 * ∫ g, F_M g ∂μ := by
    rw [cocycleAverage_def, ← integral_sub (hc.integrable_apply_of_integrable_cocycleSupNorm hint y)
      (hcM_int y), ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono ((hc.integrable_apply_of_integrable_cocycleSupNorm hint y).sub
        (hcM_int y)).abs (hFM_int.const_mul 2) (fun g ↦ hrem_pt g y))
  have htail_nn : 0 ≤ ∫ g, F_M g ∂μ := integral_nonneg fun g ↦ by
    dsimp [F_M]; split_ifs
    · exact le_rfl
    · exact hc.cocycleSupNorm_nonneg g
  refine ⟨hΔM_meas, hΔM_bdd, hΔM_zero, hFM_int, fun ω x l ↦ ?_⟩
  rw [hc.prefixProd_eq_sum]
  have hinv_nn : 0 ≤ (l : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg l)
  have h1 : ∑ k ∈ Finset.range l, c (ω k) (walkTrajectory ω x k) =
      ∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k) +
      ∑ k ∈ Finset.range l,
        (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k)) +
      ∑ k ∈ Finset.range l,
        ((∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
          cocycleAverage μ c (walkTrajectory ω x k)) +
      ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [truncCocycleDiff]; ring
  have hsum_eq : (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, c (ω k) (walkTrajectory ω x k) - lam =
      ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k) +
        (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
          (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k)) +
        (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
          ((∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
            cocycleAverage μ c (walkTrajectory ω x k))) +
        ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam) := by
    rw [h1]; ring
  have hbd1 : |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
      (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k))| ≤
      2 * ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M (ω k)) := by
    rw [abs_mul, abs_of_nonneg hinv_nn]
    calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l,
            (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k))|
        ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
            |c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
      _ ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, 2 * F_M (ω k) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ hrem_pt (ω k) (walkTrajectory ω x k)) hinv_nn
      _ = 2 * ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M (ω k)) := by rw [← Finset.mul_sum]; ring
  have hbd2 : |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
      ((∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
        cocycleAverage μ c (walkTrajectory ω x k))| ≤
      2 * ∫ g, F_M g ∂μ := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simpa using mul_nonneg zero_le_two htail_nn
    · have hlR : (0 : ℝ) < l := by exact_mod_cast hl_pos
      rw [abs_mul, abs_of_nonneg hinv_nn]
      calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l,
              ((∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
                cocycleAverage μ c (walkTrajectory ω x k))|
          ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
              |(∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
                cocycleAverage μ c (walkTrajectory ω x k)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
        _ ≤ (l : ℝ)⁻¹ * ∑ _ ∈ Finset.range l, (2 * ∫ g, F_M g ∂μ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hinv_nn
            rw [abs_sub_comm]; exact hrem_int (walkTrajectory ω x k)
        _ = 2 * ∫ g, F_M g ∂μ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hlR.ne', one_mul]
  rw [hsum_eq]
  have ht1 := abs_add_le
    ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k) +
      (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
        (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k)) +
      (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
        ((∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
          cocycleAverage μ c (walkTrajectory ω x k)))
    ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam)
  have ht2 := abs_add_le
    ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k) +
      (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
        (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k)))
    ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
      ((∫ g, truncCocycle c m g (walkTrajectory ω x k) ∂μ) -
        cocycleAverage μ c (walkTrajectory ω x k)))
  have ht3 := abs_add_le
    ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k))
    ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
      (c (ω k) (walkTrajectory ω x k) - truncCocycle c m (ω k) (walkTrajectory ω x k)))
  exact ht1.trans (add_le_add (ht2.trans (add_le_add (ht3.trans (add_le_add le_rfl hbd1)) hbd2))
    le_rfl)

private lemma cocycle_lln_L1_each {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (μ : Measure G) [IsProbabilityMeasure μ]
    {c : G → X → ℝ} (hc : IsAdditiveCocycle c) (hint : Integrable (cocycleSupNorm c) μ)
    (lam : ℝ) (m : ℕ) (l : ℕ) (hl : 1 ≤ l) (x : X) :
    let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let F_M : G → ℝ := fun g ↦ if cocycleSupNorm c g ≤ (m : ℝ) then 0 else cocycleSupNorm c g
    ∫ ω, |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P ≤
      (2 * (m : ℝ)) / Real.sqrt (l : ℝ) + 4 * (∫ g, F_M g ∂μ) +
        ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam|
          ∂P := by
  intro P F_M
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hΔM_meas, hΔM_bdd, hΔM_zero, hFM_int, hdecomp⟩ :=
    truncCocycleDiff_props μ hc hint lam m
  have hFM_pi_int (k : ℕ) : Integrable (fun ω : ℕ → G ↦ F_M (ω k)) P :=
    (by dsimp only [P]; rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k] at hFM_int
        exact hFM_int.comp_measurable (measurable_pi_apply k))
  have hFM_avg_eq :
      ∫ ω : ℕ → G, (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M (ω k) ∂P = ∫ g, F_M g ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hFM_pi_int k]
    have heach (k : ℕ) : ∫ ω : ℕ → G, F_M (ω k) ∂P = ∫ g, F_M g ∂μ := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
      rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
        (by rw [hmp.map_eq]; exact hFM_int.aestronglyMeasurable)]
    simp_rw [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hlR.ne', one_mul]
  have hc_int : Integrable (fun ω : ℕ → G ↦ |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam|) P := by
    have hS_pi_int (k : ℕ) : Integrable (fun ω : ℕ → G ↦ cocycleSupNorm c (ω k)) P := by
      have h' : Integrable (cocycleSupNorm c) (P.map (fun ω : ℕ → G ↦ ω k)) := by
        dsimp only [P]; rw [Measure.infinitePi_map_eval]; exact hint
      exact h'.comp_measurable (measurable_pi_apply k)
    refine (((integrable_finsetSum (Finset.range l) fun k _ ↦ hS_pi_int k).const_mul
      (l : ℝ)⁻¹).add (integrable_const |lam|)).mono'
      (((measurable_const.mul (hc.measurable_comp_prefixProd x l)).sub
        measurable_const).norm.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlR.le)]
    exact mul_le_mul_of_nonneg_left (hc.abs_prefixProd_le_sum_cocycleSupNorm ω x l)
      (inv_nonneg.mpr hlR.le)
  let A_l : (ℕ → G) → ℝ := fun ω ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
    truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)
  have hA_int : Integrable (fun ω ↦ |A_l ω|) P :=
    ((integrable_partialSum_pow_of_const_bound μ hΔM_meas
      hΔM_bdd x l 1).const_mul (l : ℝ)⁻¹).abs.congr (.of_forall fun ω ↦ by
        simp only [A_l, pow_one])
  have hcbar_cont := hc.continuous_cocycleAverage hint
  have hB_int : Integrable (fun ω : ℕ → G ↦
      |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam|) P := by
    obtain ⟨Mc, hMc⟩ := (isCompact_range hcbar_cont.abs).bddAbove
    refine Integrable.of_bound
      (((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        hcbar_cont.measurable.comp (measurable_walkTrajectory x k))).sub
        measurable_const).norm.aestronglyMeasurable) (Mc + |lam|) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlR.le)]
    calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k)|
        ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, |cocycleAverage μ c (walkTrajectory ω x k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hlR.le)
      _ ≤ (l : ℝ)⁻¹ * ∑ _ ∈ Finset.range l, Mc :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hMc ⟨_, rfl⟩)
            (inv_nonneg.mpr hlR.le)
      _ = Mc := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hlR.ne', one_mul]
  let R_l : (ℕ → G) → ℝ := fun ω ↦ 2 * ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M (ω k))
  have hR_int : Integrable R_l P :=
    ((integrable_finsetSum _ fun k _ ↦ hFM_pi_int k).const_mul (l : ℝ)⁻¹).const_mul 2
  have hmono := integral_mono hc_int (((hA_int.add hR_int).add (integrable_const _)).add hB_int)
    (fun ω ↦ hdecomp ω x l)
  have hi1 := integral_add ((hA_int.add hR_int).add (integrable_const (2 * ∫ g, F_M g ∂μ))) hB_int
  have hi2 := integral_add (hA_int.add hR_int) (integrable_const (2 * ∫ g, F_M g ∂μ))
  have hi3 := integral_add hA_int hR_int
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at hi1 hi2 hi3
  have hR_eq : ∫ ω, R_l ω ∂P = 2 * ∫ g, F_M g ∂μ := by
    dsimp [R_l]; rw [integral_const_mul, hFM_avg_eq]
  have hAL1 : ∫ ω, |A_l ω| ∂P ≤ (2 * (m : ℝ)) / Real.sqrt (l : ℝ) := by
    have hAsq_int : Integrable (fun ω ↦ A_l ω ^ 2) P := by
      rw [show (fun ω ↦ A_l ω ^ 2) = fun ω ↦ ((l : ℝ)⁻¹) ^ 2 *
          (∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)) ^ 2 by
        ext ω; dsimp [A_l]; ring]
      exact (integrable_partialSum_pow_of_const_bound μ hΔM_meas hΔM_bdd x l 2).const_mul _
    have hAsq_le : ∫ ω, A_l ω ^ 2 ∂P ≤ ((2 * (m : ℝ)) / Real.sqrt (l : ℝ)) ^ 2 := by
      rw [show (fun ω ↦ A_l ω ^ 2) = fun ω ↦ ((l : ℝ)⁻¹) ^ 2 *
          (∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)) ^ 2 by
        ext ω; dsimp [A_l]; ring, integral_const_mul, div_pow, Real.sq_sqrt hlR.le]
      have hmom := (integral_bounded_martingaleDiff_sq_and_pow_four μ hΔM_meas (by positivity)
        hΔM_bdd hΔM_zero x l).1
      calc ((l : ℝ)⁻¹) ^ 2 *
            ∫ ω, (∑ k ∈ Finset.range l, truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)) ^ 2 ∂P
          ≤ ((l : ℝ)⁻¹) ^ 2 * ((l : ℝ) * (2 * (m : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hmom (sq_nonneg _)
        _ = (2 * (m : ℝ)) ^ 2 / (l : ℝ) := by field_simp [hlR.ne']
    exact integral_abs_le_sqrt_of_sq_le (div_nonneg (by positivity) (Real.sqrt_nonneg _))
      hA_int hAsq_int hAsq_le
  calc ∫ ω, |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P
      ≤ ∫ ω, (|A_l ω| + R_l ω + 2 * ∫ g, F_M g ∂μ +
          |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam|) ∂P :=
        hmono
    _ = (∫ ω, |A_l ω| ∂P + ∫ ω, R_l ω ∂P + 2 * ∫ g, F_M g ∂μ) +
          ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam|
            ∂P := by rw [hi1, hi2, hi3]
    _ = (∫ ω, |A_l ω| ∂P + 4 * ∫ g, F_M g ∂μ) +
          ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam|
            ∂P := by rw [hR_eq]; ring_nf
    _ ≤ (2 * (m : ℝ)) / Real.sqrt (l : ℝ) + 4 * ∫ g, F_M g ∂μ +
          ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cocycleAverage μ c (walkTrajectory ω x k) - lam|
            ∂P :=
        add_le_add (add_le_add hAL1 le_rfl) le_rfl

/-- **Benoist–Quint Law of Large Numbers for continuous additive cocycles**: let `G` be a
topological monoid acting continuously on a nonempty compact Hausdorff second-countable Borel space
`X`, let `μ` be a Borel probability measure on `G` with unique stationary probability measure `ν`
on `X`, and let `c : G → X → ℝ` be a continuous additive cocycle with `cocycleSupNorm c ∈ L¹(μ)`.
Then, letting `lam = cocycleLyapunovExponent μ ν c`:
1. For every `x : X`, `(l : ℝ)⁻¹ * c (prefixProd ω l) x → lam` for `P`-a.e. `ω`, where
   `P = Measure.infinitePi (fun _ ↦ μ)`.
2. The `L¹(P)` deviations converge to `0` uniformly over `x : X`:
   `⨆ x : X, ∫ ω, |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P → 0`. -/
theorem cocycle_lln_ae_and_iSup_L1 {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hint : Integrable (cocycleSupNorm c) μ) :
    let lam := cocycleLyapunovExponent μ ν c
    (∀ x : X, ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * c (prefixProd ω l) x) atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
        |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)))
        atTop (𝓝 0) := by
  intro lam
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let cbar : C(X, ℝ) := ⟨cocycleAverage μ c, hc.continuous_cocycleAverage hint⟩
  have hbreiman := breiman_ergodic_ae_and_iSup_L1 hunique hν cbar
  have hcbar_int : ∫ y, cbar y ∂ν = lam := rfl
  rw [hcbar_int] at hbreiman
  let F_M : ℕ → G → ℝ := fun m g ↦ if cocycleSupNorm c g ≤ (m : ℝ) then 0 else cocycleSupNorm c g
  let tailInt : ℕ → ℝ := fun m ↦ ∫ g, F_M m g ∂μ
  have htail_nn (m : ℕ) : 0 ≤ tailInt m := integral_nonneg fun g ↦ by
    dsimp [F_M]; split_ifs; · exact le_rfl
    · exact hc.cocycleSupNorm_nonneg g
  have htail_tend : Tendsto tailInt atTop (𝓝 0) :=
    tendsto_tail_integral_cocycleSupNorm μ hc hint
  have hae_part (x : X) : ∀ᵐ ω ∂P,
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * c (prefixProd ω l) x) atTop (𝓝 lam) := by
    have hall1 : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
        truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)) atTop (𝓝 0) := fun m ↦
      (bounded_martingaleDiff_ae_and_L1 μ (truncCocycleDiff_props μ hc hint lam m).1
        (by positivity) (truncCocycleDiff_props μ hc hint lam m).2.1
        (truncCocycleDiff_props μ hc hint lam m).2.2.1 x).1
    have hall2 : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto
        (fun l : ℕ ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M m (ω k))
        atTop (𝓝 (tailInt m)) := fun m ↦ by
      simpa only [smul_eq_mul] using
        TauCeti.Probability.strong_law_ae_infinitePi μ (integrable_truncTail μ hc (m : ℝ) hint)
    filter_upwards [hbreiman.1 x, ae_all_iff.mpr hall1, ae_all_iff.mpr hall2]
      with ω hω_brei hω_mg hω_slln
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htail_tend) (δ / 16) (by positivity)
    have htail_lt : tailInt m < δ / 16 := by
      have h1 := hm m le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn m)] at h1
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hω_mg m)) (δ / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hω_slln m)) (δ / 8) (by positivity)
    obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hω_brei) (δ / 4) (by positivity)
    refine ⟨max (max N₁ N₂) N₃, fun l hl ↦ ?_⟩
    have h1 := hN₁ l (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hl))
    have h2 := hN₂ l (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hl))
    have h3 := hN₃ l (le_trans (le_max_right _ _) hl)
    rw [Real.dist_eq, sub_zero] at h1
    rw [Real.dist_eq] at h2 h3
    have h2' : (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M m (ω k) < tailInt m + δ / 8 :=
      sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp h2).1
    have hdecomp := (truncCocycleDiff_props μ hc hint lam m).2.2.2.2 ω x l
    rw [Real.dist_eq]
    calc |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam|
        ≤ |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l,
              truncCocycleDiff μ c m (ω k) (walkTrajectory ω x k)| +
            2 * ((l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, F_M m (ω k)) +
            2 * tailInt m +
            |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω x k) - lam| := hdecomp
      _ < δ / 4 + 2 * (tailInt m + δ / 8) + 2 * tailInt m + δ / 4 := by gcongr
      _ = 4 * tailInt m + 3 * δ / 4 := by ring
      _ < 4 * (δ / 16) + 3 * δ / 4 := by gcongr
      _ = δ := by ring
  have hiSup_part : Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
      |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htail_tend) (δ / 12) (by positivity)
    have htail_lt : tailInt m < δ / 12 := by
      have h1 := hm m le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn m)] at h1
    have hL2_unif : Tendsto (fun l : ℕ ↦ (2 * (m : ℝ)) / Real.sqrt (l : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 * (m : ℝ))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL2_unif) (δ / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hbreiman.2) (δ / 3) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun l hl ↦ ?_⟩
    have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl1
    have h1 := hN₁ l (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hl))
    have h2 := hN₂ l (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hl))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
      at h1
    obtain ⟨Mc, hMc⟩ := (isCompact_range cbar.continuous.abs).bddAbove
    have hbrei_bdd : BddAbove (range fun x : X ↦
        ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω x k) - lam| ∂P) := by
      refine ⟨Mc + |lam|, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
      have hpt (ω : ℕ → G) :
          |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω x k) - lam| ≤ Mc + |lam| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlR.le)]
        calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l, cbar (walkTrajectory ω x k)|
            ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, |cbar (walkTrajectory ω x k)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hlR.le)
          _ ≤ (l : ℝ)⁻¹ * ∑ _ ∈ Finset.range l, Mc :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hMc ⟨_, rfl⟩)
                (inv_nonneg.mpr hlR.le)
          _ = Mc := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hlR.ne', one_mul]
      have hB_int : Integrable (fun ω : ℕ → G ↦
          |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω x k) - lam|) P :=
        Integrable.of_bound (((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
          cbar.continuous.measurable.comp (measurable_walkTrajectory x k))).sub
          measurable_const).norm.aestronglyMeasurable) (Mc + |lam|) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
      exact (integral_mono hB_int (integrable_const (Mc + |lam|)) hpt).trans_eq (by simp [P])
    have hbrei_nn : 0 ≤ ⨆ x : X,
        ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω x k) - lam| ∂P :=
      le_ciSup_of_le hbrei_bdd (Classical.arbitrary X) (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hbrei_nn] at h2
    have hsup_le : (⨆ x : X, ∫ ω, |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P) ≤
        (2 * (m : ℝ)) / Real.sqrt (l : ℝ) + 4 * tailInt m +
          ⨆ y : X, ∫ ω,
            |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω y k) - lam| ∂P :=
      ciSup_le fun x ↦
        (cocycle_lln_L1_each μ hc hint lam m l hl1 x).trans
          (add_le_add le_rfl (le_ciSup hbrei_bdd x))
    have hsup_nn : 0 ≤ ⨆ x : X, ∫ ω, |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P :=
      Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
    calc ⨆ x : X, ∫ ω, |(l : ℝ)⁻¹ * c (prefixProd ω l) x - lam| ∂P
        ≤ (2 * (m : ℝ)) / Real.sqrt (l : ℝ) + 4 * tailInt m +
            ⨆ y : X, ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, cbar (walkTrajectory ω y k) - lam|
              ∂P := hsup_le
      _ < δ / 3 + 4 * (δ / 12) + δ / 3 := add_lt_add (add_lt_add h1 (by gcongr)) h2
      _ = δ := by ring
  exact ⟨hae_part, hiSup_part⟩

/-- **Pointwise almost-sure form of the Benoist–Quint Law of Large Numbers**. -/
theorem cocycle_lln_ae_tendsto {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hint : Integrable (cocycleSupNorm c) μ) (x : X) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * c (prefixProd ω l) x) atTop
        (𝓝 (cocycleLyapunovExponent μ ν c)) :=
  (cocycle_lln_ae_and_iSup_L1 hunique hν hc hint).1 x

/-- **Uniform `L¹` form of the Benoist–Quint Law of Large Numbers**. -/
theorem cocycle_lln_tendsto_iSup_L1 {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hint : Integrable (cocycleSupNorm c) μ) :
    Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
      |(l : ℝ)⁻¹ * c (prefixProd ω l) x - cocycleLyapunovExponent μ ν c|
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) atTop (𝓝 0) :=
  (cocycle_lln_ae_and_iSup_L1 hunique hν hc hint).2

end BenoistQuintCocycleLLN

end ProbabilityTheory
