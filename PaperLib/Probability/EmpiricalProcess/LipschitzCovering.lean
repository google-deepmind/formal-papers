module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import TauCeti.MeasureTheory.Covering.PackingNumber

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Metric Covering Bounds, Bounded Lipschitz Sup-Norm Entropy, and Positive-Truncation Dudley

Quantitative covering-number bounds from uniform ball-measure lower bounds, uniform-norm covering
and pointwise separability of `Metric.lipschitzBoundedBySet`, positive-truncation $L^\infty$ Dudley
entropy integral inequalities requiring bounds and integrability only on $[\delta, M)$, and
closed-form $d \ge 3$ polynomial-entropy Dudley integral bounds.

## Main declarations

- `Metric.coveringNumber_le_of_le_measure_closedBall`,
  `Metric.exists_finset_isCover_card_le_of_le_measure_closedBall`: internal metric covering
  bounds and finite cover extraction on finite-measure spaces from uniform closed half-ball
  measure lower bounds.
- `ProbabilityTheory.IsSupNet.mono_domain`, `ProbabilityTheory.supCoveringNumber_mono_domain`,
  `ProbabilityTheory.supCoveringNumber_finset_le_of_bounded`,
  `ProbabilityTheory.supCoveringNumber_lipschitzBoundedBySet_le`,
  `ProbabilityTheory.supCoveringNumber_lipschitzBoundedBySet_eq_one_of_le`,
  `ProbabilityTheory.supCoveringNumber_lipschitzBoundedBySet_le_one_of_le`,
  `ProbabilityTheory.hasCountablePointwiseDense_lipschitzBoundedBySet_of_separableSpace`:
  domain-monotonicity, finite-domain grid covering, sup-norm covering bounds for
  $\mathrm{Lip}_L^B(X)$, and countable pointwise-dense reduction on separable pseudometric spaces.
- `ProbabilityTheory.empiricalRademacherComplexity_le_two_mul_dudley_truncated_of_pos`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_truncated_of_pos`,
  `ProbabilityTheory.populationRademacherComplexity_le_dudley_truncated_of_pos`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_le_dudley_truncated_of_pos_of_zero_mem`,
  `ProbabilityTheory.absPopulationRademacherComplexity_le_dudley_truncated_of_pos_of_zero_mem`:
  one-sided and two-sided truncated $L^\infty$ Dudley bounds under hypotheses restricted to
  $[\delta, M)$ for $\delta \in (0, M]$.
- `ProbabilityTheory.intervalIntegrable_sqrt_mul_inv_pow_mul_log`,
  `ProbabilityTheory.integral_sqrt_mul_inv_pow_mul_log_le`: explicit $d \ge 3$ polynomial-entropy
  Dudley integral estimate yielding the $\alpha^{1 - d / 2} \sqrt{\log(4 B / \alpha)}$ rate.
- `ProbabilityTheory.exists_nontrivial_unitCube3_lipschitzCovering_dudley_witness`,
  `ProbabilityTheory.exists_supCoveringNumber_lipschitzBoundedBySet_sharpness_witness`:
  `[Nontrivial]` non-vacuity and sharpness witnesses on $[0, 1]$ and $[0, 1]^3$.

## References

* Krisanu Sarkar, *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks
  on Manifolds*, arXiv:2507.02999 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Metric Covering Bounds from Uniform Ball Measure Lower Bounds -/
namespace Metric

/-- Internal `ε`-covering number bound on `univ : Set X` from a uniform lower bound `m > 0` on
the `μ`-measure of every closed `(ε / 2)`-ball. -/
theorem coveringNumber_le_of_le_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hball : ∀ x : X, ENNReal.ofReal m ≤ μ (Metric.closedBall x (ε / 2))) :
    (Metric.coveringNumber (Real.toNNReal ε) (univ : Set X) : ℝ≥0∞) ≤
      ENNReal.ofReal (μ.real univ / m) := by
  have hm₀ : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hm_top : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcov := TauCeti.coveringNumber_mul_le_measure_cthickening (μ := μ)
    (A := (univ : Set X)) (ε := Real.toNNReal ε) (m := ENNReal.ofReal m) fun x _ ↦ by
      simpa only [Real.coe_toNNReal ε hε.le] using hball x
  have hle : (Metric.coveringNumber (Real.toNNReal ε) (univ : Set X) : ℝ≥0∞) *
      ENNReal.ofReal m ≤ ENNReal.ofReal (μ.real univ) := by
    refine hcov.trans ((measure_mono (subset_univ _)).trans_eq ?_)
    exact (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
  rw [← ENNReal.le_div_iff_mul_le (.inl hm₀) (.inl hm_top), ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_inv_of_pos hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
    inv_mul_eq_div] at hle
  exact hle

/-- Extraction of a finite internal `ε`-cover `C : Finset X` of `univ : Set X` with cardinality
at most `μ.real univ / m` from a uniform lower bound `m > 0` on closed `(ε / 2)`-balls. -/
theorem exists_finset_isCover_card_le_of_le_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hball : ∀ x : X, ENNReal.ofReal m ≤ μ (Metric.closedBall x (ε / 2))) :
    ∃ C : Finset X, Metric.IsCover (Real.toNNReal ε) univ (C : Set X) ∧
      (C.card : ℝ) ≤ μ.real univ / m := by
  have hm₀ : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hμ_top : μ (Metric.cthickening (((Real.toNNReal ε : ℝ≥0) : ℝ) / 2) (univ : Set X)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ univ) (measure_mono (subset_univ _))
  obtain ⟨C, _, hCcov, -, hCcard⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
    (μ := μ) (A := (univ : Set X)) (ε := Real.toNNReal ε) (m := ENNReal.ofReal m)
    (fun x _ ↦ by simpa only [Real.coe_toNNReal ε hε.le] using hball x) hm₀ hμ_top
  refine ⟨C, hCcov, (le_div_iff₀ hm).mpr ?_⟩
  have hreal : ENNReal.ofReal ((C.card : ℝ) * m) ≤ ENNReal.ofReal (μ.real univ) := by
    rw [Measure.real, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    exact hCcard.trans (measure_mono (subset_univ _))
  exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp hreal

end Metric

/-! ### 2. Sup-Norm Covering and Pointwise Separability of Bounded Lipschitz Classes -/
namespace ProbabilityTheory

section SupCoveringAPI

/-- Restricting the domain `Ω₂` to a subset `Ω₁ ⊆ Ω₂` preserves `IsSupNet`. -/
theorem IsSupNet.mono_domain {α : Type*} {Ω₁ Ω₂ : Set α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {𝒩 : Finset (α → ℝ)} (h : IsSupNet Ω₂ ε ℱ 𝒩) (hsub : Ω₁ ⊆ Ω₂) : IsSupNet Ω₁ ε ℱ 𝒩 :=
  fun f hf ↦ let ⟨g, hg, hd⟩ := h f hf; ⟨g, hg, fun x hx ↦ hd x (hsub hx)⟩

/-- Monotonicity of `supCoveringNumber` under domain inclusion `Ω₁ ⊆ Ω₂`. -/
theorem supCoveringNumber_mono_domain {α : Type*} {Ω₁ Ω₂ : Set α} (hsub : Ω₁ ⊆ Ω₂)
    (ε : ℝ) (ℱ : Set (α → ℝ)) : supCoveringNumber Ω₁ ε ℱ ≤ supCoveringNumber Ω₂ ε ℱ := by
  by_cases htop : supCoveringNumber Ω₂ ε ℱ = ⊤
  · simp [htop]
  · let m : ℕ := (supCoveringNumber Ω₂ ε ℱ).toNat
    have hm_eq : (m : ℕ∞) = supCoveringNumber Ω₂ ε ℱ := ENat.natCast_toNat htop
    have hle : (supCoveringNumber Ω₂ ε ℱ : ℝ≥0∞) ≤ ENNReal.ofReal (m : ℝ) := by
      rw [← hm_eq, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    obtain ⟨𝒩, h𝒩, hcard⟩ :=
      exists_isSupNet_card_le_of_supCoveringNumber_le (Nat.cast_nonneg m) hle
    have hcard_nat : 𝒩.card ≤ m := Nat.cast_le.mp hcard
    exact (h𝒩.mono_domain hsub).supCoveringNumber_le_card.trans
      (hm_eq ▸ (mod_cast hcard_nat : (𝒩.card : ℕ∞) ≤ (m : ℕ∞)))

private lemma exists_finset_grid_Icc {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B) :
    ∃ G : Finset ℝ, (G.card : ℝ) ≤ 4 * B / ε ∧ ∀ t ∈ Icc (-B) B, ∃ v ∈ G, |t - v| ≤ ε / 2 := by
  classical
  by_cases h2B : 2 * B < ε
  · refine ⟨{0}, ?_, fun t ht ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    · simpa [Finset.card_singleton, Nat.cast_one] using (one_le_div hε).mpr hεB
    · rw [sub_zero]
      exact (abs_le.mpr ht).trans (by linarith)
  · push Not at h2B
    let m : ℕ := Nat.ceil (2 * B / ε)
    have h1_le : (1 : ℝ) ≤ 2 * B / ε := (one_le_div hε).mpr h2B
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
    have hm_le : (m : ℝ) ≤ 4 * B / ε :=
      calc (m : ℝ) ≤ 2 * B / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        _ ≤ 2 * B / ε + 2 * B / ε := add_le_add le_rfl h1_le
        _ = 4 * B / ε := by ring
    have hm_ge : 2 * B ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
    let v : Fin m → ℝ := fun k ↦ -B + (2 * (k : ℝ) + 1) * (ε / 2)
    let G : Finset ℝ := Finset.univ.image v
    refine ⟨G, (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))).trans hm_le,
      fun t ht ↦ ?_⟩
    let kNat : ℕ := min (m - 1) (Nat.floor ((t + B) / ε))
    have hk_lt : kNat < m := (min_le_left _ _).trans_lt (Nat.sub_lt hm_pos zero_lt_one)
    refine ⟨v ⟨kNat, hk_lt⟩, Finset.mem_image_of_mem v (Finset.mem_univ _), ?_⟩
    have htB_nn : 0 ≤ (t + B) / ε := div_nonneg (by linarith [ht.1]) hε.le
    have hk_lo : (kNat : ℝ) * ε ≤ t + B := by
      by_cases hcase : Nat.floor ((t + B) / ε) ≤ m - 1
      · have hfl := Nat.floor_le htB_nn
        rw [show kNat = Nat.floor ((t + B) / ε) from min_eq_right hcase]
        exact (le_div_iff₀ hε).mp hfl
      · have hm1 : (m - 1 : ℕ) ≤ Nat.floor ((t + B) / ε) := by omega
        have hfl := (Nat.cast_le (α := ℝ)).mpr hm1 |>.trans (Nat.floor_le htB_nn)
        rw [show kNat = m - 1 from min_eq_left hm1]
        exact (le_div_iff₀ hε).mp hfl
    have hk_hi : t + B ≤ ((kNat : ℝ) + 1) * ε := by
      by_cases hcase : Nat.floor ((t + B) / ε) ≤ m - 1
      · have hfl := Nat.lt_floor_add_one ((t + B) / ε)
        rw [show kNat = Nat.floor ((t + B) / ε) from min_eq_right hcase]
        exact ((div_lt_iff₀ hε).mp hfl).le
      · have hm1 : m - 1 ≤ Nat.floor ((t + B) / ε) := by omega
        rw [show kNat = m - 1 from min_eq_left hm1, Nat.cast_sub hm_pos, Nat.cast_one,
          sub_add_cancel]
        linarith [ht.2]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp only [v] <;> linarith

/-- Uniform covering number bound on any finite domain `S : Finset α` for a class uniformly
bounded by `M` on `S`: `supCoveringNumber (S : Set α) ε ℱ ≤ (4 * M / ε) ^ S.card`. -/
theorem supCoveringNumber_finset_le_of_bounded {α : Type*} (S : Finset α) {ℱ : Set (α → ℝ)}
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ 4 * M)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ S, |f y| ≤ M) :
    (supCoveringNumber (S : Set α) ε ℱ : ℝ≥0∞) ≤ ENNReal.ofReal ((4 * M / ε) ^ S.card) := by
  classical
  obtain ⟨G, hG_card, hG_cov⟩ := exists_finset_grid_Icc hM hε hεM
  let lift : (↥S → ↥G) → (α → ℝ) := fun φ y ↦ if hy : y ∈ S then (φ ⟨y, hy⟩ : ℝ) else 0
  let 𝒩 : Finset (α → ℝ) := (Finset.univ : Finset (↥S → ↥G)).image lift
  have hnet : IsSupNet (S : Set α) ε ℱ 𝒩 := by
    refine isSupNet_iff.mpr fun f hf ↦ ?_
    have hex : ∀ s : ↥S, ∃ v : ↥G, |f s.val - (v : ℝ)| ≤ ε / 2 := fun s ↦ by
      obtain ⟨v, hvG, hv⟩ := hG_cov (f s.val) (abs_le.mp (hbdd f hf s.val s.property))
      exact ⟨⟨v, hvG⟩, hv⟩
    choose φ hφ using hex
    refine ⟨lift φ, Finset.mem_image_of_mem lift (Finset.mem_univ φ), fun y hy ↦ ?_⟩
    have hyS : y ∈ S := Finset.mem_coe.mp hy
    simpa only [lift, dite_eq_left hyS] using (hφ ⟨y, hyS⟩).trans (half_le_self hε.le)
  have h𝒩_card : (𝒩.card : ℝ) ≤ (4 * M / ε) ^ S.card := by
    have h1 : 𝒩.card ≤ G.card ^ S.card := by
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_univ, Fintype.card_coe]
    calc (𝒩.card : ℝ) ≤ ((G.card ^ S.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
      _ = (G.card : ℝ) ^ S.card := by push_cast; rfl
      _ ≤ (4 * M / ε) ^ S.card := pow_le_pow_left₀ (Nat.cast_nonneg _) hG_card _
  calc (supCoveringNumber (S : Set α) ε ℱ : ℝ≥0∞)
      ≤ (𝒩.card : ℝ≥0∞) := ENat.toENNReal_mono hnet.supCoveringNumber_le_card
    _ = ENNReal.ofReal (𝒩.card : ℝ) := (ENNReal.ofReal_natCast 𝒩.card).symm
    _ ≤ ENNReal.ofReal ((4 * M / ε) ^ S.card) := ENNReal.ofReal_le_ofReal h𝒩_card

/-- Sup-norm covering bound for bounded Lipschitz functions `Metric.lipschitzBoundedBySet X L B`:
given any finite `(ε / (2 * L))`-cover `C : Finset X` of `univ`, the `univ`-uniform `ε`-covering
number is at most `(4 * B / ε) ^ C.card` for `0 < ε ≤ 4 * B`. -/
theorem supCoveringNumber_lipschitzBoundedBySet_le {X : Type*} [PseudoMetricSpace X]
    {L B ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B)
    {C : Finset X} (hC : Metric.IsCover (Real.toNNReal (ε / (2 * L))) univ (C : Set X)) :
    (supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * B / ε) ^ C.card) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have hnet : IsSupNet (univ : Set X) ε (Metric.lipschitzBoundedBySet X L B) {(0 : X → ℝ)} :=
      isSupNet_iff.mpr fun _ _ ↦ ⟨0, Finset.mem_singleton_self 0, fun x _ ↦ isEmptyElim x⟩
    have h1_le : (1 : ℝ) ≤ (4 * B / ε) ^ C.card :=
      one_le_pow₀ ((one_le_div hε).mpr hεB)
    calc (supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) : ℝ≥0∞)
        ≤ (({(0 : X → ℝ)} : Finset (X → ℝ)).card : ℝ≥0∞) :=
          ENat.toENNReal_mono hnet.supCoveringNumber_le_card
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal ((4 * B / ε) ^ C.card) := ENNReal.ofReal_le_ofReal h1_le
  · obtain ⟨G, hG_card, hG_cov⟩ := exists_finset_grid_Icc hB hε hεB
    have hε2L : 0 ≤ ε / (2 * L) := by positivity
    have hproj : ∀ x : X, ∃ c : ↥C, dist x (c : X) ≤ ε / (2 * L) := fun x ↦ by
      obtain ⟨c, hcC, hdist⟩ := hC (mem_univ x)
      refine ⟨⟨c, Finset.mem_coe.mp hcC⟩, ?_⟩
      change edist x c ≤ (Real.toNNReal (ε / (2 * L)) : ℝ≥0∞) at hdist
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), Real.coe_toNNReal _ hε2L] at hdist
      exact hdist
    choose proj hproj_dist using hproj
    let lift : (↥C → ↥G) → (X → ℝ) := fun φ x ↦ (φ (proj x) : ℝ)
    let 𝒩 : Finset (X → ℝ) := (Finset.univ : Finset (↥C → ↥G)).image lift
    have hnet : IsSupNet (univ : Set X) ε (Metric.lipschitzBoundedBySet X L B) 𝒩 := by
      refine isSupNet_iff.mpr fun f hf ↦ ?_
      have hex : ∀ c : ↥C, ∃ v : ↥G, |f c.val - (v : ℝ)| ≤ ε / 2 := fun c ↦ by
        obtain ⟨v, hvG, hv⟩ := hG_cov (f c.val) (abs_le.mp (hf.1 c.val))
        exact ⟨⟨v, hvG⟩, hv⟩
      choose φ hφ using hex
      refine ⟨lift φ, Finset.mem_image_of_mem lift (Finset.mem_univ φ), fun x _ ↦ ?_⟩
      have hlip : |f x - f (proj x : X)| ≤ ε / 2 := by
        calc |f x - f (proj x : X)| ≤ L * dist x (proj x : X) := hf.2 x (proj x : X)
          _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left (hproj_dist x) hL.le
          _ = ε / 2 := by field_simp [hL.ne']
      calc |f x - lift φ x|
          ≤ |f x - f (proj x : X)| + |f (proj x : X) - (φ (proj x) : ℝ)| := abs_sub_le ..
        _ ≤ ε / 2 + ε / 2 := add_le_add hlip (hφ (proj x))
        _ = ε := add_halves ε
    have h𝒩_card : (𝒩.card : ℝ) ≤ (4 * B / ε) ^ C.card := by
      have h1 : 𝒩.card ≤ G.card ^ C.card := by
        refine Finset.card_image_le.trans ?_
        simp [Finset.card_univ, Fintype.card_coe]
      calc (𝒩.card : ℝ) ≤ ((G.card ^ C.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
        _ = (G.card : ℝ) ^ C.card := by push_cast; rfl
        _ ≤ (4 * B / ε) ^ C.card := pow_le_pow_left₀ (Nat.cast_nonneg _) hG_card _
    calc (supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) : ℝ≥0∞)
        ≤ (𝒩.card : ℝ≥0∞) := ENat.toENNReal_mono hnet.supCoveringNumber_le_card
      _ = ENNReal.ofReal (𝒩.card : ℝ) := (ENNReal.ofReal_natCast 𝒩.card).symm
      _ ≤ ENNReal.ofReal ((4 * B / ε) ^ C.card) := ENNReal.ofReal_le_ofReal h𝒩_card

/-- When `0 ≤ L`, `0 ≤ B`, and `B ≤ ε`, `{0}` is a `univ`-uniform `ε`-net for
`Metric.lipschitzBoundedBySet X L B`, so the covering number equals `1`. -/
theorem supCoveringNumber_lipschitzBoundedBySet_eq_one_of_le {X : Type*} [PseudoMetricSpace X]
    {L B ε : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hBε : B ≤ ε) :
    supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) = 1 := by
  have hnet : IsSupNet (univ : Set X) ε (Metric.lipschitzBoundedBySet X L B) {(0 : X → ℝ)} :=
    isSupNet_iff.mpr fun f hf ↦ ⟨0, Finset.mem_singleton_self 0, fun x _ ↦ by
      simpa only [Pi.zero_apply, sub_zero] using (hf.1 x).trans hBε⟩
  have hle : supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) ≤ 1 :=
    hnet.supCoveringNumber_le_card.trans (by simp)
  have hpos : 0 < supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) :=
    supCoveringNumber_pos_iff.mpr ⟨0, Metric.zero_mem_lipschitzBoundedBySet hL hB⟩
  exact le_antisymm hle (Order.one_le_iff_pos.mpr hpos)

/-- When `0 ≤ L`, `0 ≤ B`, and `B ≤ ε`,
`supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) ≤ 1`. -/
theorem supCoveringNumber_lipschitzBoundedBySet_le_one_of_le {X : Type*} [PseudoMetricSpace X]
    {L B ε : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hBε : B ≤ ε) :
    supCoveringNumber univ ε (Metric.lipschitzBoundedBySet X L B) ≤ 1 :=
  (supCoveringNumber_lipschitzBoundedBySet_eq_one_of_le hL hB hBε).le

end SupCoveringAPI

section SeparableLipschitz

private lemma exists_rat_abs_le_and_sub_le {B t δ : ℝ} (hB : 0 < B) (ht : t ∈ Icc (-B) B)
    (hδ : 0 < δ) : ∃ q : ℚ, |(q : ℝ)| ≤ B ∧ |(q : ℝ) - t| ≤ δ := by
  rcases le_or_gt 0 t with ht0 | ht0
  · obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (max_lt (by linarith : -B < t) (sub_lt_self t hδ))
    refine ⟨q, abs_le.mpr ⟨(le_max_left _ _).trans hlo.le, hhi.le.trans ht.2⟩,
      abs_sub_le_iff.mpr ⟨by linarith, by linarith [le_max_right (-B) (t - δ)]⟩⟩
  · obtain ⟨q, hlo, hhi⟩ :=
      exists_rat_btwn (lt_min (by linarith : t < B) (lt_add_of_pos_right t hδ))
    refine ⟨q, abs_le.mpr ⟨ht.1.trans hlo.le, hhi.le.trans (min_le_left _ _)⟩,
      abs_sub_le_iff.mpr ⟨by linarith [min_le_right B (t + δ)], by linarith⟩⟩

/-- Every bounded Lipschitz class `Metric.lipschitzBoundedBySet X L B` on a separable
pseudometric space `X` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_lipschitzBoundedBySet_of_separableSpace {X : Type*}
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] (L B : ℝ) :
    HasCountablePointwiseDense (Metric.lipschitzBoundedBySet X L B) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact HasCountablePointwiseDense.of_countable (Set.toFinite _).countable
  · obtain ⟨x₀⟩ := hX
    have : Nonempty X := ⟨x₀⟩
    rcases lt_trichotomy B 0 with hB | rfl | hB
    · have hempty : Metric.lipschitzBoundedBySet X L B = ∅ := by
        ext f; simp only [mem_empty_iff_false, iff_false]
        intro hf; linarith [abs_nonneg (f x₀), hf.1 x₀]
      rw [hempty]; exact hasCountablePointwiseDense_empty
    · have hsub : Metric.lipschitzBoundedBySet X L 0 ⊆ {(0 : X → ℝ)} := fun f hf ↦ by
        simp only [mem_singleton_iff]; ext x
        exact abs_nonpos_iff.mp (Metric.mem_lipschitzBoundedBySet_iff.mp hf |>.1 x)
      exact HasCountablePointwiseDense.of_countable ((countable_singleton _).mono hsub)
    · by_cases hL : L < 0
      · by_cases hdist : ∃ x y : X, 0 < dist x y
        · obtain ⟨x, y, hxy⟩ := hdist
          have hempty : Metric.lipschitzBoundedBySet X L B = ∅ := by
            ext f; simp only [mem_empty_iff_false, iff_false]
            intro hf
            have hneg : L * dist x y < 0 := mul_neg_of_neg_of_pos hL hxy
            linarith [abs_nonneg (f x - f y), hf.2 x y]
          rw [hempty]; exact hasCountablePointwiseDense_empty
        · push Not at hdist
          have hzero_dist : ∀ x y : X, dist x y = 0 := fun x y ↦
            le_antisymm (hdist x y) dist_nonneg
          have himg : Metric.lipschitzBoundedBySet X L B =
              (fun (c : ℝ) (_ : X) ↦ c) '' Icc (-B) B := by
            ext f; refine ⟨fun hf ↦ ⟨f x₀, abs_le.mp (hf.1 x₀), funext fun x ↦ ?_⟩, ?_⟩
            · have hd := hf.2 x₀ x
              rw [hzero_dist x₀ x, mul_zero] at hd
              exact eq_of_abs_sub_eq_zero (le_antisymm hd (abs_nonneg _))
            · rintro ⟨c, hc, rfl⟩
              exact Metric.mem_lipschitzBoundedBySet_iff.mpr
                ⟨fun _ ↦ abs_le.mpr hc,
                  fun x y ↦ by rw [hzero_dist x y, mul_zero, sub_self, abs_zero]⟩
          rw [himg]
          exact hasCountablePointwiseDense_image_of_continuous (Icc (-B) B) (fun c _ ↦ c)
            fun _ ↦ continuous_id
      · push Not at hL
        obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq X
        let T : ℕ → Type _ := fun k ↦ { q : Fin (k + 1) → ℚ // ∀ i, |(q i : ℝ)| ≤ B }
        let φ : ∀ k, T k → (X → ℝ) := fun k q ↦
          Metric.mcShaneApprox (fun i : Fin (k + 1) ↦ d i) L B (fun i ↦ (q.val i : ℝ))
        let ℱ₀ : Set (X → ℝ) := ⋃ k : ℕ, Set.range (φ k)
        refine ⟨ℱ₀, ?_, ?_, fun f hf ↦ ?_⟩
        · refine iUnion_subset fun k ↦ ?_
          rintro _ ⟨q, rfl⟩
          exact Metric.mcShaneApprox_mem_lipschitzBoundedBySet _ hL hB.le q.property
        · refine countable_iUnion fun k ↦ countable_range (φ k)
        · have hq_ex : ∀ k : ℕ, ∃ q : T k,
              ∀ i : Fin (k + 1), |((q.val i : ℝ)) - f (d i)| ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
            have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            have hi : ∀ i : Fin (k + 1),
                ∃ qi : ℚ, |(qi : ℝ)| ≤ B ∧ |(qi : ℝ) - f (d i)| ≤ 1 / ((k : ℝ) + 1) :=
              fun i ↦ exists_rat_abs_le_and_sub_le hB (abs_le.mp (hf.1 (d i))) hk_pos
            choose q hq using hi
            exact ⟨⟨q, fun i ↦ (hq i).1⟩, fun i ↦ (hq i).2⟩
          choose q hq_err using hq_ex
          let u : ℕ → X → ℝ := fun k ↦ φ k (q k)
          refine ⟨u, fun k ↦ mem_iUnion.mpr ⟨k, mem_range_self (q k)⟩, fun x ↦ ?_⟩
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hL1 : (0 : ℝ) < L + 1 := by linarith
          obtain ⟨m, hm⟩ := hd_dense.exists_dist_lt x (by positivity : (0 : ℝ) < ε / (4 * (L + 1)))
          refine ⟨max m (Nat.ceil (6 / ε)), fun k hk ↦ ?_⟩
          have hmk : m < k + 1 := Nat.lt_succ_of_le ((le_max_left _ _).trans hk)
          let i₀ : Fin (k + 1) := ⟨m, hmk⟩
          have hlip_q : ∀ i j : Fin (k + 1),
              |((q k).val i : ℝ) - ((q k).val j : ℝ)| ≤
                L * dist (d i) (d j) + 2 * (1 / ((k : ℝ) + 1)) := fun i j ↦ by
            have htri : |((q k).val i : ℝ) - ((q k).val j : ℝ)| ≤
                |((q k).val i : ℝ) - f (d i)| + |f (d i) - f (d j)| +
                  |f (d j) - ((q k).val j : ℝ)| := by
              have h1 := abs_add_le (((q k).val i : ℝ) - f (d i)) (f (d i) - f (d j))
              have h2 := abs_add_le (((q k).val i : ℝ) - f (d i) + (f (d i) - f (d j)))
                (f (d j) - ((q k).val j : ℝ))
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                h2.trans (add_le_add h1 le_rfl)
            rw [abs_sub_comm (f (d j))] at htri
            linarith [hq_err k i, hq_err k j, hf.2 (d i) (d j)]
          have hmc_err : |((q k).val i₀ : ℝ) - u k (d i₀)| ≤ 2 * (1 / ((k : ℝ) + 1)) :=
            Metric.abs_sub_mcShaneApprox_comp_le (fun i : Fin (k + 1) ↦ d i) hL
              (by positivity) (q k).property hlip_q i₀
          have hu_lip := Metric.mcShaneApprox_mem_lipschitzBoundedBySet
            (fun i : Fin (k + 1) ↦ d i) hL hB.le (q k).property
          have htri_u : |u k x - f x| ≤
              |u k x - u k (d m)| + |u k (d m) - f (d m)| + |f (d m) - f x| := by
            calc |u k x - f x| ≤ |u k x - u k (d m)| + |u k (d m) - f x| := abs_sub_le ..
              _ ≤ |u k x - u k (d m)| + (|u k (d m) - f (d m)| + |f (d m) - f x|) :=
                  add_le_add le_rfl (abs_sub_le ..)
              _ = |u k x - u k (d m)| + |u k (d m) - f (d m)| + |f (d m) - f x| := by ring
          have hmid : |u k (d m) - f (d m)| ≤ 3 * (1 / ((k : ℝ) + 1)) := by
            have hdi₀ : d i₀ = d m := rfl
            rw [← hdi₀]
            calc |u k (d i₀) - f (d i₀)|
                ≤ |u k (d i₀) - ((q k).val i₀ : ℝ)| + |((q k).val i₀ : ℝ) - f (d i₀)| :=
                  abs_sub_le ..
              _ = |((q k).val i₀ : ℝ) - u k (d i₀)| + |((q k).val i₀ : ℝ) - f (d i₀)| := by
                  rw [abs_sub_comm]
              _ ≤ 2 * (1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) := add_le_add hmc_err (hq_err k i₀)
              _ = 3 * (1 / ((k : ℝ) + 1)) := by ring
          have hdist_dm : 2 * L * dist x (d m) < ε / 2 := by
            calc 2 * L * dist x (d m) ≤ 2 * L * (ε / (4 * (L + 1))) :=
                  mul_le_mul_of_nonneg_left hm.le (by positivity)
              _ = (L / (2 * (L + 1))) * ε := by field_simp; ring
              _ < (1 / 2) * ε := by
                  refine mul_lt_mul_of_pos_right ?_ hε
                  rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
                  linarith
              _ = ε / 2 := by ring
          have hk_ceil : 3 * (1 / ((k : ℝ) + 1)) < ε / 2 := by
            have hceil : 6 / ε ≤ (k : ℝ) :=
              (Nat.le_ceil (6 / ε)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
            have hlt : 6 / ε < (k : ℝ) + 1 := by linarith
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [mul_one_div, div_lt_div_iff₀ hk1 zero_lt_two]
            have h6 : 6 < ε * ((k : ℝ) + 1) := (div_lt_iff₀' hε).mp hlt
            linarith
          have hfx_lip : |f (d m) - f x| ≤ L * dist x (d m) := by
            rw [dist_comm]; exact hf.2 (d m) x
          rw [Real.dist_eq]
          linarith [htri_u, hu_lip.2 x (d m), hfx_lip, hmid, hdist_dm, hk_ceil]

end SeparableLipschitz

/-! ### 3. Positive-Truncation $L^\infty$ Dudley Entropy Integral Theorems -/
section PositiveDudley

private lemma intervalIntegrable_trunc_ext {N : ℝ → ℝ} {δ M : ℝ} {n : ℕ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < M) (hNδ : 1 ≤ N δ)
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    let N_x : ℝ → ℝ := fun ε ↦ if δ ≤ ε then N ε else max (N δ) ((4 * M / ε) ^ n)
    ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N_x ε))) volume t M := by
  intro N_x t ht
  have hM : 0 < M := hδ_pos.trans hδ_lt
  have hM_int : IntervalIntegrable (fun ε ↦ √(Real.log (N_x ε))) volume δ M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_lt.le] at hint ⊢
    refine hint.congr_fun (fun ε hε ↦ ?_) measurableSet_Ioc
    simp only [N_x, ite_eq_left (le_of_lt hε.1)]
  by_cases htδ : δ ≤ t
  · exact hM_int.mono_set
      (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨htδ, ht.2⟩))
        (mem_uIcc.mpr (Or.inl ⟨hδ_lt.le, le_rfl⟩)))
  · push Not at htδ
    have h0δ_int : IntervalIntegrable (fun ε ↦ √(Real.log (N_x ε))) volume 0 δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le, IntegrableOn,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcont : ContinuousOn (fun ε ↦ √(Real.log (N_x ε))) (Ioo 0 δ) := by
        have hcont_r : ContinuousOn (fun ε : ℝ ↦ √(Real.log (N δ ⊔ (4 * M / ε) ^ n)))
            (Ioo 0 δ) := by
          refine ContinuousOn.sqrt (ContinuousOn.log ?_ fun ε hε ↦ ?_)
          · exact ContinuousOn.sup continuousOn_const
              ((continuousOn_const.div continuousOn_id fun (ε : ℝ) (hε : ε ∈ Ioo 0 δ) ↦
                hε.1.ne').pow n)
          · exact (zero_lt_one.trans_le hNδ |>.trans_le le_sup_left).ne'
        refine hcont_r.congr fun ε hε ↦ ?_
        simp only [N_x, ite_eq_right (not_le_of_gt hε.2)]
      let bound : ℝ → ℝ := fun ε ↦ √(Real.log (N δ)) + √((n : ℝ) * (4 * M)) * ε ^ (-(1 / 2 : ℝ))
      have hbound_int : IntegrableOn bound (Ioo 0 δ) := by
        have h1 : IntegrableOn (fun _ : ℝ ↦ √(Real.log (N δ))) (Ioo 0 δ) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have h2 : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) (Ioo 0 δ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le).mp
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
        exact h1.add (h2.const_mul _)
      refine hbound_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hN_eq : N_x ε = max (N δ) ((4 * M / ε) ^ n) := ite_eq_right (not_le_of_gt hε.2)
      rw [hN_eq]
      have h1_ratio : 1 ≤ 4 * M / ε := (one_le_div hε.1).mpr (by linarith [hε.2, hδ_lt])
      have h1_pow : 1 ≤ (4 * M / ε) ^ n := one_le_pow₀ h1_ratio
      have hlog_N : 0 ≤ Real.log (N δ) := Real.log_nonneg hNδ
      have hlog_pow : Real.log ((4 * M / ε) ^ n) ≤ (n : ℝ) * (4 * M / ε) := by
        rw [Real.log_pow]
        exact mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (Nat.cast_nonneg n)
      have hlog_max : Real.log (max (N δ) ((4 * M / ε) ^ n)) ≤
          Real.log (N δ) + (n : ℝ) * (4 * M / ε) := by
        rcases le_total (N δ) ((4 * M / ε) ^ n) with hmax | hmax
        · rw [max_eq_right hmax]
          exact hlog_pow.trans (le_add_of_nonneg_left hlog_N)
        · rw [max_eq_left hmax]
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (by positivity))
      have hsqrt_add : √(Real.log (N δ) + (n : ℝ) * (4 * M / ε)) ≤
          √(Real.log (N δ)) + √((n : ℝ) * (4 * M / ε)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt hlog_N, Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (Real.log (N δ)), Real.sqrt_nonneg ((n : ℝ) * (4 * M / ε))]
      have hsqrt_rpow : √((n : ℝ) * (4 * M / ε)) =
          √((n : ℝ) * (4 * M)) * ε ^ (-(1 / 2 : ℝ)) := by
        rw [show (n : ℝ) * (4 * M / ε) = ((n : ℝ) * (4 * M)) * ε⁻¹ by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ε⁻¹, Real.inv_rpow hε.1.le,
          Real.rpow_neg hε.1.le]
      exact (Real.sqrt_le_sqrt hlog_max).trans (hsqrt_add.trans_eq (by rw [hsqrt_rpow]))
    have htδ_int : IntervalIntegrable (fun ε ↦ √(Real.log (N_x ε))) volume t δ :=
      h0δ_int.mono_set
        (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨ht.1, htδ.le⟩))
          (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, le_rfl⟩)))
    exact htδ_int.trans hM_int

/-- Positive-truncation `(2, 12)` one-sided $L^\infty$ Dudley entropy integral bound requiring
monotonicity, `1 ≤ N ε`, `supCoveringNumber` upper bounds, and interval integrability ONLY on
`[δ, M)` for `0 < δ ≤ M`. -/
theorem empiricalRademacherComplexity_le_two_mul_dudley_truncated_of_pos {α : Type*} {n : ℕ}
    (hn : 0 < n) {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)}
    (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ) {M : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, δ ≤ a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ico δ M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ico δ M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    empiricalRademacherComplexity ℱ x ≤
      2 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) := by
  have hM : 0 < M := hδ_pos.trans_le hδM
  rcases eq_or_lt_of_le hδM with rfl | hδ_lt
  · have hrad : empiricalRademacherComplexity ℱ x ≤ δ :=
      (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨δ, fun f hf i ↦ hbdd f hf (x i) (hx i)⟩).trans
        (absEmpiricalRademacherComplexity_le_of_bdd hδ_pos.le fun f hf i ↦ hbdd f hf (x i) (hx i))
    rw [intervalIntegral.integral_same, mul_zero, add_zero]
    linarith
  · classical
    let Ω_x_fin : Finset α := Finset.image x Finset.univ
    let Ω_x : Set α := (Ω_x_fin : Set α)
    have hx' : ∀ i, x i ∈ Ω_x := fun i ↦
      Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
    have hΩ_sub : Ω_x ⊆ Ω := fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hx i
    have hbdd' : ∀ f ∈ ℱ, ∀ y ∈ Ω_x, |f y| ≤ M := fun f hf y hy ↦ hbdd f hf y (hΩ_sub hy)
    have hNδ : 1 ≤ N δ := hN_ge δ ⟨le_rfl, hδ_lt⟩
    let N_x : ℝ → ℝ := fun ε ↦ if δ ≤ ε then N ε else max (N δ) ((4 * M / ε) ^ n)
    have hN_x_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N_x b ≤ N_x a := by
      intro a b ha hab hbM
      have hb_pos : 0 < b := ha.trans_le hab
      by_cases hδa : δ ≤ a
      · have hδb : δ ≤ b := hδa.trans hab
        simp only [N_x, ite_eq_left hδa, ite_eq_left hδb]
        exact hN_anti hδa hab hbM
      · push Not at hδa
        by_cases hδb : δ ≤ b
        · simp only [N_x, ite_eq_left hδb, ite_eq_right (not_le_of_gt hδa)]
          exact (hN_anti le_rfl hδb hbM).trans (le_max_left _ _)
        · push Not at hδb
          simp only [N_x, ite_eq_right (not_le_of_gt hδa), ite_eq_right (not_le_of_gt hδb)]
          refine max_le_max le_rfl (pow_le_pow_left₀ (by positivity) ?_ n)
          exact div_le_div_of_nonneg_left (by positivity) ha hab
    have hN_x_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N_x ε := fun ε hε ↦ by
      by_cases hδε : δ ≤ ε
      · simp only [N_x, ite_eq_left hδε]
        exact hN_ge ε ⟨hδε, hε.2⟩
      · simp only [N_x, ite_eq_right hδε]
        exact hNδ.trans (le_max_left _ _)
    have hN_x_cov : ∀ ε ∈ Ioo 0 M, supCoveringNumber Ω_x ε ℱ ≤ ENNReal.ofReal (N_x ε) := by
      intro ε hε
      by_cases hδε : δ ≤ ε
      · simp only [N_x, ite_eq_left hδε]
        exact (ENat.toENNReal_mono (supCoveringNumber_mono_domain hΩ_sub ε ℱ)).trans
          (hN_cov ε ⟨hδε, hε.2⟩)
      · simp only [N_x, ite_eq_right hδε]
        have hfin_cov := supCoveringNumber_finset_le_of_bounded Ω_x_fin (ℱ := ℱ) hM hε.1
          (hε.2.le.trans (by linarith)) (fun f hf y hy ↦ hbdd f hf y (hΩ_sub hy))
        have h1_ratio : 1 ≤ 4 * M / ε := (one_le_div hε.1).mpr (by linarith [hε.2])
        have hcard_le : Ω_x_fin.card ≤ n :=
          Finset.card_image_le.trans (by simp)
        have hpow_le : (4 * M / ε) ^ Ω_x_fin.card ≤ (4 * M / ε) ^ n :=
          pow_le_pow_right₀ h1_ratio hcard_le
        exact hfin_cov.trans (ENNReal.ofReal_le_ofReal (hpow_le.trans (le_max_right _ _)))
    have hint_x : ∀ t ∈ Icc 0 M,
        IntervalIntegrable (fun ε ↦ √(Real.log (N_x ε))) volume t M :=
      intervalIntegrable_trunc_ext hδ_pos hδ_lt hNδ hint
    have hdud := empiricalRademacherComplexity_le_two_mul_dudley_truncated hn hx' hne hsep hM
      hbdd' hN_x_anti hN_x_ge hN_x_cov hδ_pos.le hδM hint_x
    have hint_eq : ∫ ε in δ..M, √(Real.log (N_x ε)) = ∫ ε in δ..M, √(Real.log (N ε)) := by
      rw [intervalIntegral.integral_of_le hδM, intervalIntegral.integral_of_le hδM]
      refine setIntegral_congr_fun measurableSet_Ioc fun ε hε ↦ ?_
      simp only [N_x, ite_eq_left hε.1.le]
    rwa [hint_eq] at hdud

/-- Positive-truncation `(4, 12)` one-sided $L^\infty$ Dudley entropy integral bound requiring
hypotheses only on `[δ, M)` for `0 < δ ≤ M`. -/
theorem empiricalRademacherComplexity_le_dudley_truncated_of_pos {α : Type*} {n : ℕ} (hn : 0 < n)
    {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, δ ≤ a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ico δ M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ico δ M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    empiricalRademacherComplexity ℱ x ≤
      4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (empiricalRademacherComplexity_le_two_mul_dudley_truncated_of_pos hn hx hne hsep hbdd hδ_pos hδM
    hN_anti hN_ge hN_cov hint).trans (add_le_add (by linarith) le_rfl)

private lemma populationRademacherComplexity_le_of_ae_mem {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} {Ω : Set α} (hΩ : P Ωᶜ = 0)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) {B : ℝ}
    (hpt : ∀ x : Fin n → α, (∀ i, x i ∈ Ω) → empiricalRademacherComplexity ℱ x ≤ B) :
    populationRademacherComplexity (Fin n) P ℱ ≤ B := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  have hPnae : ∀ᵐ x ∂Pn, ∀ i : Fin n, x i ∈ Ω := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ (mem_ae_iff.mpr hΩ))
  refine (integral_mono_ae (integrable_empiricalRademacherComplexity_of_bdd P hcnt
    (fun f hf ↦ hmeas f (hsub hf)) hC (fun f hf ↦ hbdd f (hsub hf))) (integrable_const B)
    (hPnae.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]; exact hpt x hx

/-- Positive-truncation `(4, 12)` one-sided $L^\infty$ Dudley bound for
`populationRademacherComplexity` requiring hypotheses only on `[δ, M)` for `0 < δ ≤ M`. -/
theorem populationRademacherComplexity_le_dudley_truncated_of_pos {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Ω : Set α} (hΩ : P Ωᶜ = 0)
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbdd_all : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C)
    {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M)
    {N : ℝ → ℝ} (hN_anti : ∀ ⦃a b : ℝ⦄, δ ≤ a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ico δ M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ico δ M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    populationRademacherComplexity (Fin n) P ℱ ≤
      4 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  populationRademacherComplexity_le_of_ae_mem P hΩ hsep hmeas hC hbdd_all fun _ hx ↦
    empiricalRademacherComplexity_le_dudley_truncated_of_pos hn hx hne hsep hbdd hδ_pos hδM
      hN_anti hN_ge hN_cov hint

private lemma absEmpiricalRademacherComplexity_le_two_mul_on {α : Type*} {n : ℕ} {Ω : Set α}
    {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ) {M : ℝ}
    (hM : 0 < M) (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) :
    absEmpiricalRademacherComplexity ℱ x ≤ 2 * empiricalRademacherComplexity ℱ x := by
  classical
  let cut : (α → ℝ) → (α → ℝ) := fun f z ↦ if z ∈ Ω then f z else 0
  have himg_eval : (fun f i ↦ f (x i)) '' (cut '' ℱ) = (fun f i ↦ f (x i)) '' ℱ := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, funext fun i ↦ by simp [cut, hx i]⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨cut f, mem_image_of_mem cut hf, funext fun i ↦ by simp [cut, hx i]⟩
  have heq1 : absEmpiricalRademacherComplexity (cut '' ℱ) x =
      absEmpiricalRademacherComplexity ℱ x := by
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity,
      absEmpiricalRademacherComplexity_eq_absRademacherComplexity, himg_eval]
  have heq2 : empiricalRademacherComplexity (cut '' ℱ) x = empiricalRademacherComplexity ℱ x := by
    rw [empiricalRademacherComplexity_eq_rademacherComplexity,
      empiricalRademacherComplexity_eq_rademacherComplexity, himg_eval]
  rw [← heq1, ← heq2]
  have hcut0 : (0 : α → ℝ) ∈ cut '' ℱ :=
    ⟨(0 : α → ℝ), h0, by ext z; dsimp [cut]; split_ifs <;> rfl⟩
  refine absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem hcut0 (C := M) ?_ x
  rintro _ ⟨f, hf, rfl⟩ z
  by_cases hz : z ∈ Ω
  · simpa [cut, hz] using hbdd f hf z hz
  · simpa [cut, hz] using hM.le

/-- Positive-truncation `(4, 24)` two-sided $L^\infty$ Dudley bound for
`absEmpiricalRademacherComplexity` when `0 ∈ ℱ`, requiring hypotheses only on `[δ, M)`. -/
theorem absEmpiricalRademacherComplexity_le_dudley_truncated_of_pos_of_zero_mem {α : Type*} {n : ℕ}
    (hn : 0 < n) {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω) {ℱ : Set (α → ℝ)}
    (h0 : (0 : α → ℝ) ∈ ℱ) (hsep : HasCountablePointwiseDense ℱ) {M : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M) {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, δ ≤ a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ico δ M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ico δ M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    absEmpiricalRademacherComplexity ℱ x ≤
      4 * δ + (24 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (absEmpiricalRademacherComplexity_le_two_mul_on hx h0 (hδ_pos.trans_le hδM) hbdd).trans
    ((mul_le_mul_of_nonneg_left
      (empiricalRademacherComplexity_le_two_mul_dudley_truncated_of_pos hn hx ⟨0, h0⟩ hsep hbdd
        hδ_pos hδM hN_anti hN_ge hN_cov hint) zero_le_two).trans_eq (by ring))

/-- Positive-truncation `(4, 24)` two-sided $L^\infty$ Dudley bound for
`absPopulationRademacherComplexity` when `0 ∈ ℱ`, requiring hypotheses only on `[δ, M)`. -/
theorem absPopulationRademacherComplexity_le_dudley_truncated_of_pos_of_zero_mem {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {Ω : Set α} (hΩ : P Ωᶜ = 0) {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbdd_all : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ y ∈ Ω, |f y| ≤ M)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, δ ≤ a → a ≤ b → b < M → N b ≤ N a)
    (hN_ge : ∀ ε ∈ Ico δ M, 1 ≤ N ε)
    (hN_cov : ∀ ε ∈ Ico δ M, supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (N ε))
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume δ M) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤
      4 * δ + (24 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (N ε)) :=
  (absPopulationRademacherComplexity_le_two_mul_of_zero_mem P (Fin n) h0 hsep hmeas hbdd_all).trans
    ((mul_le_mul_of_nonneg_left (populationRademacherComplexity_le_of_ae_mem P hΩ hsep hmeas hC
      hbdd_all fun _ hx ↦ empiricalRademacherComplexity_le_two_mul_dudley_truncated_of_pos hn hx
        ⟨0, h0⟩ hsep hbdd hδ_pos hδM hN_anti hN_ge hN_cov hint) zero_le_two).trans_eq (by ring))

end PositiveDudley

/-! ### 4. Explicit $d \ge 3$ Polynomial-Entropy Dudley Integral Bound -/
section PolyDudleyIntegral

/-- Interval integrability of `ε ↦ √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε))` on `[α, B]`
for `0 < α ≤ B`. -/
theorem intervalIntegrable_sqrt_mul_inv_pow_mul_log {d : ℕ} {α B C₀ L : ℝ} (hα : 0 < α)
    (hαB : α ≤ B) :
    IntervalIntegrable (fun ε ↦ √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε))) volume α B := by
  have huIcc : (uIcc α B) = Icc α B := uIcc_of_le hαB
  have hcont : ContinuousOn (fun ε ↦ √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε))) (Icc α B) := by
    refine ContinuousOn.sqrt ?_
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.mul
        ((continuousOn_const.div continuousOn_id fun (ε : ℝ) (hε : ε ∈ Icc α B) ↦
          (hα.trans_le hε.1).ne').pow d)
    · refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun (ε : ℝ)
        (hε : ε ∈ Icc α B) ↦ (hα.trans_le hε.1).ne') fun ε hε ↦ ?_
      have hε_pos : 0 < ε := hα.trans_le hε.1
      have hB_pos : 0 < B := hα.trans_le hαB
      exact (div_pos (by positivity) hε_pos).ne'
  exact (huIcc ▸ hcont).intervalIntegrable

/-- Explicit Dudley integral bound in dimension `d ≥ 3`: for `0 < α ≤ B`, `0 < C₀`, and `0 < L`,
`∫ ε in α..B, √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε))` is at most
`√(C₀ * (2 * L) ^ d * Real.log (4 * B / α)) * (2 / ((d : ℝ) - 2)) * α ^ (1 - (d : ℝ) / 2)`. -/
theorem integral_sqrt_mul_inv_pow_mul_log_le {d : ℕ} (hd : 3 ≤ d) {α B C₀ L : ℝ}
    (hα : 0 < α) (hαB : α ≤ B) (hC₀ : 0 < C₀) (hL : 0 < L) :
    ∫ ε in α..B, √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε)) ≤
      √(C₀ * (2 * L) ^ d * Real.log (4 * B / α)) * (2 / ((d : ℝ) - 2)) *
        α ^ (1 - (d : ℝ) / 2) := by
  have hB : 0 < B := hα.trans_le hαB
  let K : ℝ := √(C₀ * (2 * L) ^ d * Real.log (4 * B / α))
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  let r : ℝ := -(d : ℝ) / 2
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_ne : r ≠ -1 := by dsimp [r]; linarith
  have h0_not_mem : (0 : ℝ) ∉ uIcc α B := notMem_uIcc_of_lt hα hB
  have hint_lhs := intervalIntegrable_sqrt_mul_inv_pow_mul_log (d := d) (C₀ := C₀) (L := L) hα hαB
  have hint_rhs : IntervalIntegrable (fun ε ↦ K * ε ^ r) volume α B :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_not_mem)).const_mul K
  have hmono_pt : ∀ ε ∈ Icc α B,
      √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε)) ≤ K * ε ^ r := fun ε hε ↦ by
    have hε_pos : 0 < ε := hα.trans_le hε.1
    have hlog_le : Real.log (4 * B / ε) ≤ Real.log (4 * B / α) :=
      Real.log_le_log (div_pos (by positivity) hε_pos)
        (div_le_div_of_nonneg_left (by positivity) hα hε.1)
    have hpow_nn : 0 ≤ C₀ * (2 * L / ε) ^ d := by positivity
    have harg_le : C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε) ≤
        (C₀ * (2 * L) ^ d * Real.log (4 * B / α)) * ε ^ (-(d : ℝ)) := by
      have hpow_eq : (2 * L / ε) ^ d = (2 * L) ^ d * ε ^ (-(d : ℝ)) := by
        rw [div_pow, Real.rpow_neg hε_pos.le, Real.rpow_natCast, div_eq_mul_inv]
      calc C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε)
          ≤ C₀ * (2 * L / ε) ^ d * Real.log (4 * B / α) :=
            mul_le_mul_of_nonneg_left hlog_le hpow_nn
        _ = (C₀ * (2 * L) ^ d * Real.log (4 * B / α)) * ε ^ (-(d : ℝ)) := by
            rw [hpow_eq]; ring
    have hlogα_nn : 0 ≤ C₀ * (2 * L) ^ d * Real.log (4 * B / α) := by
      have h4 : 1 ≤ 4 * B / α := (one_le_div hα).mpr (by linarith)
      exact mul_nonneg (by positivity) (Real.log_nonneg h4)
    have hsqrt_pow : √(ε ^ (-(d : ℝ))) = ε ^ r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε_pos.le]
      congr 1; dsimp [r]; ring
    calc √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε))
        ≤ √((C₀ * (2 * L) ^ d * Real.log (4 * B / α)) * ε ^ (-(d : ℝ))) :=
          Real.sqrt_le_sqrt harg_le
      _ = K * √(ε ^ (-(d : ℝ))) := Real.sqrt_mul hlogα_nn _
      _ = K * ε ^ r := by rw [hsqrt_pow]
  have hint_mono := intervalIntegral.integral_mono_on hαB hint_lhs hint_rhs hmono_pt
  have hrpow_eval : ∫ ε in α..B, K * ε ^ r = K * ((B ^ (r + 1) - α ^ (r + 1)) / (r + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hr_ne, h0_not_mem⟩)]
  have hexp_eq : r + 1 = 1 - (d : ℝ) / 2 := by dsimp [r]; ring
  have hsub_pos : 0 < (d : ℝ) - 2 := by linarith
  have hden_eq : (B ^ (r + 1) - α ^ (r + 1)) / (r + 1) =
      (α ^ (1 - (d : ℝ) / 2) - B ^ (1 - (d : ℝ) / 2)) * (2 / ((d : ℝ) - 2)) := by
    rw [hexp_eq]
    have hne : (d : ℝ) - 2 ≠ 0 := hsub_pos.ne'
    have h1 : 1 - (d : ℝ) / 2 = -(((d : ℝ) - 2) / 2) := by ring
    rw [h1]
    field_simp
    ring
  have hB_rpow_nn : 0 ≤ B ^ (1 - (d : ℝ) / 2) := Real.rpow_nonneg hB.le _
  have h2d_nn : 0 ≤ 2 / ((d : ℝ) - 2) := by positivity
  calc ∫ ε in α..B, √(C₀ * (2 * L / ε) ^ d * Real.log (4 * B / ε))
      ≤ K * ((B ^ (r + 1) - α ^ (r + 1)) / (r + 1)) := hint_mono.trans_eq hrpow_eval
    _ = K * ((α ^ (1 - (d : ℝ) / 2) - B ^ (1 - (d : ℝ) / 2)) * (2 / ((d : ℝ) - 2))) := by
        rw [hden_eq]
    _ ≤ K * (α ^ (1 - (d : ℝ) / 2) * (2 / ((d : ℝ) - 2))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sub_le_self _ hB_rpow_nn) h2d_nn) hK_nn
    _ = K * (2 / ((d : ℝ) - 2)) * α ^ (1 - (d : ℝ) / 2) := by ring

end PolyDudleyIntegral

end ProbabilityTheory

/-! ### 5. `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/
namespace Metric

private lemma unitInterval_volume_closedBall_ge (x : unitInterval) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : ENNReal.ofReal r ≤ volume (Metric.closedBall x r) := by
  by_cases hhi : (x : ℝ) + r ≤ 1
  · let y : unitInterval := ⟨(x : ℝ) + r, ⟨by linarith [x.property.1], hhi⟩⟩
    have hsub : Icc x y ⊆ Metric.closedBall x r := fun z hz ↦ by
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
      have hz1 : (x : ℝ) ≤ (z : ℝ) := hz.1
      have hz2 : (z : ℝ) ≤ (x : ℝ) + r := hz.2
      exact ⟨by linarith, by linarith⟩
    calc ENNReal.ofReal r = ENNReal.ofReal ((y : ℝ) - (x : ℝ)) := by simp [y]
      _ = volume (Icc x y) := (unitInterval.volume_Icc x y).symm
      _ ≤ volume (Metric.closedBall x r) := measure_mono hsub
  · push Not at hhi
    by_cases hlo : 0 ≤ (x : ℝ) - r
    · let y : unitInterval := ⟨(x : ℝ) - r, ⟨hlo, by linarith [x.property.2]⟩⟩
      have hsub : Icc y x ⊆ Metric.closedBall x r := fun z hz ↦ by
        rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
        have hz1 : (x : ℝ) - r ≤ (z : ℝ) := hz.1
        have hz2 : (z : ℝ) ≤ (x : ℝ) := hz.2
        exact ⟨by linarith, by linarith⟩
      calc ENNReal.ofReal r = ENNReal.ofReal ((x : ℝ) - (y : ℝ)) := by simp [y]
        _ = volume (Icc y x) := (unitInterval.volume_Icc y x).symm
        _ ≤ volume (Metric.closedBall x r) := measure_mono hsub
    · push Not at hlo
      have huniv : (univ : Set unitInterval) ⊆ Metric.closedBall x r := fun z _ ↦ by
        rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [z.property.1], by linarith [z.property.2]⟩
      calc ENNReal.ofReal r ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hr1
        _ = volume (univ : Set unitInterval) := by simp
        _ ≤ volume (Metric.closedBall x r) := measure_mono huniv

end Metric

namespace ProbabilityTheory

/-- `[Nontrivial]` active 3D unit-cube witness: on `Y = Fin 3 → [0, 1]`,
`Metric.lipschitzBoundedBySet Y 1 1` is pointwise separable, has strictly positive 1-sample
absolute Rademacher complexity, and satisfies the closed-form $d = 3$ Dudley upper bound. -/
theorem exists_nontrivial_unitCube3_lipschitzCovering_dudley_witness :
    Nontrivial (Fin 3 → Set.Icc (0 : ℝ) 1) ∧
      HasCountablePointwiseDense (Metric.lipschitzBoundedBySet (Fin 3 → Set.Icc (0 : ℝ) 1) 1 1) ∧
      let Y := Fin 3 → Set.Icc (0 : ℝ) 1
      let x : Fin 1 → Y := fun _ _ ↦ ⟨1, zero_le_one, le_rfl⟩
      0 < absEmpiricalRademacherComplexity (Metric.lipschitzBoundedBySet Y 1 1) x ∧
        absEmpiricalRademacherComplexity (Metric.lipschitzBoundedBySet Y 1 1) x ≤
          4 * (1 / 4 : ℝ) +
            (24 / √(1 : ℝ)) * (√(1 * (2 * 2 : ℝ) ^ 3 * Real.log (4 * 1 / (1 / 4))) *
              (2 / ((3 : ℝ) - 2)) * (1 / 4 : ℝ) ^ (1 - (3 : ℝ) / 2)) := by
  let Y := Fin 3 → unitInterval
  let μ : Measure Y := Measure.pi fun _ : Fin 3 ↦ (volume : Measure unitInterval)
  let ℱ : Set (Y → ℝ) := Metric.lipschitzBoundedBySet Y 1 1
  let x : Fin 1 → Y := fun _ _ ↦ ⟨1, zero_le_one, le_rfl⟩
  have hsep : HasCountablePointwiseDense ℱ :=
    hasCountablePointwiseDense_lipschitzBoundedBySet_of_separableSpace 1 1
  have h0 : (0 : Y → ℝ) ∈ ℱ := Metric.zero_mem_lipschitzBoundedBySet zero_le_one zero_le_one
  have h1 : (fun _ : Y ↦ (1 : ℝ)) ∈ ℱ :=
    Metric.const_mem_lipschitzBoundedBySet zero_le_one (by norm_num)
  have hpos : 0 < absEmpiricalRademacherComplexity ℱ x := by
    have hmono := absEmpiricalRademacherComplexity_mono
      (singleton_subset_iff.mpr h1) (x := x) ⟨1, fun f hf i ↦ hf.1 (x i)⟩
    have hval : absEmpiricalRademacherComplexity {(fun _ : Y ↦ (1 : ℝ))} x = 1 := by
      have heq := absEmpiricalRademacherComplexity_singleton_one_counterexample
        (Ω := (univ : Set Y)) x
      exact heq.2.2
    linarith
  let N : ℝ → ℝ := fun ε ↦ Real.exp ((4 / ε) ^ 3 * Real.log (4 / ε))
  have hN_anti : ∀ ⦃a b : ℝ⦄, (1 / 4 : ℝ) ≤ a → a ≤ b → b < 1 → N b ≤ N a := fun a b ha hab hb ↦ by
    have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    have h4a : 1 ≤ 4 / a := (one_le_div ha_pos).mpr (by linarith)
    have h4b : 1 ≤ 4 / b := (one_le_div hb_pos).mpr (by linarith)
    have hdiv : 4 / b ≤ 4 / a := div_le_div_of_nonneg_left (by norm_num) ha_pos hab
    refine Real.exp_le_exp.mpr (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv 3)
      (Real.log_le_log (by positivity) hdiv) (Real.log_nonneg h4b) (by positivity))
  have hN_ge : ∀ ε ∈ Ico (1 / 4 : ℝ) 1, 1 ≤ N ε := fun ε hε ↦ by
    have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε.1
    have h4ε : 1 ≤ 4 / ε := (one_le_div hε_pos).mpr (by linarith [hε.2])
    exact Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg h4ε))
  have hN_cov : ∀ ε ∈ Ico (1 / 4 : ℝ) 1, supCoveringNumber univ ε ℱ ≤ ENNReal.ofReal (N ε) := by
    intro ε hε
    have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε.1
    have hε2_pos : 0 < ε / (2 * 1) := by positivity
    have hm_pos : 0 < (ε / 4) ^ 3 := by positivity
    have hball : ∀ y : Y,
        ENNReal.ofReal ((ε / 4) ^ 3) ≤ μ (Metric.closedBall y ((ε / (2 * 1)) / 2)) := fun y ↦ by
      have hr_eq : (ε / (2 * 1)) / 2 = ε / 4 := by ring
      rw [hr_eq, closedBall_pi y (by positivity)]
      dsimp [μ]
      rw [Measure.pi_pi]
      calc ENNReal.ofReal ((ε / 4) ^ 3)
          = (ENNReal.ofReal (ε / 4)) ^ 3 := by rw [ENNReal.ofReal_pow (by positivity)]
        _ = ∏ _i : Fin 3, ENNReal.ofReal (ε / 4) := by simp
        _ ≤ ∏ i : Fin 3, volume (Metric.closedBall (y i) (ε / 4)) := by
            refine Finset.prod_le_prod fun i _ ↦ ?_
            exact Metric.unitInterval_volume_closedBall_ge (y i) (by positivity)
              (by linarith [hε.2])
    obtain ⟨C, hCcov, hCcard⟩ := Metric.exists_finset_isCover_card_le_of_le_measure_closedBall
      (μ := μ) hε2_pos hm_pos hball
    have hCcard' : (C.card : ℝ) ≤ (4 / ε) ^ 3 := by
      have hμ_univ : μ.real univ = 1 := by simp [Measure.real, measure_univ]
      rw [hμ_univ] at hCcard
      refine hCcard.trans_eq ?_
      rw [one_div, ← inv_pow, inv_div]
    have hsup := supCoveringNumber_lipschitzBoundedBySet_le (X := Y) (L := 1) (B := 1) (ε := ε)
      zero_lt_one zero_lt_one hε_pos (by linarith [hε.2]) hCcov
    have h4ε : 1 ≤ 4 / ε := (one_le_div hε_pos).mpr (by linarith [hε.2])
    have hpow : (4 * 1 / ε) ^ C.card ≤ N ε := by
      have h1 : (4 * 1 / ε) ^ C.card = Real.exp ((C.card : ℝ) * Real.log (4 / ε)) := by
        rw [mul_one, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
      rw [h1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCcard' (Real.log_nonneg h4ε))
    exact hsup.trans (ENNReal.ofReal_le_ofReal hpow)
  have hint_eq : (fun ε ↦ √(Real.log (N ε))) =
      fun ε ↦ √(1 * (2 * 2 / ε) ^ 3 * Real.log (4 * 1 / ε)) := by
    ext ε; dsimp [N]; rw [Real.log_exp]; congr 1; simp only [mul_one, one_mul]; ring
  have hint : IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume (1 / 4) 1 := by
    rw [hint_eq]
    exact intervalIntegrable_sqrt_mul_inv_pow_mul_log (d := 3) (C₀ := 1) (L := 2)
      (by norm_num) (by norm_num)
  have hdud := absEmpiricalRademacherComplexity_le_dudley_truncated_of_pos_of_zero_mem
    (x := x) (by decide : 0 < 1) (fun _ ↦ mem_univ _) h0 hsep (M := 1)
    (fun f hf y _ ↦ hf.1 y) (δ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    hN_anti hN_ge hN_cov hint
  have hint_le := integral_sqrt_mul_inv_pow_mul_log_le (d := 3) (by decide)
    (α := (1 / 4 : ℝ)) (B := 1) (C₀ := 1) (L := 2) (by norm_num) (by norm_num) zero_lt_one
    (by norm_num)
  rw [hint_eq] at hdud
  simp only [Nat.cast_one, Nat.cast_ofNat] at hdud hint_le
  have h24 : (0 : ℝ) ≤ 24 / √(1 : ℝ) := by positivity
  have hdud' : absEmpiricalRademacherComplexity ℱ x ≤
      4 * (1 / 4 : ℝ) +
        (24 / √(1 : ℝ)) * (√(1 * (2 * 2 : ℝ) ^ 3 * Real.log (4 * 1 / (1 / 4))) *
          (2 / ((3 : ℝ) - 2)) * (1 / 4 : ℝ) ^ (1 - (3 : ℝ) / 2)) :=
    hdud.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le h24))
  exact ⟨inferInstance, hsep, hpos, hdud'⟩

/-- Sharpness witness for the range constraint `ε ≤ 4 * B` in
`supCoveringNumber_lipschitzBoundedBySet_le`: when `4 * B < ε`, the bound `(4 * B / ε) ^ C.card`
can be strictly smaller than `1 = supCoveringNumber univ ε (lipschitzBoundedBySet X L B)`. -/
theorem exists_supCoveringNumber_lipschitzBoundedBySet_sharpness_witness :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
      ∃ (C : Finset (Set.Icc (0 : ℝ) 1)),
        Metric.IsCover (Real.toNNReal (5 / (2 * 1))) univ (C : Set (Set.Icc (0 : ℝ) 1)) ∧
        (supCoveringNumber univ 5 (Metric.lipschitzBoundedBySet (Set.Icc (0 : ℝ) 1) 1 1) : ℝ≥0∞) =
          1 ∧
        ENNReal.ofReal ((4 * 1 / 5 : ℝ) ^ C.card) <
          (supCoveringNumber univ 5
            (Metric.lipschitzBoundedBySet (Set.Icc (0 : ℝ) 1) 1 1) : ℝ≥0∞) := by
  let X := Set.Icc (0 : ℝ) 1
  let c₀ : X := ⟨0, le_rfl, zero_le_one⟩
  let C : Finset X := {c₀}
  have hC : Metric.IsCover (Real.toNNReal (5 / (2 * 1))) univ (C : Set X) := fun x _ ↦ by
    refine ⟨c₀, Finset.mem_coe.mpr (Finset.mem_singleton_self _), ?_⟩
    change edist x c₀ ≤ (Real.toNNReal (5 / (2 * 1)) : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), Real.coe_toNNReal _ (by norm_num),
      Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  have heq : (supCoveringNumber univ 5 (Metric.lipschitzBoundedBySet X 1 1) : ℝ≥0∞) = 1 := by
    rw [supCoveringNumber_lipschitzBoundedBySet_eq_one_of_le (X := X) zero_le_one zero_le_one
      (by norm_num)]
    simp
  have hlt : ENNReal.ofReal ((4 * 1 / 5 : ℝ) ^ C.card) < 1 := by
    simpa [C, Finset.card_singleton] using ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact ⟨inferInstance, C, hC, heq, heq ▸ hlt⟩

end ProbabilityTheory
