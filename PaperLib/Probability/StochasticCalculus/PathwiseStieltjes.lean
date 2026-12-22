module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.StochasticCalculus.ItoFormula.PartitionSums
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Measure.Stieltjes

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise Left-Endpoint Stieltjes Integration and Running-Maximum Inequalities

Deterministic and stochastic pathwise Riemann–Stieltjes integration for càdlàg processes and
monotone right-continuous integrators on `ℝ≥0`, together with the Tonelli–Fubini continuous-time
`(Path-L^p)` and `(Path-L^1)` maximal inequalities and Karandikar–Föllmer pathwise coincidence:

1. **Finite grid partitions and mesh-zero limit uniqueness**: `IsGridPartition`, `partitionMesh`,
   `uniformNNRealGrid`, `interleaveGrid`, `eq_of_forall_mesh_tendsto_zero`.
2. **Càdlàg running maxima, Stieltjes constructors, and Stieltjes integration by parts**: compact
   boundedness, raw-filtration adaptedness `StronglyAdapted.processRunningMax_of_isRightContinuous`,
   `isCadlag_processRunningMax`, `runningMaxStieltjes`, `compStieltjes`, `rpowStieltjes`,
   `logStieltjes`, convergence of non-predictable and predictable left-limit sums to
   `pathwiseLeftStieltjesIntegral`, and covariation convergence.
3. **Tonelli–Fubini continuous-time `(Path-L^p)` and `(Path-L^1)`**:
   `stieltjes_rpow_integral_ge_sub_rpow`, `stieltjes_log_integral_ge_sub`,
   `ae_eq_processRunningMax_of_isCadlag`, and continuous-time `(Path-L^p)`/`(Path-L^1)` maximal
   inequalities with exact continuity characterization on `[0, T]`.
4. **Karandikar–Föllmer coincidence and `[Nontrivial]` separation witnesses**:
   `ae_eq_of_tendstoInMeasure_of_ae_tendsto`,
   `ae_eq_pathwiseLeftStieltjesIntegral_of_tendstoInMeasure`,
   `ae_eq_pathwiseLeftStieltjesIntegral_predictable_of_tendstoInMeasure`, and
   `exists_nontrivial_pathwise_stieltjes_doob_witness`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite Grid Partitions on `[0, T]` and Universal Mesh-0 Limit Uniqueness -/

section GridPartitions

/-- Predicate asserting that `τ : Fin (n + 1) → ℝ≥0` is a monotone grid partition of `[0, T]`
starting at `0` and ending at `T`. -/
def IsGridPartition (T : ℝ≥0) {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) : Prop :=
  Monotone τ ∧ τ 0 = 0 ∧ τ (Fin.last n) = T

@[simp, grind =]
theorem isGridPartition_iff (T : ℝ≥0) {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) :
    IsGridPartition T τ ↔ Monotone τ ∧ τ 0 = 0 ∧ τ (Fin.last n) = T := Iff.rfl

theorem IsGridPartition.monotone {T : ℝ≥0} {n : ℕ} {τ : Fin (n + 1) → ℝ≥0}
    (h : IsGridPartition T τ) : Monotone τ := h.1

theorem IsGridPartition.zero_eq {T : ℝ≥0} {n : ℕ} {τ : Fin (n + 1) → ℝ≥0}
    (h : IsGridPartition T τ) : τ 0 = 0 := h.2.1

theorem IsGridPartition.last_eq {T : ℝ≥0} {n : ℕ} {τ : Fin (n + 1) → ℝ≥0}
    (h : IsGridPartition T τ) : τ (Fin.last n) = T := h.2.2

theorem IsGridPartition.mem_Icc {T : ℝ≥0} {n : ℕ} {τ : Fin (n + 1) → ℝ≥0}
    (h : IsGridPartition T τ) (j : Fin (n + 1)) : τ j ∈ Icc 0 T :=
  ⟨bot_le, h.last_eq ▸ h.monotone (Fin.le_last j)⟩

/-- Mesh size `max_i (τ (i + 1) - τ i)` of a finite grid `τ : Fin (n + 1) → ℝ≥0` (returning `0`
on the degenerate single-point grid `n = 0`). -/
def partitionMesh {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n ↦ τ i.succ - τ i.castSucc

theorem partitionMesh_def {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) :
    partitionMesh τ = Finset.univ.sup fun i : Fin n ↦ τ i.succ - τ i.castSucc := rfl

@[simp, grind =]
theorem partitionMesh_zero (τ : Fin 1 → ℝ≥0) : partitionMesh τ = 0 := by simp [partitionMesh_def]

theorem sub_le_partitionMesh {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) (i : Fin n) :
    τ i.succ - τ i.castSucc ≤ partitionMesh τ :=
  Finset.le_sup (f := fun j : Fin n ↦ τ j.succ - τ j.castSucc) (Finset.mem_univ i)

theorem coe_sub_coe_le_partitionMesh {n : ℕ} {τ : Fin (n + 1) → ℝ≥0} (hτ : Monotone τ)
    (i : Fin n) : (τ i.succ : ℝ) - τ i.castSucc ≤ partitionMesh τ := by
  have h := NNReal.coe_le_coe.mpr (sub_le_partitionMesh τ i)
  rwa [NNReal.coe_sub (hτ (Fin.castSucc_le_succ i))] at h

theorem partitionMesh_le_iff {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) {δ : ℝ≥0} :
    partitionMesh τ ≤ δ ↔ ∀ i : Fin n, τ i.succ - τ i.castSucc ≤ δ := by simp [partitionMesh_def]

/-- Uniform dyadic `(2 ^ n + 1)`-point grid `i * T / 2 ^ n` on `[0, T]` in `ℝ≥0`. -/
def uniformNNRealGrid (T : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n + 1)) : ℝ≥0 :=
  (i : ℝ≥0) * T / (2 : ℝ≥0) ^ n

theorem uniformNNRealGrid_def (T : ℝ≥0) (n : ℕ) :
    uniformNNRealGrid T n = fun i : Fin (2 ^ n + 1) ↦ (i : ℝ≥0) * T / (2 : ℝ≥0) ^ n := rfl

@[simp, grind =]
theorem uniformNNRealGrid_apply (T : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n + 1)) :
    uniformNNRealGrid T n i = (i : ℝ≥0) * T / (2 : ℝ≥0) ^ n := rfl

theorem isGridPartition_uniformNNRealGrid (T : ℝ≥0) (n : ℕ) :
    IsGridPartition T (uniformNNRealGrid T n) :=
  ⟨fun _ _ hij ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le,
    by simp, by simp [uniformNNRealGrid]⟩

theorem partitionMesh_uniformNNRealGrid_le (T : ℝ≥0) (n : ℕ) :
    partitionMesh (uniformNNRealGrid T n) ≤ T / (2 : ℝ≥0) ^ n := by
  refine (partitionMesh_le_iff _).mpr fun i ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sub ((isGridPartition_uniformNNRealGrid T n).monotone
    (Fin.castSucc_le_succ i))]
  simp only [uniformNNRealGrid_apply, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, Fin.val_succ, Fin.val_castSucc]
  push_cast; exact le_of_eq (by ring)

theorem tendsto_partitionMesh_uniformNNRealGrid (T : ℝ≥0) :
    Tendsto (fun n ↦ partitionMesh (uniformNNRealGrid T n)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe, NNReal.coe_zero]
  refine squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
    (fun n ↦ NNReal.coe_le_coe.mpr (partitionMesh_uniformNNRealGrid_le T n)) ?_
  simpa [one_div, div_eq_mul_inv] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (T : ℝ))

/-- Even–odd interleaving of two partition sequences as a sequence of sigma-bundled finite grids. -/
def interleaveGrid {N₁ N₂ : ℕ → ℕ} (τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0)
    (τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0) (k : ℕ) : Σ n : ℕ, Fin (n + 1) → ℝ≥0 :=
  if k % 2 = 0 then ⟨N₁ (k / 2), τ₁ (k / 2)⟩ else ⟨N₂ (k / 2), τ₂ (k / 2)⟩

theorem interleaveGrid_def {N₁ N₂ : ℕ → ℕ} (τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0)
    (τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0) (k : ℕ) :
    interleaveGrid τ₁ τ₂ k =
      if k % 2 = 0 then ⟨N₁ (k / 2), τ₁ (k / 2)⟩ else ⟨N₂ (k / 2), τ₂ (k / 2)⟩ := rfl

@[simp, grind =]
theorem interleaveGrid_two_mul {N₁ N₂ : ℕ → ℕ} (τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0)
    (τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0) (m : ℕ) :
    interleaveGrid τ₁ τ₂ (2 * m) = ⟨N₁ m, τ₁ m⟩ := by
  rw [interleaveGrid_def, ite_eq_left (by omega : (2 * m) % 2 = 0), show 2 * m / 2 = m by omega]

@[simp, grind =]
theorem interleaveGrid_two_mul_add_one {N₁ N₂ : ℕ → ℕ} (τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0)
    (τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0) (m : ℕ) :
    interleaveGrid τ₁ τ₂ (2 * m + 1) = ⟨N₂ m, τ₂ m⟩ := by
  rw [interleaveGrid_def, ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0),
    show (2 * m + 1) / 2 = m by omega]

theorem isGridPartition_interleaveGrid {T : ℝ≥0} {N₁ N₂ : ℕ → ℕ}
    {τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0} {τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0}
    (h₁ : ∀ k, IsGridPartition T (τ₁ k)) (h₂ : ∀ k, IsGridPartition T (τ₂ k)) (k : ℕ) :
    IsGridPartition T (interleaveGrid τ₁ τ₂ k).2 := by
  change (fun p : Σ n, Fin (n + 1) → ℝ≥0 ↦ IsGridPartition T p.2) (interleaveGrid τ₁ τ₂ k)
  rw [interleaveGrid_def]; split_ifs <;> [exact h₁ _; exact h₂ _]

theorem tendsto_partitionMesh_interleaveGrid {N₁ N₂ : ℕ → ℕ}
    {τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0} {τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0}
    (hm₁ : Tendsto (fun k ↦ partitionMesh (τ₁ k)) atTop (𝓝 0))
    (hm₂ : Tendsto (fun k ↦ partitionMesh (τ₂ k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ partitionMesh (interleaveGrid τ₁ τ₂ k).2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hm₁ hm₂ ⊢; intro ε hε
  obtain ⟨K₁, hK₁⟩ := hm₁ ε hε; obtain ⟨K₂, hK₂⟩ := hm₂ ε hε
  refine ⟨2 * max K₁ K₂ + 2, fun k hk ↦ ?_⟩
  have hdiv : max K₁ K₂ ≤ k / 2 := by omega
  change dist ((fun p : Σ n, Fin (n + 1) → ℝ≥0 ↦ partitionMesh p.2) (interleaveGrid τ₁ τ₂ k)) 0 < ε
  rw [interleaveGrid_def]; split_ifs
  · exact hK₁ (k / 2) ((le_max_left K₁ K₂).trans hdiv)
  · exact hK₂ (k / 2) ((le_max_right K₁ K₂).trans hdiv)

/-- **Universal mesh-0 limit uniqueness via interleaving**: if a grid functional `F` converges
along every sequence of `IsGridPartition T` partitions whose mesh tends to `0`, then any two
vanishing-mesh sequences yielding limits `L₁` and `L₂` must satisfy `L₁ = L₂`. -/
theorem eq_of_forall_mesh_tendsto_zero {E : Type*} [TopologicalSpace E] [T2Space E]
    {T : ℝ≥0} {F : ∀ {n : ℕ}, (Fin (n + 1) → ℝ≥0) → E}
    (hconv : ∀ (N : ℕ → ℕ) (τ : ∀ k, Fin (N k + 1) → ℝ≥0), (∀ k, IsGridPartition T (τ k)) →
      Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0) →
      ∃ L, Tendsto (fun k ↦ F (τ k)) atTop (𝓝 L))
    {N₁ N₂ : ℕ → ℕ} {τ₁ : ∀ k, Fin (N₁ k + 1) → ℝ≥0} {τ₂ : ∀ k, Fin (N₂ k + 1) → ℝ≥0}
    (hτ₁ : ∀ k, IsGridPartition T (τ₁ k)) (hm₁ : Tendsto (fun k ↦ partitionMesh (τ₁ k)) atTop (𝓝 0))
    (hτ₂ : ∀ k, IsGridPartition T (τ₂ k)) (hm₂ : Tendsto (fun k ↦ partitionMesh (τ₂ k)) atTop (𝓝 0))
    {L₁ L₂ : E} (hL₁ : Tendsto (fun k ↦ F (τ₁ k)) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun k ↦ F (τ₂ k)) atTop (𝓝 L₂)) : L₁ = L₂ := by
  let p := interleaveGrid τ₁ τ₂
  obtain ⟨L, hL⟩ := hconv (fun k ↦ (p k).1) (fun k ↦ (p k).2)
    (isGridPartition_interleaveGrid hτ₁ hτ₂) (tendsto_partitionMesh_interleaveGrid hm₁ hm₂)
  have heven := (hL.comp (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun m hm ↦ by omega⟩ :
    Tendsto (fun m ↦ 2 * m) atTop atTop)).congr fun m ↦ by
      change (fun q : Σ n, Fin (n + 1) → ℝ≥0 ↦ F q.2) (interleaveGrid τ₁ τ₂ (2 * m)) = F (τ₁ m)
      rw [interleaveGrid_two_mul]
  have hodd := (hL.comp (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun m hm ↦ by omega⟩ :
    Tendsto (fun m ↦ 2 * m + 1) atTop atTop)).congr fun m ↦ by
      change (fun q : Σ n, Fin (n + 1) → ℝ≥0 ↦ F q.2) (interleaveGrid τ₁ τ₂ (2 * m + 1)) = F (τ₂ m)
      rw [interleaveGrid_two_mul_add_one]
  exact (tendsto_nhds_unique hL₁ heven).trans (tendsto_nhds_unique hodd hL₂)

end GridPartitions

/-! ### 2. Càdlàg Running Maxima, Stieltjes Constructors, and Stieltjes Integration by Parts -/

section CadlagAndRunningMax

theorem bddAbove_image_Icc_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    BddAbove (f '' Icc 0 T) := (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove

theorem bddBelow_image_Icc_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow (f '' Icc 0 T) := (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddBelow

theorem exists_abs_le_on_Icc_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).subset_closedBall 0
  exact ⟨max C 0, le_max_right C 0, fun t ht ↦
    (by simpa [Real.dist_eq] using hC ⟨t, ht, rfl⟩ : |f t| ≤ C).trans (le_max_left C 0)⟩

theorem measurable_of_isRightContinuous {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) :
    Measurable f := by
  let g (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((Nat.floor ((t : ℝ) * (n + 1)) + 1 : ℕ) : ℝ≥0) / (n + 1)
  refine measurable_of_tendsto_metrizable (f := fun n t ↦ f (g n t)) (fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ f (((k + 1 : ℕ) : ℝ≥0) / (n + 1)))).comp
      (NNReal.continuous_coe.measurable.mul_const ((n : ℝ) + 1)).nat_floor)
    (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have hm (n : ℕ) : (t : ℝ) < (g n t : ℝ) ∧ (g n t : ℝ) ≤ (t : ℝ) + 1 / (n + 1) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    dsimp only [g]; push_cast
    exact ⟨(lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one _), by
      rw [add_div]; exact add_le_add_left ((div_le_iff₀ hn).mpr
        (Nat.floor_le (mul_nonneg t.coe_nonneg hn.le))) _⟩
  refine (hf t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
    .of_forall fun n ↦ NNReal.coe_lt_coe.mp (hm n).1⟩)
  rw [← NNReal.tendsto_coe]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (fun n ↦ (hm n).1.le) (fun n ↦ (hm n).2)

theorem measurable_leftLim_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    Measurable (Function.leftLim f) := by
  let g (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((Nat.ceil ((t : ℝ) * (n + 1)) - 1 : ℕ) : ℝ≥0) / (n + 1)
  refine measurable_of_tendsto_metrizable (f := fun n t ↦ f (g n t)) (fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ f (((k - 1 : ℕ) : ℝ≥0) / (n + 1)))).comp
      (NNReal.continuous_coe.measurable.mul_const ((n : ℝ) + 1)).nat_ceil)
    (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : t = 0
  · subst ht; rw [show Function.leftLim f (0 : ℝ≥0) = f 0 from leftLim_eq_of_isBot isBot_bot]
    exact tendsto_const_nhds.congr fun n ↦ by simp [g]
  · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hce (n : ℕ) : (t : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ (g n t : ℝ) ∧ (g n t : ℝ) < (t : ℝ) := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hc1 : 1 ≤ Nat.ceil ((t : ℝ) * (n + 1)) := Nat.one_le_ceil_iff.mpr (mul_pos ht_pos hn)
      have hh := (Nat.ceil_eq_iff (by omega : Nat.ceil ((t : ℝ) * (n + 1)) ≠ 0)).mp rfl
      dsimp only [g]
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
        le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne', div_lt_iff₀ hn]
      exact ⟨by rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [hh.2], hh.1⟩
    refine (hf.tendsto_nhdsLT_leftLim t).comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
      .of_forall fun n ↦ NNReal.coe_lt_coe.mp (hce n).2⟩)
    rw [← NNReal.tendsto_coe]
    have hsub : Tendsto (fun n : ℕ ↦ (t : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t : ℝ)) := by
      simpa [one_div] using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
      (fun n ↦ (hce n).1) (fun n ↦ (hce n).2.le)

theorem le_processRunningMax_of_mem_Icc_of_isCadlag {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ X t ω)) {t T : ℝ≥0} (ht : t ∈ Icc 0 T) :
    X t ω ≤ processRunningMax X T ω := le_csSup (bddAbove_image_Icc_of_isCadlag hc T) ⟨t, ht, rfl⟩

theorem processRunningMax_le_iff_of_isCadlag {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ X t ω)) (T : ℝ≥0) (a : ℝ) :
    processRunningMax X T ω ≤ a ↔ ∀ t ∈ Icc 0 T, X t ω ≤ a :=
  ⟨fun h t ht ↦ (le_processRunningMax_of_mem_Icc_of_isCadlag hc ht).trans h,
    fun h ↦ csSup_le ((Set.nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)).image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

theorem monotone_processRunningMax_of_isCadlag {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ X t ω)) : Monotone (fun t ↦ processRunningMax X t ω) :=
  fun _ _ hst ↦ csSup_le_csSup (bddAbove_image_Icc_of_isCadlag hc _)
    ((Set.nonempty_Icc.mpr bot_le).image _) (image_mono (Icc_subset_Icc_right hst))

private lemma exists_rat_in_Ioo_of_lt_of_isRightContinuous {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) {u t : ℝ≥0} {y : ℝ} (hut : u < t) (hy : y < f u) :
    ∃ q : {q : ℚ // (0 : ℝ) ≤ q}, (⟨q.val, q.property⟩ : ℝ≥0) < t ∧ y < f ⟨q.val, q.property⟩ := by
  have : (𝓝[>] u).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, hut⟩
  obtain ⟨w, huw, hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hut).mp
    (Filter.inter_mem ((hf u) (Ioi_mem_nhds hy)) (Ioo_mem_nhdsGT hut))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr huw)
  have hmem : (⟨q, u.coe_nonneg.trans hq1.le⟩ : ℝ≥0) ∈ Ioo u w :=
    ⟨NNReal.coe_lt_coe.mp hq1, NNReal.coe_lt_coe.mp hq2⟩
  exact ⟨⟨q, u.coe_nonneg.trans hq1.le⟩, (hw hmem).2.2, (hw hmem).1⟩

/-- **Raw-filtration adaptedness of `processRunningMax`** for right-continuous adapted real
processes without right-continuity or completeness assumptions on `ℱ`. -/
theorem _root_.MeasureTheory.StronglyAdapted.processRunningMax_of_isRightContinuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ (processRunningMax X) := by
  intro t
  let idx : Unit ⊕ {q : ℚ // (0 : ℝ) ≤ q} → ℝ≥0
    | Sum.inl () => t
    | Sum.inr q => min t ⟨q.val, q.property⟩
  have hidx_mem (i) : idx i ∈ Icc 0 t := by
    cases i with | inl => exact ⟨bot_le, le_rfl⟩ | inr q => exact ⟨bot_le, min_le_left _ _⟩
  have hmeas_sup : StronglyMeasurable[ℱ t] (fun ω ↦ ⨆ i, X (idx i) ω) := by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.iSup fun i ↦
      ((hX (idx i)).mono (ℱ.mono (hidx_mem i).2)).measurable).stronglyMeasurable
  suffices (fun ω ↦ ⨆ i, X (idx i) ω) = processRunningMax X t from this ▸ hmeas_sup
  ext ω; rw [processRunningMax_def]
  have hsub : range (fun i ↦ X (idx i) ω) ⊆ (fun u ↦ X u ω) '' Icc 0 t :=
    by rintro _ ⟨i, rfl⟩; exact ⟨idx i, hidx_mem i, rfl⟩
  have heq_bdd : BddAbove ((fun u ↦ X u ω) '' Icc 0 t) ↔
      BddAbove (range fun i ↦ X (idx i) ω) :=
    ⟨fun hb ↦ hb.mono hsub, fun ⟨M, hM⟩ ↦ ⟨M, by
      rintro _ ⟨u, hu, rfl⟩; rcases hu.2.eq_or_lt with rfl | hut
      · exact hM ⟨Sum.inl (), rfl⟩
      · by_contra! hlt
        obtain ⟨q, hqt, hfq⟩ := exists_rat_in_Ioo_of_lt_of_isRightContinuous (hc ω) hut hlt
        have h1 : X (idx (Sum.inr q)) ω ≤ M := hM ⟨Sum.inr q, rfl⟩
        rw [show idx (Sum.inr q) = ⟨q.val, q.property⟩ from min_eq_right hqt.le] at h1; linarith⟩⟩
  by_cases hb : BddAbove ((fun u ↦ X u ω) '' Icc 0 t)
  · have hb' : BddAbove (range fun i ↦ X (idx i) ω) := heq_bdd.mp hb
    refine le_antisymm (csSup_le_csSup hb (range_nonempty _) hsub)
      (csSup_le ((Set.nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ t)).image _) ?_)
    rintro _ ⟨u, hu, rfl⟩; rcases hu.2.eq_or_lt with rfl | hut
    · exact le_ciSup hb' (Sum.inl ())
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q, hqt, hfq⟩ := exists_rat_in_Ioo_of_lt_of_isRightContinuous (hc ω) hut
        (sub_lt_self (X u ω) hε)
      have h1 : X (idx (Sum.inr q)) ω ≤ ⨆ i, X (idx i) ω := le_ciSup hb' (Sum.inr q)
      rw [show idx (Sum.inr q) = ⟨q.val, q.property⟩ from min_eq_right hqt.le] at h1; linarith
  · have hb' : ¬ BddAbove (range fun i ↦ X (idx i) ω) := fun h ↦ hb (heq_bdd.mpr h)
    rw [csSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb', Real.sSup_empty]

theorem processRunningMax_eq_max_leftLim {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    processRunningMax (fun u _ ↦ f u) t () =
      max (Function.leftLim (fun u ↦ processRunningMax (fun s _ ↦ f s) u ()) t) (f t) := by
  have hm := monotone_processRunningMax_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
  refine le_antisymm ((processRunningMax_le_iff_of_isCadlag hf t _).mpr fun u hu ↦ ?_)
    (max_le (hm.leftLim_le le_rfl)
      (le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
        ⟨bot_le, le_rfl⟩))
  rcases hu.2.eq_or_lt with rfl | hut
  · exact le_max_right _ _
  · exact ((le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
      ⟨bot_le, le_rfl⟩).trans (hm.le_leftLim hut)).trans (le_max_left _ _)

theorem isRightContinuous_processRunningMax {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsRightContinuous (fun t ↦ processRunningMax (fun u _ ↦ f u) t ()) := by
  have hm := monotone_processRunningMax_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
  intro t; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hgt : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨t + 1, hgt⟩
  obtain ⟨δ, htδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
    ((hf.isRightContinuous t) (Iio_mem_nhds (lt_add_of_pos_right (f t) (half_pos hε))))
  refine ⟨(δ : ℝ) - t, sub_pos.mpr (NNReal.coe_lt_coe.mpr htδ), fun s (hs : t < s) hdist ↦ ?_⟩
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.le))] at hdist
  have hsδ : s < δ := NNReal.coe_lt_coe.mp (by linarith)
  have hms_le : processRunningMax (fun u _ ↦ f u) s () ≤
      processRunningMax (fun u _ ↦ f u) t () + ε / 2 :=
    (processRunningMax_le_iff_of_isCadlag hf s _).mpr fun u hu ↦ by
      rcases le_or_gt u t with hut | htu
      · exact (le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
          ⟨bot_le, hut⟩).trans (le_add_of_nonneg_right (half_pos hε).le)
      · linarith [show f u < f t + ε / 2 from hsub ⟨htu, hu.2.trans_lt hsδ⟩,
          le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
            (t := t) (T := t) ⟨bot_le, le_rfl⟩]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hs.le))]; linarith

theorem isCadlag_processRunningMax {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t ↦ processRunningMax (fun u _ ↦ f u) t ()) :=
  ⟨isRightContinuous_processRunningMax hf,
    fun t ↦ ⟨_, (monotone_processRunningMax_of_isCadlag hf).tendsto_nhdsLT t⟩⟩

theorem continuousAt_processRunningMax_of_continuousAt {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {t : ℝ≥0} (hct : ContinuousAt f t) :
    ContinuousAt (fun u ↦ processRunningMax (fun s _ ↦ f s) u ()) t := by
  have hm := monotone_processRunningMax_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
  rw [hm.continuousAt_iff_leftLim_eq_rightLim,
    hm.continuousWithinAt_Ioi_iff_rightLim_eq.mp (isRightContinuous_processRunningMax hf t)]
  rcases eq_or_neBot (𝓝[<] t) with hbot | _
  · exact leftLim_eq_of_eq_bot _ hbot
  · have hft_le : f t ≤ Function.leftLim (fun u ↦ processRunningMax (fun s _ ↦ f s) u ()) t :=
      le_of_tendsto_of_tendsto' (hct.tendsto.mono_left nhdsWithin_le_nhds) (hm.tendsto_leftLim t)
        fun u ↦ le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
          ⟨bot_le, le_rfl⟩
    exact ((processRunningMax_eq_max_leftLim hf t).trans (max_eq_left hft_le)).symm

/-- A monotone right-continuous function on `ℝ≥0` is continuous on `[0, T]` iff its strict left
limit equals its value at every `t ∈ (0, T]`. -/
theorem continuousOn_Icc_iff_forall_leftLim_eq {m : ℝ≥0 → ℝ} (hm : Monotone m)
    (hrc : IsRightContinuous m) (T : ℝ≥0) :
    ContinuousOn m (Icc 0 T) ↔ ∀ t ∈ Ioc 0 T, Function.leftLim m t = m t := by
  refine ⟨fun hcont t ht ↦ ?_, fun hll t ht ↦ ?_⟩
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
    have hnhds : 𝓝[Ioo 0 t] t = 𝓝[<] t := by
      rw [← Iio_inter_Ioi]; exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds ht.1))
    exact leftLim_eq_of_tendsto (((hcont t ⟨ht.1.le, ht.2⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).mono_left (le_of_eq hnhds.symm))
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact (continuousWithinAt_Ioi_iff_Ici.mp (hrc 0)).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · exact (continuousWithinAt_Iio_iff_Iic.mp
          (hm.continuousWithinAt_Iio_iff_leftLim_eq.mpr (hll t ⟨ht0, le_rfl⟩))).mono
          Icc_subset_Iic_self
      · refine (hm.continuousAt_iff_leftLim_eq_rightLim.mpr ?_).continuousWithinAt
        rw [hll t ⟨ht0, htT.le⟩, hm.continuousWithinAt_Ioi_iff_rightLim_eq.mp (hrc t)]

/-- Bundled `StieltjesFunction ℝ≥0` of the running maximum of a càdlàg real path `f : ℝ≥0 → ℝ`. -/
def runningMaxStieltjes {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : StieltjesFunction ℝ≥0 where
  toFun t := processRunningMax (fun u _ ↦ f u) t ()
  mono' := monotone_processRunningMax_of_isCadlag hf
  right_continuous' t :=
    continuousWithinAt_Ioi_iff_Ici.mp (isRightContinuous_processRunningMax hf t)

theorem runningMaxStieltjes_def {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    (runningMaxStieltjes hf : ℝ≥0 → ℝ) = fun t ↦ processRunningMax (fun u _ ↦ f u) t () := rfl

@[simp, grind =]
theorem runningMaxStieltjes_apply {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    runningMaxStieltjes hf t = processRunningMax (fun u _ ↦ f u) t () := rfl

/-- Bundled `StieltjesFunction ℝ≥0` of a monotone continuous composition `t ↦ φ (m t)`. -/
def compStieltjes (m : StieltjesFunction ℝ≥0) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici (m 0))) (hcont : ContinuousOn φ (Ici (m 0))) :
    StieltjesFunction ℝ≥0 where
  toFun t := φ (m t)
  mono' _ _ hst := hmono (m.mono bot_le) (m.mono bot_le) (m.mono hst)
  right_continuous' t :=
    (hcont (m t) (m.mono bot_le)).comp (m.right_continuous t) (fun _ _ ↦ m.mono bot_le)

theorem compStieltjes_def (m : StieltjesFunction ℝ≥0) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici (m 0))) (hcont : ContinuousOn φ (Ici (m 0))) :
    (compStieltjes m hmono hcont : ℝ≥0 → ℝ) = fun t ↦ φ (m t) := rfl

@[simp, grind =]
theorem compStieltjes_apply (m : StieltjesFunction ℝ≥0) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici (m 0))) (hcont : ContinuousOn φ (Ici (m 0))) (t : ℝ≥0) :
    compStieltjes m hmono hcont t = φ (m t) := rfl

/-- Bundled `StieltjesFunction ℝ≥0` for `t ↦ (m t) ^ q` (`0 ≤ m 0`, `0 ≤ q`). -/
def rpowStieltjes (m : StieltjesFunction ℝ≥0) (hm0 : 0 ≤ m 0) {q : ℝ} (hq : 0 ≤ q) :
    StieltjesFunction ℝ≥0 :=
  compStieltjes m (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (hm0.trans hx) hxy hq)
    (Real.continuous_rpow_const hq).continuousOn

theorem rpowStieltjes_def (m : StieltjesFunction ℝ≥0) (hm0 : 0 ≤ m 0) {q : ℝ} (hq : 0 ≤ q) :
    (rpowStieltjes m hm0 hq : ℝ≥0 → ℝ) = fun t ↦ (m t) ^ q := rfl

@[simp, grind =]
theorem rpowStieltjes_apply (m : StieltjesFunction ℝ≥0) (hm0 : 0 ≤ m 0) {q : ℝ} (hq : 0 ≤ q)
    (t : ℝ≥0) : rpowStieltjes m hm0 hq t = (m t) ^ q := rfl

/-- Bundled `StieltjesFunction ℝ≥0` for `t ↦ Real.log (m t)` (`0 < m 0`). -/
def logStieltjes (m : StieltjesFunction ℝ≥0) (hm0 : 0 < m 0) : StieltjesFunction ℝ≥0 :=
  compStieltjes m (fun _ hx _ _ hxy ↦ Real.log_le_log (hm0.trans_le hx) hxy)
    (fun _ hx ↦ (Real.continuousAt_log (hm0.trans_le hx).ne').continuousWithinAt)

theorem logStieltjes_def (m : StieltjesFunction ℝ≥0) (hm0 : 0 < m 0) :
    (logStieltjes m hm0 : ℝ≥0 → ℝ) = fun t ↦ Real.log (m t) := rfl

@[simp, grind =]
theorem logStieltjes_apply (m : StieltjesFunction ℝ≥0) (hm0 : 0 < m 0) (t : ℝ≥0) :
    logStieltjes m hm0 t = Real.log (m t) := rfl

end CadlagAndRunningMax

section StieltjesIBP

private lemma isFiniteMeasure_restrict_Ioc (g : StieltjesFunction ℝ≥0) (T : ℝ≥0) :
    IsFiniteMeasure (g.measure.restrict (Ioc 0 T)) :=
  ⟨by rw [Measure.restrict_apply_univ, g.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma exists_unique_Ioc_mem_of_isGridPartition {T : ℝ≥0} {n : ℕ}
    {τ : Fin (n + 1) → ℝ≥0} (hτ : IsGridPartition T τ) {t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
    ∃! i : Fin n, t ∈ Ioc (τ i.castSucc) (τ i.succ) := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j < n + 1, t ≤ τ ⟨j, hj⟩ := ⟨n, Nat.lt_succ_self n, hτ.last_eq ▸ ht.2⟩
  let j₀ : ℕ := Nat.find hex; have hj₀ := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra! h0
    exact (hτ.zero_eq ▸ (by convert hj₀.2 using 2; ext; exact (Nat.le_zero.mp h0).symm : t ≤ τ 0))
      |>.not_gt ht.1
  let i₀ : Fin n := ⟨j₀ - 1, by have := hj₀.1; omega⟩
  have hlt : τ i₀.castSucc < t := by
    by_contra! hle
    exact Nat.find_min hex (by omega : j₀ - 1 < j₀) ⟨by have := hj₀.1; omega, hle⟩
  have hle : t ≤ τ i₀.succ := by convert hj₀.2 using 2; ext; exact Nat.sub_add_cancel hj₀_pos
  refine ⟨i₀, ⟨hlt, hle⟩, fun i hi ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
  · exact (hi.2.trans (hτ.monotone (Fin.succ_le_castSucc_iff.mpr h1))).not_gt hlt
  · exact (hle.trans (hτ.monotone (Fin.succ_le_castSucc_iff.mpr h2))).not_gt hi.1

private lemma stieltjes_sum_eq_integral_step {T : ℝ≥0} {n : ℕ} {τ : Fin (n + 1) → ℝ≥0}
    (hτ : IsGridPartition T τ) (g : StieltjesFunction ℝ≥0) (w : Fin n → ℝ) :
    ∑ i : Fin n, w i * (g (τ i.succ) - g (τ i.castSucc)) =
      ∫ t in Ioc 0 T, (∑ i : Fin n, (Ioc (τ i.castSucc) (τ i.succ)).indicator
        (fun _ ↦ w i) t) ∂g.measure := by
  have := isFiniteMeasure_restrict_Ioc g T
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.indicator (integrable_const _) measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : Ioc (τ i.castSucc) (τ i.succ) ⊆ Ioc 0 T :=
    fun _ ht ↦ ⟨bot_le.trans_lt ht.1, ht.2.trans (hτ.last_eq ▸ hτ.monotone (Fin.le_last _))⟩
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, mul_comm, Measure.real, g.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (g.mono (hτ.monotone (Fin.castSucc_le_succ i))))]

private lemma exists_abs_le_both_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 T, |f t| ≤ M) ∧
      (∀ t ∈ Ioc 0 T, |Function.leftLim f t| ≤ M) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_on_Icc_of_isCadlag hf T
  refine ⟨M, hM0, hM, fun t ht ↦ ?_⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
  refine le_of_tendsto (hf.tendsto_nhdsLT_leftLim t).abs ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with s hs0 hst
  exact hM s ⟨hs0.le, hst.le.trans ht.2⟩

theorem integrableOn_of_isCadlag (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (T : ℝ≥0) : IntegrableOn f (Ioc 0 T) g.measure := by
  have := isFiniteMeasure_restrict_Ioc g T
  obtain ⟨M, _, hM⟩ := exists_abs_le_on_Icc_of_isCadlag hf T
  exact (integrable_const M).mono'
    (measurable_of_isRightContinuous hf.isRightContinuous).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hM t ⟨ht.1.le, ht.2⟩)

theorem integrableOn_leftLim_of_isCadlag (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ}
    (hf : IsCadlag f) (T : ℝ≥0) : IntegrableOn (Function.leftLim f) (Ioc 0 T) g.measure := by
  have := isFiniteMeasure_restrict_Ioc g T
  obtain ⟨M, _, _, hM⟩ := exists_abs_le_both_of_isCadlag hf T
  exact (integrable_const M).mono' (measurable_leftLim_of_isCadlag hf).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM t ht)

private lemma exists_mesh_lt_of_forall_seq {T : ℝ≥0}
    {F : ∀ {n : ℕ}, (Fin (n + 1) → ℝ≥0) → ℝ} {L : ℝ}
    (hseq : ∀ (N : ℕ → ℕ) (τ : ∀ k, Fin (N k + 1) → ℝ≥0), (∀ k, IsGridPartition T (τ k)) →
      Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0) → Tendsto (fun k ↦ F (τ k)) atTop (𝓝 L))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hτ : ∀ k, IsGridPartition T (τ k)) (hm : Tendsto (fun k ↦ partitionMesh (τ k)) l (𝓝 0)) :
    Tendsto (fun k ↦ F (τ k)) l (𝓝 L) := by
  have heps : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ {n : ℕ} (σ : Fin (n + 1) → ℝ≥0), IsGridPartition T σ → partitionMesh σ < δ →
        |F σ - L| < ε := fun ε hε ↦ by
    by_contra! hbad
    have hex (k : ℕ) : ∃ p : Σ n : ℕ, Fin (n + 1) → ℝ≥0,
        IsGridPartition T p.2 ∧ partitionMesh p.2 < ((k + 1 : ℕ) : ℝ≥0)⁻¹ ∧ ε ≤ |F p.2 - L| := by
      simpa only [Sigma.exists] using hbad ((k + 1 : ℕ) : ℝ≥0)⁻¹ (by positivity)
    choose p hp_part hp_mesh hp_err using hex
    have hm0 : Tendsto (fun k ↦ partitionMesh (p k).2) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe, NNReal.coe_zero]
      exact squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
        (fun k ↦ NNReal.coe_le_coe.mpr (hp_mesh k).le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (hseq (fun k ↦ (p k).1) (fun k ↦ (p k).2) hp_part hm0) ε hε
    exact (hp_err K).not_gt (by simpa [Real.dist_eq] using hK K le_rfl)
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨δ, hδ, hstep⟩ := heps ε hε
  filter_upwards [hm.eventually (Iio_mem_nhds hδ)] with k hk
  simpa [Real.dist_eq] using hstep (τ k) (hτ k) hk

private lemma cell_endpoints_tendsto_of_mesh_tendsto_zero {T : ℝ≥0} {N : ℕ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ≥0} (hτ : ∀ k, IsGridPartition T (τ k))
    (hm : Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0)) {t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
    let pick : ∀ k, Fin (N k) := fun k ↦ (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose
    Tendsto (fun k ↦ τ k (pick k).castSucc) atTop (𝓝[<] t) ∧
      Tendsto (fun k ↦ τ k (pick k).succ) atTop (𝓝[≥] t) := by
  classical
  let pick (k : ℕ) : Fin (N k) := (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose
  have hmem (k : ℕ) := (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose_spec.1
  have hmR : Tendsto (fun k ↦ (partitionMesh (τ k) : ℝ)) atTop (𝓝 0) := by
    simpa using NNReal.tendsto_coe.mpr hm
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ (hmem k).1⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ (hmem k).2⟩⟩ <;> rw [← NNReal.tendsto_coe]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hmR)
      tendsto_const_nhds (fun k ↦ by
        linarith [coe_sub_coe_le_partitionMesh (hτ k).monotone (pick k),
          NNReal.coe_le_coe.mpr (hmem k).2]) (fun k ↦ NNReal.coe_le_coe.mpr (hmem k).1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hmR) (fun k ↦ NNReal.coe_le_coe.mpr (hmem k).2)
      (fun k ↦ by
        linarith [coe_sub_coe_le_partitionMesh (hτ k).monotone (pick k),
          NNReal.coe_lt_coe.mpr (hmem k).1])

private lemma tendsto_stieltjes_step {T : ℝ≥0} (g : StieltjesFunction ℝ≥0)
    (w : ∀ {n : ℕ}, (Fin (n + 1) → ℝ≥0) → Fin n → ℝ) (limPt : ℝ≥0 → ℝ)
    (hw_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ≥0), IsGridPartition T τ →
      ∀ i : Fin n, |w τ i| ≤ C)
    (hlim_pt : ∀ (N : ℕ → ℕ) (τ : ∀ k, Fin (N k + 1) → ℝ≥0) (hτ : ∀ k, IsGridPartition T (τ k)),
      Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0) → ∀ t, (ht : t ∈ Ioc 0 T) →
      Tendsto (fun k ↦ w (τ k) (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose)
        atTop (𝓝 (limPt t)))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hπ : ∀ k, IsGridPartition T (π k)) (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), w (π k) i * (g (π k i.succ) - g (π k i.castSucc))) l
      (𝓝 (∫ t in Ioc 0 T, limPt t ∂g.measure)) := by
  classical
  refine exists_mesh_lt_of_forall_seq
    (F := fun τ ↦ ∑ i, w τ i * (g (τ i.succ) - g (τ i.castSucc))) (fun N τ hτ htm ↦ ?_) hπ hm
  have := isFiniteMeasure_restrict_Ioc g T; obtain ⟨C, _, hC⟩ := hw_bound
  let step (k : ℕ) (t : ℝ≥0) : ℝ :=
    ∑ i : Fin (N k), (Ioc (τ k i.castSucc) (τ k i.succ)).indicator (fun _ ↦ w (τ k) i) t
  have hstep_val (k : ℕ) {t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
      step k t = w (τ k) (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose := by
    let i₀ := (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose
    have hspec := (exists_unique_Ioc_mem_of_isGridPartition (hτ k) ht).choose_spec
    dsimp only [step]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (fun hi ↦ hne (hspec.2 i hi)) _)
      (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hspec.1]
  simp_rw [stieltjes_sum_eq_integral_step (hτ _) g (w (τ _))]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
      aestronglyMeasurable_const.indicator measurableSet_Ioc)
    (integrable_const C) (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      rw [Real.norm_eq_abs]; change |step k t| ≤ C; rw [hstep_val k ht]; exact hC (τ k) (hτ k) _)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      (hlim_pt N τ hτ htm t ht).congr fun k ↦ (hstep_val k ht).symm)

/-- **Convergence of left-endpoint Stieltjes sums of a càdlàg integrand**: `leftItoSum f g (π k)`
converges to `∫ t in Ioc 0 T, Function.leftLim f t ∂g.measure` along any vanishing-mesh net. -/
theorem tendsto_leftItoSum_stieltjes_of_isCadlag {κ : Type*} {l : Filter κ} {T : ℝ≥0}
    (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum f g (π k)) l
      (𝓝 (∫ t in Ioc 0 T, Function.leftLim f t ∂g.measure)) := by
  obtain ⟨M, hM0, hM, _⟩ := exists_abs_le_both_of_isCadlag hf T
  simpa only [leftItoSum_def] using
    tendsto_stieltjes_step g (fun τ i ↦ f (τ i.castSucc)) (Function.leftLim f)
      ⟨M, hM0, fun τ hτ i ↦ hM _ (hτ.mem_Icc i.castSucc)⟩
      (fun N τ hτ htm t ht ↦ (hf.tendsto_nhdsLT_leftLim t).comp
        (cell_endpoints_tendsto_of_mesh_tendsto_zero hτ htm ht).1) hπ hm

/-- **Convergence of discrete Stieltjes covariation sums**: `covariationSum g f (π k)` converges to
`∫ t in Ioc 0 T, (f t - Function.leftLim f t) ∂g.measure` along any vanishing-mesh net. -/
theorem tendsto_covariationSum_of_isCadlag {κ : Type*} {l : Filter κ} {T : ℝ≥0}
    (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ covariationSum g f (π k)) l
      (𝓝 (∫ t in Ioc 0 T, (f t - Function.leftLim f t) ∂g.measure)) := by
  obtain ⟨M, hM0, hM, _⟩ := exists_abs_le_both_of_isCadlag hf T
  refine (tendsto_stieltjes_step g (fun τ i ↦ f (τ i.succ) - f (τ i.castSucc))
    (fun t ↦ f t - Function.leftLim f t)
    ⟨2 * M, by positivity, fun τ hτ i ↦ (abs_sub _ _).trans
      (by linarith [hM _ (hτ.mem_Icc i.succ), hM _ (hτ.mem_Icc i.castSucc)])⟩
    (fun N τ hτ htm t ht ↦ by
      have hc := cell_endpoints_tendsto_of_mesh_tendsto_zero hτ htm ht
      exact ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous t)).tendsto.comp hc.2).sub
        ((hf.tendsto_nhdsLT_leftLim t).comp hc.1)) hπ hm).congr fun k ↦ by
    rw [covariationSum_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Pathwise left-endpoint Stieltjes integral** `g T * f T - g 0 * f 0 - ∫_{(0, T]} f dg`. -/
def pathwiseLeftStieltjesIntegral (g : StieltjesFunction ℝ≥0) (f : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  g T * f T - g 0 * f 0 - ∫ t in Ioc 0 T, f t ∂g.measure

theorem pathwiseLeftStieltjesIntegral_def (g : StieltjesFunction ℝ≥0) (f : ℝ≥0 → ℝ) (T : ℝ≥0) :
    pathwiseLeftStieltjesIntegral g f T =
      g T * f T - g 0 * f 0 - ∫ t in Ioc 0 T, f t ∂g.measure := rfl

@[simp, grind =]
theorem pathwiseLeftStieltjesIntegral_zero_time (g : StieltjesFunction ℝ≥0) (f : ℝ≥0 → ℝ) :
    pathwiseLeftStieltjesIntegral g f 0 = 0 := by simp [pathwiseLeftStieltjesIntegral_def]

@[simp, grind =]
theorem pathwiseLeftStieltjesIntegral_zero_right (g : StieltjesFunction ℝ≥0) (T : ℝ≥0) :
    pathwiseLeftStieltjesIntegral g 0 T = 0 := by simp [pathwiseLeftStieltjesIntegral_def]

@[simp]
theorem pathwiseLeftStieltjesIntegral_const_right (g : StieltjesFunction ℝ≥0) (c : ℝ)
    (T : ℝ≥0) : pathwiseLeftStieltjesIntegral g (fun _ ↦ c) T = 0 := by
  rw [pathwiseLeftStieltjesIntegral_def, setIntegral_const, smul_eq_mul, Measure.real,
    g.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (g.mono zero_le))]; ring

@[simp]
theorem pathwiseLeftStieltjesIntegral_const_mul_right (g : StieltjesFunction ℝ≥0) (c : ℝ)
    (f : ℝ≥0 → ℝ) (T : ℝ≥0) :
    pathwiseLeftStieltjesIntegral g (fun t ↦ c * f t) T =
      c * pathwiseLeftStieltjesIntegral g f T := by
  rw [pathwiseLeftStieltjesIntegral_def, pathwiseLeftStieltjesIntegral_def, integral_const_mul]
  ring

@[simp]
theorem pathwiseLeftStieltjesIntegral_neg_right (g : StieltjesFunction ℝ≥0) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) : pathwiseLeftStieltjesIntegral g (-f) T = -pathwiseLeftStieltjesIntegral g f T := by
  rw [show (-f : ℝ≥0 → ℝ) = fun t ↦ (-1 : ℝ) * f t by ext t; simp]
  simpa using pathwiseLeftStieltjesIntegral_const_mul_right g (-1) f T

theorem pathwiseLeftStieltjesIntegral_add_right (g : StieltjesFunction ℝ≥0) {f₁ f₂ : ℝ≥0 → ℝ}
    {T : ℝ≥0} (hf₁ : IntegrableOn f₁ (Ioc 0 T) g.measure)
    (hf₂ : IntegrableOn f₂ (Ioc 0 T) g.measure) :
    pathwiseLeftStieltjesIntegral g (f₁ + f₂) T =
      pathwiseLeftStieltjesIntegral g f₁ T + pathwiseLeftStieltjesIntegral g f₂ T := by
  rw [pathwiseLeftStieltjesIntegral_def, pathwiseLeftStieltjesIntegral_def,
    pathwiseLeftStieltjesIntegral_def, integral_add' hf₁ hf₂]; simp only [Pi.add_apply]; ring

theorem pathwiseLeftStieltjesIntegral_sub_right (g : StieltjesFunction ℝ≥0) {f₁ f₂ : ℝ≥0 → ℝ}
    {T : ℝ≥0} (hf₁ : IntegrableOn f₁ (Ioc 0 T) g.measure)
    (hf₂ : IntegrableOn f₂ (Ioc 0 T) g.measure) :
    pathwiseLeftStieltjesIntegral g (f₁ - f₂) T =
      pathwiseLeftStieltjesIntegral g f₁ T - pathwiseLeftStieltjesIntegral g f₂ T := by
  rw [sub_eq_add_neg, pathwiseLeftStieltjesIntegral_add_right g hf₁ hf₂.neg,
    pathwiseLeftStieltjesIntegral_neg_right, ← sub_eq_add_neg]

/-- **Stieltjes integration by parts**: `leftItoSum g f (π k)` converges to
`g T * f T - g 0 * f 0 - ∫ t in Ioc 0 T, f t ∂g.measure` along any vanishing-mesh grid net. -/
theorem tendsto_leftItoSum_of_stieltjesFunction_left {κ : Type*} {l : Filter κ} {T : ℝ≥0}
    (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum g f (π k)) l
      (𝓝 (g T * f T - g 0 * f 0 - ∫ t in Ioc 0 T, f t ∂g.measure)) := by
  have hint_ll := integrableOn_leftLim_of_isCadlag g hf T
  have hint_sub : IntegrableOn (fun t ↦ f t - Function.leftLim f t) (Ioc 0 T) g.measure :=
    (integrableOn_of_isCadlag g hf T).sub hint_ll
  have hsum := (tendsto_leftItoSum_stieltjes_of_isCadlag g hf hπ hm).add
    (tendsto_covariationSum_of_isCadlag g hf hπ hm)
  rw [← integral_add hint_ll hint_sub] at hsum; simp_rw [add_sub_cancel] at hsum
  refine (tendsto_const_nhds.sub hsum).congr fun k ↦ ?_
  have hid := mul_sub_mul_eq_leftItoSum_add_covariationSum g f (π k)
  rw [(hπ k).zero_eq, (hπ k).last_eq] at hid; linarith

theorem tendsto_leftItoSum_pathwiseLeftStieltjesIntegral {κ : Type*} {l : Filter κ} {T : ℝ≥0}
    (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum g f (π k)) l (𝓝 (pathwiseLeftStieltjesIntegral g f T)) :=
  tendsto_leftItoSum_of_stieltjesFunction_left g hf hπ hm

private lemma sum_sub_leftLim_eq_toReal_measure (g : StieltjesFunction ℝ≥0) (S : Finset ℝ≥0) :
    ∑ t ∈ S, (g t - Function.leftLim g t) = (g.measure (S : Set ℝ≥0)).toReal ∧
      g.measure (S : Set ℝ≥0) < ∞ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_lt : g.measure {a} < ∞ := g.measure_singleton a ▸ ENNReal.ofReal_lt_top
    rw [Finset.coe_insert, insert_eq,
      measure_union (disjoint_singleton_left.mpr ha) S.measurableSet]
    refine ⟨?_, ENNReal.add_lt_top.mpr ⟨ha_lt, ih.2⟩⟩
    rw [Finset.sum_insert ha, ENNReal.toReal_add ha_lt.ne ih.2.ne, g.measure_singleton a,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (g.mono.leftLim_le le_rfl)), ih.1]

private lemma exists_finset_jump_rem_lt (g : StieltjesFunction ℝ≥0) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℝ≥0, (g.measure ({t ∈ Ioo 0 T | Function.leftLim g t < g t} \ F)).toReal < δ := by
  classical
  let J : Set ℝ≥0 := {t ∈ Ioo 0 T | Function.leftLim g t < g t}
  have hJ_lt : g.measure J < ∞ :=
    (measure_mono (s := J) (t := Ioc 0 T) fun _ ht ↦ ⟨ht.1.1, ht.1.2.le⟩).trans_lt
      (g.measure_Ioc 0 T ▸ ENNReal.ofReal_lt_top)
  by_cases hne : J.Nonempty
  · have : Countable J := (g.countable_leftLim_ne.mono fun _ (ht : _ ∈ J) ↦ ht.2.ne).to_subtype
    have : Nonempty J := hne.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat J
    let Fn (n : ℕ) : Finset ℝ≥0 := (Finset.range n).image fun m ↦ (e m).val
    have hsub (n : ℕ) : (Fn n : Set ℝ≥0) ⊆ J := fun _ hx ↦ by
      obtain ⟨m, _, rfl⟩ := by simpa [Fn] using hx
      exact (e m).property
    have hmono : Monotone fun n ↦ (Fn n : Set ℝ≥0) := fun a b hab _ hx ↦ by
      obtain ⟨m, hm, rfl⟩ := by simpa [Fn] using hx
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (hm.trans_le hab), rfl⟩)
    have huni : (⋃ n, (Fn n : Set ℝ≥0)) = J := Set.ext fun x ↦ by
      simp only [mem_iUnion, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Fn]
      exact ⟨fun ⟨_, _, _, hx⟩ ↦ hx ▸ (e _).property, fun hx ↦
        let ⟨m, hm⟩ := he ⟨x, hx⟩; ⟨m + 1, m, Nat.lt_succ_self m, congrArg Subtype.val hm⟩⟩
    have htend : Tendsto (fun n ↦ (g.measure (J \ Fn n)).toReal) atTop (𝓝 0) := by
      have hdiff (n : ℕ) : (g.measure (J \ Fn n)).toReal =
          (g.measure J).toReal - (g.measure (Fn n : Set ℝ≥0)).toReal := by
        rw [measure_sdiff (hsub n) (Fn n).finite_toSet.nullMeasurableSet
            (measure_ne_top_of_subset (hsub n) hJ_lt.ne),
          ENNReal.toReal_sub_of_le (measure_mono (hsub n)) hJ_lt.ne]
      simp_rw [hdiff]
      simpa [sub_self] using ((ENNReal.tendsto_toReal hJ_lt.ne).comp
        (by simpa [Function.comp_def, huni] using
          tendsto_measure_iUnion_atTop (μ := g.measure) hmono)).const_sub (g.measure J).toReal
    obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hδ)).exists; exact ⟨Fn n, hn⟩
  · exact ⟨∅, by
      change (g.measure (J \ (∅ : Finset ℝ≥0))).toReal < δ
      simp [Set.not_nonempty_iff_eq_empty.mp hne, hδ]⟩

/-- **Vanishing discrepancy between predictable left-limit and non-predictable Stieltjes sums**:
replacing `g` by `fun t ↦ if t = 0 then g 0 else Function.leftLim g t` leaves the limit of
`leftItoSum · f (π k)` unchanged. -/
theorem tendsto_leftItoSum_leftLim_sub_zero {κ : Type*} {l : Filter κ} {T : ℝ≥0}
    (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum (fun t ↦ if t = 0 then g 0 else Function.leftLim g t) f (π k) -
      leftItoSum g f (π k)) l (𝓝 0) := by
  classical
  let gLeft (t : ℝ≥0) : ℝ := if t = 0 then g 0 else Function.leftLim g t
  refine exists_mesh_lt_of_forall_seq (F := fun τ ↦ leftItoSum gLeft f τ - leftItoSum g f τ)
    (fun M' τ hτ htm ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_) hπ hm
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_on_Icc_of_isCadlag hf T
  let J : Set ℝ≥0 := {t ∈ Ioo 0 T | Function.leftLim g t < g t}
  have hJ_sub : J ⊆ Ioc 0 T := fun _ ht ↦ ⟨ht.1.1, ht.1.2.le⟩
  have hJ_lt_top : g.measure J < ∞ :=
    (measure_mono hJ_sub).trans_lt (g.measure_Ioc 0 T ▸ ENNReal.ofReal_lt_top)
  let δ_jmp : ℝ := ε / (2 * (2 * B + 1)); let ε₁ : ℝ := ε / (2 * (g T - g 0 + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith [g.mono (zero_le : (0 : ℝ≥0) ≤ T)])
  obtain ⟨F, hF_rem⟩ := exists_finset_jump_rem_lt g T (by positivity : 0 < δ_jmp)
  have hF_rc (t : ℝ≥0) : ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ s : ℝ≥0, t ≤ s → s ≤ t + δ → |f s - f t| < ε₁ := by
    have hgt : t < t + 1 := lt_add_of_pos_right t zero_lt_one
    have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨t + 1, hgt⟩
    obtain ⟨w, htw, hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
      (Filter.inter_mem ((hf.isRightContinuous t) (Metric.ball_mem_nhds (f t) hε₁))
        (Ioo_mem_nhdsGT hgt))
    have htwR : (t : ℝ) < w := NNReal.coe_lt_coe.mpr htw
    refine ⟨⟨((w : ℝ) - t) / 2, by linarith⟩,
      NNReal.coe_pos.mp (by change 0 < ((w : ℝ) - t) / 2; linarith), fun s hts hsδ ↦ ?_⟩
    rcases eq_or_lt_of_le hts with rfl | hts'
    · simpa using hε₁
    · simpa [Real.dist_eq] using (hw ⟨hts', hsδ.trans_lt (NNReal.coe_lt_coe.mp
        (by change (t : ℝ) + ((w : ℝ) - t) / 2 < w; linarith))⟩).1
  choose δF hδF_pos hδF using hF_rc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ : ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ t ∈ F, δ₀ ≤ δF t := by
    by_cases hFn : F.Nonempty
    · let S := F.image δF; have hSn : S.Nonempty := hFn.image _
      exact ⟨S.min' hSn, (Finset.lt_min'_iff S hSn).mpr fun x hx ↦
        let ⟨y, _, hy⟩ := Finset.mem_image.mp hx; hy ▸ hδF_pos y,
        fun t ht ↦ Finset.min'_le S _ (Finset.mem_image_of_mem _ ht)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hFn; subst hFn
      exact ⟨1, zero_lt_one, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  obtain ⟨K, hK⟩ := (htm.eventually (Iio_mem_nhds hδ₀_pos)).exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, leftItoSum_def, leftItoSum_def, ← Finset.sum_sub_distrib]
  let act : Finset (Fin (M' k)) := Finset.univ.filter fun i ↦
    τ k i.castSucc < τ k i.succ ∧ τ k i.castSucc ∈ J
  have hsum_eq : ∑ i : Fin (M' k),
      (gLeft (τ k i.castSucc) * (f (τ k i.succ) - f (τ k i.castSucc)) -
        g (τ k i.castSucc) * (f (τ k i.succ) - f (τ k i.castSucc))) =
      ∑ i ∈ act, (gLeft (τ k i.castSucc) - g (τ k i.castSucc)) *
        (f (τ k i.succ) - f (τ k i.castSucc)) := by
    rw [← Finset.sum_subset (Finset.subset_univ act) fun i _ hi ↦ by
      rw [← sub_mul]; simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
      rcases eq_or_lt_of_le ((hτ k).monotone (Fin.castSucc_le_succ i)) with heq | hlt
      · simp [heq]
      · by_cases h0 : τ k i.castSucc = 0
        · simp [gLeft, h0]
        · have hIoo : τ k i.castSucc ∈ Ioo 0 T :=
            ⟨pos_iff_ne_zero.mpr h0,
              hlt.trans_le ((hτ k).last_eq ▸ (hτ k).monotone (Fin.le_last _))⟩
          simp [gLeft, h0, le_antisymm (g.mono.leftLim_le le_rfl)
            (not_lt.mp fun h ↦ hi hlt ⟨hIoo, h⟩)]]
    exact Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm
  have hbound (S : Finset (Fin (M' k))) (hS : S ⊆ act) (c : ℝ)
      (hf_b : ∀ i ∈ S, |f (τ k i.succ) - f (τ k i.castSucc)| ≤ c) :
      |∑ i ∈ S, (gLeft (τ k i.castSucc) - g (τ k i.castSucc)) *
        (f (τ k i.succ) - f (τ k i.castSucc))| ≤
        c * (g.measure ((S.image (fun i ↦ τ k i.castSucc) : Finset ℝ≥0) : Set ℝ≥0)).toReal := by
    have hinj : ∀ a ∈ S, ∀ b ∈ S, τ k a.castSucc = τ k b.castSucc → a = b := fun a ha b hb heq ↦ by
      by_contra hne
      have ha' := (Finset.mem_filter.mp (hS ha)).2.1; have hb' := (Finset.mem_filter.mp (hS hb)).2.1
      rcases lt_or_gt_of_ne hne with h | h
      · exact (ha'.trans_le ((hτ k).monotone (Fin.succ_le_castSucc_iff.mpr h))).ne heq
      · exact (hb'.trans_le ((hτ k).monotone (Fin.succ_le_castSucc_iff.mpr h))).ne heq.symm
    have hg_sum : ∑ i ∈ S, |gLeft (τ k i.castSucc) - g (τ k i.castSucc)| =
        (g.measure ((S.image (fun i ↦ τ k i.castSucc) : Finset ℝ≥0) : Set ℝ≥0)).toReal := by
      have heq_t : ∑ i ∈ S, |gLeft (τ k i.castSucc) - g (τ k i.castSucc)| =
          ∑ i ∈ S, (g (τ k i.castSucc) - Function.leftLim g (τ k i.castSucc)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hm := (Finset.mem_filter.mp (hS hi)).2.2
          rw [abs_of_nonpos (by dsimp [gLeft]; rw [ite_eq_right hm.1.1.ne']; linarith [hm.2])]
          dsimp [gLeft]; rw [ite_eq_right hm.1.1.ne']; ring
      rw [heq_t, ← Finset.sum_image (f := fun x ↦ g x - Function.leftLim g x) hinj,
        (sum_sub_leftLim_eq_toReal_measure g _).1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun i ↦ |gLeft (τ k i.castSucc) - g (τ k i.castSucc)| * c)
        fun i hi ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_b i hi) (abs_nonneg _))
        |>.trans_eq (by rw [← Finset.sum_mul, mul_comm, hg_sum])
  have hA₁ : |∑ i ∈ act.filter (fun i ↦ τ k i.castSucc ∈ F),
      (gLeft (τ k i.castSucc) - g (τ k i.castSucc)) *
      (f (τ k i.succ) - f (τ k i.castSucc))| ≤ ε₁ * (g T - g 0) :=
    (hbound _ (Finset.filter_subset _ _) ε₁ fun i hi ↦ by
      have hFm := (Finset.mem_filter.mp hi).2
      have hsu : τ k i.succ ≤ τ k i.castSucc + δF (τ k i.castSucc) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        linarith [coe_sub_coe_le_partitionMesh (hτ k).monotone i,
          NNReal.coe_lt_coe.mpr ((hK k hk).trans_le (hδ₀ _ hFm))]
      exact (hδF _ (τ k i.succ) ((hτ k).monotone (Fin.castSucc_le_succ i)) hsu).le).trans <|
      mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono (g.measure_Ioc 0 T ▸ ENNReal.ofReal_ne_top)
        (measure_mono fun _ hx ↦ by
          obtain ⟨i, hi, rfl⟩ := by simpa [Finset.coe_image] using hx
          exact hJ_sub (Finset.mem_filter.mp hi.1).2.2)).trans_eq
        (by rw [g.measure_Ioc 0 T, ENNReal.toReal_ofReal (sub_nonneg.mpr (g.mono zero_le))])) hε₁.le
  have hA₂ : |∑ i ∈ act.filter (fun i ↦ τ k i.castSucc ∉ F),
      (gLeft (τ k i.castSucc) - g (τ k i.castSucc)) *
      (f (τ k i.succ) - f (τ k i.castSucc))| ≤ (2 * B) * δ_jmp :=
    (hbound _ (Finset.filter_subset _ _) (2 * B) fun i _ ↦ (abs_sub _ _).trans
      (by linarith [hB _ ((hτ k).mem_Icc i.succ), hB _ ((hτ k).mem_Icc i.castSucc)])).trans <|
      mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono
        (measure_ne_top_of_subset Set.sdiff_subset hJ_lt_top.ne) (measure_mono fun _ hx ↦ by
          obtain ⟨i, hi, rfl⟩ := by simpa [Finset.coe_image] using hx
          exact ⟨(Finset.mem_filter.mp hi.1).2.2, hi.2⟩)).trans hF_rem.le) (by positivity)
  have hb1 : ε₁ * (g T - g 0) < ε / 2 := by
    have hgt : 0 ≤ g T - g 0 := sub_nonneg.mpr (g.mono bot_le)
    dsimp only [ε₁]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hb2 : (2 * B) * δ_jmp < ε / 2 := by
    dsimp only [δ_jmp]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not act (fun i ↦ τ k i.castSucc ∈ F)]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Predictable left-limit Stieltjes sums converge to `pathwiseLeftStieltjesIntegral`**. -/
theorem tendsto_leftItoSum_predictable_pathwiseLeftStieltjesIntegral {κ : Type*} {l : Filter κ}
    {T : ℝ≥0} (g : StieltjesFunction ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {N : κ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hm : Tendsto (fun k ↦ partitionMesh (π k)) l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum (fun t ↦ if t = 0 then g 0 else Function.leftLim g t) f (π k))
      l (𝓝 (pathwiseLeftStieltjesIntegral g f T)) := by
  simpa using (tendsto_leftItoSum_leftLim_sub_zero g hf hπ hm).add
    (tendsto_leftItoSum_pathwiseLeftStieltjesIntegral g hf hπ hm)

end StieltjesIBP

/-! ### 3. Tonelli–Fubini Continuous-Time `(Path-L^p)` and `(Path-L^1)` Inequalities -/

section TonelliPathLpL1

private lemma leftLim_compStieltjes (m : StieltjesFunction ℝ≥0) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici (m 0))) (hcont : ContinuousOn φ (Ici (m 0))) {t : ℝ≥0}
    (ht : 0 < t) :
    Function.leftLim (compStieltjes m hmono hcont) t = φ (Function.leftLim m t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hll_mem : Function.leftLim m t ∈ Ici (m 0) :=
    ge_of_tendsto (m.mono.tendsto_leftLim t) (.of_forall fun _ ↦ m.mono zero_le)
  exact leftLim_eq_of_tendsto ((hcont _ hll_mem).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨m.mono.tendsto_leftLim t, .of_forall fun _ ↦ m.mono zero_le⟩))

private lemma stieltjes_comp_deficit (m : StieltjesFunction ℝ≥0) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici (m 0))) (hcont : ContinuousOn φ (Ici (m 0)))
    (hstrict : StrictMonoOn φ (Ici (m 0))) (T : ℝ≥0) :
    0 ≤ (∫ t in Ioc 0 T, m t ∂(compStieltjes m hmono hcont).measure) -
        (m T * φ (m T) - m 0 * φ (m 0) - ∫ y in m 0..m T, φ y) ∧
      ((∫ t in Ioc 0 T, m t ∂(compStieltjes m hmono hcont).measure) =
          m T * φ (m T) - m 0 * φ (m 0) - ∫ y in m 0..m T, φ y ↔
        ContinuousOn m (Icc 0 T)) := by
  classical
  let φSt := compStieltjes m hmono hcont
  let μ : Measure ℝ≥0 := φSt.measure.restrict (Ioc 0 T)
  let ν : Measure ℝ := volume.restrict (Ioc (m 0) (m T))
  have := isFiniteMeasure_restrict_Ioc φSt T
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hm0_ll (t : ℝ≥0) (ht : 0 < t) : m 0 ≤ Function.leftLim m t :=
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    ge_of_tendsto (m.mono.tendsto_leftLim t) (.of_forall fun _ ↦ m.mono zero_le)
  let ind (t : ℝ≥0) (y : ℝ) : ℝ := if y ≤ m t then 1 else 0
  have hind_int : Integrable (Function.uncurry ind) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_const.ite
        (measurableSet_le measurable_snd (m.mono.measurable.comp measurable_fst))
        measurable_const).aestronglyMeasurable
      (.of_forall fun p ↦ by dsimp [Function.uncurry, ind]; split_ifs <;> simp)
  have hlhs : ∫ t, (∫ y, ind t y ∂ν) ∂μ =
      (∫ t in Ioc 0 T, m t ∂φSt.measure) - m 0 * (φ (m T) - φ (m 0)) := by
    have hin (t : ℝ≥0) (ht : t ∈ Ioc 0 T) : ∫ y, ind t y ∂ν = m t - m 0 := by
      rw [show (fun y ↦ ind t y) = (Iic (m t)).indicator (fun _ ↦ (1 : ℝ)) by
            ext y; simp [ind, indicator_apply],
        integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioc_of_le (m.mono ht.2), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (m.mono zero_le))]
    rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc hin),
      integral_sub (integrableOn_of_isCadlag φSt ⟨fun t ↦ continuousWithinAt_Ioi_iff_Ici.mpr
        (m.right_continuous t), fun t ↦ ⟨_, m.mono.tendsto_nhdsLT t⟩⟩ T) (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_comm, Measure.real, φSt.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (φSt.mono zero_le)), compStieltjes_apply,
      compStieltjes_apply]
  let s (y : ℝ) : ℝ≥0 := sInf {t ∈ Ioc 0 T | y ≤ m t}
  have hs_spec (y : ℝ) (hy : y ∈ Ioc (m 0) (m T)) :
      s y ∈ Ioc 0 T ∧ y ≤ m (s y) ∧ Function.leftLim m (s y) ≤ y ∧
      {t ∈ Ioc 0 T | y ≤ m t} = Icc (s y) T := by
    let A : Set ℝ≥0 := {t ∈ Ioc 0 T | y ≤ m t}
    have hTpos : 0 < T := pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0] at hy; exact hy.1.not_ge hy.2
    have hAne : A.Nonempty := ⟨T, ⟨hTpos, le_rfl⟩, hy.2⟩
    have hs_le_T : s y ≤ T := csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ⟨⟨hTpos, le_rfl⟩, hy.2⟩
    have hy_le : y ≤ m (s y) := by
      by_contra! hlt
      have hgt : s y < s y + 1 := lt_add_of_pos_right _ zero_lt_one
      have : (𝓝[>] s y).NeBot := nhdsGT_neBot_of_exists_gt ⟨s y + 1, hgt⟩
      obtain ⟨w, hsw, hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
        ((continuousWithinAt_Ioi_iff_Ici.mpr (m.right_continuous (s y))) (Iio_mem_nhds hlt))
      obtain ⟨u, huA, huw⟩ := exists_lt_of_csInf_lt hAne hsw
      rcases eq_or_lt_of_le (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ huA) with heq | hsu
      · exact hlt.not_ge (by change y ≤ m (sInf A); rw [heq]; exact huA.2)
      · exact (hw ⟨hsu, huw⟩).not_ge huA.2
    have hs_pos : 0 < s y := by
      by_contra! h0; exact hy.1.not_ge (by rwa [nonpos_iff_eq_zero.mp h0] at hy_le)
    have hll_le : Function.leftLim m (s y) ≤ y := by
      have : (𝓝[<] s y).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
      refine le_of_tendsto (m.mono.tendsto_leftLim (s y)) ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_pos), self_mem_nhdsWithin]
        with u (hu0 : 0 < u) (hus : u < s y)
      by_contra! hgt
      exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (show u ∈ A from ⟨⟨hu0, hus.le.trans hs_le_T⟩, hgt.le⟩))
        |>.not_gt hus
    exact ⟨⟨hs_pos, hs_le_T⟩, hy_le, hll_le, Set.ext fun t ↦
      ⟨fun ht ↦ ⟨csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ht, ht.1.2⟩,
        fun ht ↦ ⟨⟨hs_pos.trans_le ht.1, ht.2⟩, hy_le.trans (m.mono ht.1)⟩⟩⟩
  have hrhs_pt (y : ℝ) (hy : y ∈ Ioc (m 0) (m T)) :
      ∫ t, ind t y ∂μ = φ (m T) - φ (Function.leftLim m (s y)) := by
    have hsp := hs_spec y hy
    rw [show (fun t ↦ ind t y) = {t | y ≤ m t}.indicator (fun _ ↦ (1 : ℝ)) by
          ext t; simp [ind, indicator_apply],
      integral_indicator (measurableSet_le measurable_const m.mono.measurable),
      Measure.restrict_restrict (measurableSet_le measurable_const m.mono.measurable),
      Set.inter_comm, show Ioc 0 T ∩ {t | y ≤ m t} = Icc (s y) T from hsp.2.2.2,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, φSt.measure_Icc,
      leftLim_compStieltjes m hmono hcont hsp.1.1, compStieltjes_apply,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hmono (hm0_ll _ hsp.1.1) (m.mono zero_le)
        ((m.mono.leftLim_le le_rfl).trans (m.mono hsp.1.2))))]
  have hrhs_int : IntegrableOn (fun y ↦ φ (m T) - φ (Function.leftLim m (s y)))
      (Ioc (m 0) (m T)) volume :=
    hind_int.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioc hrhs_pt)
  have hphi_int : IntegrableOn φ (Ioc (m 0) (m T)) volume :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff_int : IntegrableOn (fun y ↦ φ y - φ (Function.leftLim m (s y)))
      (Ioc (m 0) (m T)) volume :=
    ((hrhs_int.add hphi_int).sub (integrable_const (φ (m T)))).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring) measurableSet_Ioc
  have hdiff_eq : (∫ t in Ioc 0 T, m t ∂φSt.measure) -
      (m T * φ (m T) - m 0 * φ (m 0) - ∫ y in m 0..m T, φ y) =
      ∫ y in Ioc (m 0) (m T), (φ y - φ (Function.leftLim m (s y))) ∂volume := by
    have hsplit : ∫ y in Ioc (m 0) (m T), (φ y - φ (Function.leftLim m (s y))) ∂volume =
        (∫ y in Ioc (m 0) (m T), (φ (m T) - φ (Function.leftLim m (s y))) ∂volume) +
        (∫ y in Ioc (m 0) (m T), φ y ∂volume) - ∫ _ in Ioc (m 0) (m T), φ (m T) ∂volume := by
      rw [← integral_add hrhs_int hphi_int,
        ← integral_sub (f := fun y ↦ (φ (m T) - φ (Function.leftLim m (s y))) + φ y)
          (hrhs_int.add hphi_int) (integrable_const (φ (m T)))]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [hsplit, ← integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc hrhs_pt),
      ← integral_integral_swap hind_int, hlhs, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (m.mono zero_le)),
      intervalIntegral.integral_of_le (m.mono zero_le)]; ring
  have hnn : ∀ y ∈ Ioc (m 0) (m T), 0 ≤ φ y - φ (Function.leftLim m (s y)) := fun y hy ↦
    let hsp := hs_spec y hy; sub_nonneg.mpr (hmono (hm0_ll _ hsp.1.1) hy.1.le hsp.2.2.1)
  refine ⟨hdiff_eq.symm ▸ setIntegral_nonneg measurableSet_Ioc hnn, ?_⟩
  rw [← sub_eq_zero, hdiff_eq, continuousOn_Icc_iff_forall_leftLim_eq m.mono
    (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mpr (m.right_continuous t)) T]
  refine ⟨fun hzero t ht ↦ ?_, fun hll ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_⟩
  · by_contra hne
    have hlt : Function.leftLim m t < m t := lt_of_le_of_ne (m.mono.leftLim_le le_rfl) hne
    let a := Function.leftLim m t; let b := m t; let c := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have ha0 : m 0 ≤ a := hm0_ll t ht.1
    have hsub : Ioc c b ⊆ Ioc (m 0) (m T) := fun y hy ↦
      ⟨ha0.trans_lt (hac.trans hy.1), hy.2.trans (m.mono ht.2)⟩
    have hs_eq (y : ℝ) (hy : y ∈ Ioc c b) : s y = t :=
      le_antisymm (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ⟨ht, hy.2⟩) <|
        le_csInf ⟨t, ht, hy.2⟩ fun u hu ↦ by
          by_contra! hut; linarith [m.mono.le_leftLim hut, hac, hy.1, hu.2]
    have hpos : 0 < ∫ y in Ioc c b, (φ y - φ (Function.leftLim m (s y))) ∂volume :=
      calc (0 : ℝ) < (b - c) * (φ c - φ a) :=
            mul_pos (sub_pos.mpr hcb) (sub_pos.mpr (hstrict ha0 (ha0.trans hac.le) hac))
        _ = ∫ _ in Ioc c b, (φ c - φ a) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hcb.le)]
        _ ≤ ∫ y in Ioc c b, (φ y - φ (Function.leftLim m (s y))) ∂volume :=
            setIntegral_mono_on (integrable_const _) (hdiff_int.mono_set hsub) measurableSet_Ioc
              fun y hy ↦ hs_eq y hy ▸
                sub_le_sub_right (hmono (ha0.trans hac.le) (hsub hy).1.le hy.1.le) _
    linarith [setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn) hsub.eventuallySubset]
  · have hsp := hs_spec y hy
    rw [le_antisymm hsp.2.2.1 (hll (s y) hsp.1 ▸ hsp.2.1), sub_self]

/-- **Tonelli–Fubini power Stieltjes inequality with exact continuity characterization**:
`0 ≤ (p / (p - 1)) * ∫_{(0, T]} m d(m^{p-1}) - (m T ^ p - m 0 ^ p)`, with equality iff
`ContinuousOn m (Icc 0 T)`. -/
theorem stieltjes_rpow_integral_ge_sub_rpow (m : StieltjesFunction ℝ≥0) (hm0 : 0 ≤ m 0)
    {p : ℝ} (hp : 1 < p) (T : ℝ≥0) :
    let q := p - 1; have hq : 0 ≤ q := by linarith
    0 ≤ (p / (p - 1)) * (∫ t in Ioc 0 T, m t ∂(rpowStieltjes m hm0 hq).measure) -
        (m T ^ p - m 0 ^ p) ∧
      ((p / (p - 1)) * (∫ t in Ioc 0 T, m t ∂(rpowStieltjes m hm0 hq).measure) =
          m T ^ p - m 0 ^ p ↔ ContinuousOn m (Icc 0 T)) := by
  have hq_pos : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hdef := stieltjes_comp_deficit m (φ := fun y ↦ y ^ (p - 1))
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (hm0.trans hx) hxy hq_pos.le)
    (Real.continuous_rpow_const hq_pos.le).continuousOn
    (fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow (hm0.trans hx) hxy hq_pos) T
  have hm_pow (x : ℝ) (hx : 0 ≤ x) : x * x ^ (p - 1) = x ^ p := by
    rw [← Real.rpow_one_add' hx (by linarith), add_sub_cancel]
  have hscale : (p / (p - 1)) * ((∫ t in Ioc 0 T, m t ∂(rpowStieltjes m hm0 hq_pos.le).measure) -
      (m T * m T ^ (p - 1) - m 0 * m 0 ^ (p - 1) - ∫ y in m 0..m T, y ^ (p - 1))) =
      (p / (p - 1)) * (∫ t in Ioc 0 T, m t ∂(rpowStieltjes m hm0 hq_pos.le).measure) -
        (m T ^ p - m 0 ^ p) := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      hm_pow (m T) (hm0.trans (m.mono zero_le)), hm_pow (m 0) hm0]
    field_simp [hq_pos.ne', hp0.ne']
  refine ⟨hscale ▸ mul_nonneg (div_nonneg hp0.le hq_pos.le) hdef.1, ?_⟩
  rw [← sub_eq_zero, ← hscale, mul_eq_zero, or_iff_right (div_pos hp0 hq_pos).ne', sub_eq_zero]
  exact hdef.2

/-- **Tonelli–Fubini logarithmic Stieltjes inequality with exact continuity characterization**:
`0 ≤ ∫_{(0, T]} m d(log ∘ m) - (m T - m 0)`, with equality iff `ContinuousOn m (Icc 0 T)`. -/
theorem stieltjes_log_integral_ge_sub (m : StieltjesFunction ℝ≥0) (hm0 : 0 < m 0) (T : ℝ≥0) :
    0 ≤ (∫ t in Ioc 0 T, m t ∂(logStieltjes m hm0).measure) - (m T - m 0) ∧
      ((∫ t in Ioc 0 T, m t ∂(logStieltjes m hm0).measure) = m T - m 0 ↔
        ContinuousOn m (Icc 0 T)) := by
  have hdef := stieltjes_comp_deficit m (φ := Real.log)
    (fun _ hx _ _ hxy ↦ Real.log_le_log (hm0.trans_le hx) hxy)
    (fun _ hx ↦ (Real.continuousAt_log (hm0.trans_le hx).ne').continuousWithinAt)
    (fun _ hx _ _ hxy ↦ Real.log_lt_log (hm0.trans_le hx) hxy) T
  rwa [show m T * Real.log (m T) - m 0 * Real.log (m 0) - ∫ y in m 0..m T, Real.log y =
    m T - m 0 by rw [integral_log]; ring] at hdef

/-- **Support-identity for càdlàg running maxima**: `f t = processRunningMax (fun u _ ↦ f u) t ()`
holds `(compStieltjes (runningMaxStieltjes hf) ...).measure`-a.e. on `Ioc 0 T`. -/
theorem ae_eq_processRunningMax_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ici (runningMaxStieltjes hf 0)))
    (hcont : ContinuousOn φ (Ici (runningMaxStieltjes hf 0))) (T : ℝ≥0) :
    ∀ᵐ t ∂((compStieltjes (runningMaxStieltjes hf) hmono hcont).measure.restrict (Ioc 0 T)),
      f t = processRunningMax (fun u _ ↦ f u) t () := by
  let m := runningMaxStieltjes hf; let φSt := compStieltjes m hmono hcont
  have hsing_zero (t : ℝ≥0) (ht : 0 < t) (hlt : f t < m t) : φSt.measure {t} = 0 := by
    have hll : Function.leftLim m t = m t := by
      have hmax : m t = max (Function.leftLim m t) (f t) := processRunningMax_eq_max_leftLim hf t
      have hne : f t ≤ Function.leftLim m t := by
        by_contra! h1; rw [max_eq_right h1.le] at hmax; exact hlt.ne hmax.symm
      exact (max_eq_left hne).symm.trans hmax.symm
    rw [φSt.measure_singleton t, leftLim_compStieltjes m hmono hcont ht, hll,
      compStieltjes_apply, sub_self, ENNReal.ofReal_zero]
  let bad : Set ℝ≥0 := {t ∈ Ioc 0 T | f t < m t}
  suffices hbad : φSt.measure bad = 0 by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hbad] with t ht hmem
    exact le_antisymm (le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun u _ ↦ f u)
      (ω := ()) hf ⟨bot_le, le_rfl⟩) (not_lt.mp fun hlt ↦ ht ⟨hmem, hlt⟩)
  let S (q : {q : ℚ // (0 : ℝ) < q}) : Set ℝ≥0 :=
    {t ∈ Ioo 0 T | (t : ℝ) < q.val ∧ m ⟨q.val, q.property.le⟩ = m t ∧ f t < m t}
  have hS_zero (q : {q : ℚ // (0 : ℝ) < q}) : φSt.measure (S q) = 0 := by
    by_cases hne : (S q).Nonempty
    · let a : ℝ≥0 := sInf (S q); let qR : ℝ≥0 := ⟨q.val, q.property.le⟩
      have hma_eq : m a = m qR := le_antisymm
        (m.mono ((csInf_le ⟨0, fun _ _ ↦ bot_le⟩ hne.some_mem).trans
          (NNReal.coe_le_coe.mp hne.some_mem.2.1.le))) <|
        le_of_forall_pos_lt_add fun ε hε ↦ by
          have hgt : a < a + 1 := lt_add_of_pos_right a zero_lt_one
          have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨a + 1, hgt⟩
          obtain ⟨w, haw, hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
            ((continuousWithinAt_Ioi_iff_Ici.mpr (m.right_continuous a))
              (Iio_mem_nhds (lt_add_of_pos_right (m a) hε)))
          obtain ⟨u, huS, huw⟩ := exists_lt_of_csInf_lt hne haw
          rcases eq_or_lt_of_le (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ huS) with rfl | hau
          · linarith [huS.2.2.1]
          · linarith [huS.2.2.1, show m u < m a + ε from hw ⟨hau, huw⟩]
      have hsub : S q ⊆ (if a ∈ S q then {a} else ∅) ∪ Ioc a qR := fun t ht ↦ by
        rcases eq_or_lt_of_le (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ht) with rfl | hat
        · exact Or.inl (by rw [ite_eq_left ht]; rfl)
        · exact Or.inr ⟨hat, NNReal.coe_le_coe.mp ht.2.1.le⟩
      refine measure_mono_null hsub (measure_union_null (by
        split_ifs with haS; exacts [hsing_zero a haS.1.1 haS.2.2.2, measure_empty]) (by
        rw [φSt.measure_Ioc, compStieltjes_apply, compStieltjes_apply, hma_eq, sub_self,
          ENNReal.ofReal_zero]))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have hcov : bad ⊆ (if T ∈ bad then {T} else ∅) ∪ ⋃ q : {q : ℚ // (0 : ℝ) < q}, S q := by
    intro t ht; rcases ht.1.2.eq_or_lt with rfl | htT
    · exact Or.inl (by rw [ite_eq_left ht]; rfl)
    · have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨T, htT⟩
      obtain ⟨w, htw, hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htT).mp
        (Filter.inter_mem ((hf.isRightContinuous t) (Iio_mem_nhds ht.2)) (Ioo_mem_nhdsGT htT))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr htw)
      have hq0 : (0 : ℝ) < q := (NNReal.coe_pos.mpr ht.1.1).trans hq1
      refine Or.inr (mem_iUnion.mpr ⟨⟨q, hq0⟩, ⟨ht.1.1, htT⟩, hq1,
        le_antisymm ((processRunningMax_le_iff_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
          ⟨q, hq0.le⟩ (m t)).mpr fun u hu ↦ ?_) (m.mono (NNReal.coe_le_coe.mp hq1.le)), ht.2⟩)
      rcases le_or_gt u t with hut | htu
      · exact le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun s _ ↦ f s) (ω := ()) hf
          ⟨bot_le, hut⟩
      · exact (hw ⟨htu, hu.2.trans_lt (NNReal.coe_lt_coe.mp hq2)⟩).1.le
  exact measure_mono_null hcov (measure_union_null (by
    split_ifs with hT; exacts [hsing_zero T hT.1.1 hT.2, measure_empty])
    (measure_iUnion_null hS_zero))

/-- **Continuous-time deterministic `(Path-L^p)` inequality (pre-Young form)** with exact
continuity characterization for any càdlàg `f : ℝ≥0 → ℝ` (`0 ≤ f 0`, `1 < p`). -/
theorem processRunningMax_rpow_le_pathwiseLeftStieltjesIntegral {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hf0 : 0 ≤ f 0) {p : ℝ} (hp : 1 < p) (T : ℝ≥0) :
    let m := runningMaxStieltjes hf; have hm0 : 0 ≤ m 0 := by simpa [m] using hf0
    have hq : 0 ≤ p - 1 := by linarith
    m T ^ p ≤ (p / (p - 1)) * (m T ^ (p - 1) * f T) - (1 / (p - 1)) * m 0 ^ p -
        (p / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T ∧
      (m T ^ p = (p / (p - 1)) * (m T ^ (p - 1) * f T) - (1 / (p - 1)) * m 0 ^ p -
          (p / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T ↔
        ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f u) t ()) (Icc 0 T)) := by
  intro m hm0 hq; have hp1 : p - 1 ≠ 0 := by linarith
  have hst := stieltjes_rpow_integral_ge_sub_rpow m hm0 hp T
  have hae : ∫ t in Ioc 0 T, f t ∂(rpowStieltjes m hm0 hq).measure =
      ∫ t in Ioc 0 T, m t ∂(rpowStieltjes m hm0 hq).measure :=
    integral_congr_ae (ae_eq_processRunningMax_of_isCadlag hf _ _ T)
  have hid : (p / (p - 1)) * (m T ^ (p - 1) * f T) - (1 / (p - 1)) * m 0 ^ p -
      (p / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T - m T ^ p =
      (p / (p - 1)) * (∫ t in Ioc 0 T, m t ∂(rpowStieltjes m hm0 hq).measure) -
        (m T ^ p - m 0 ^ p) := by
    rw [pathwiseLeftStieltjesIntegral_def, rpowStieltjes_apply, rpowStieltjes_apply, hae,
      show m 0 ^ (p - 1) * f 0 = m 0 ^ p by
        rw [show f 0 = m 0 by simp [m], mul_comm, ← Real.rpow_one_add' hm0 (by linarith),
          add_sub_cancel]]
    field_simp [hp1]; ring
  refine ⟨by linarith [hst.1], ?_⟩
  rw [eq_comm, ← sub_eq_zero, hid, sub_eq_zero]; exact hst.2

/-- **Continuous-time deterministic `(Path-L^p)` Doob maximal inequality (post-Young form)**
with exact equality characterization `ContinuousOn bar f (Icc 0 T) ∧ bar f T = (p/(p-1)) * f T⁺`. -/
theorem processRunningMax_rpow_le_pathwiseLeftStieltjesIntegral_doob {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hf0 : 0 ≤ f 0) {p : ℝ} (hp : 1 < p) (T : ℝ≥0) :
    let m := runningMaxStieltjes hf; have hm0 : 0 ≤ m 0 := by simpa [m] using hf0
    have hq : 0 ≤ p - 1 := by linarith
    m T ^ p ≤ (p / (p - 1)) ^ p * max (f T) 0 ^ p - (p / (p - 1)) * m 0 ^ p -
        (p ^ 2 / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T ∧
      (m T ^ p = (p / (p - 1)) ^ p * max (f T) 0 ^ p - (p / (p - 1)) * m 0 ^ p -
          (p ^ 2 / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T ↔
        ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f u) t ()) (Icc 0 T) ∧
          m T = (p / (p - 1)) * max (f T) 0) := by
  intro m hm0 hq; have hmT : 0 ≤ m T := hm0.trans (m.mono zero_le)
  have hq_pos : 0 < p - 1 := by linarith
  have hp_pos : 0 < p := by linarith
  have hconj : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [hq_pos.ne', hp_pos.ne']; ring⟩
  have hpre := processRunningMax_rpow_le_pathwiseLeftStieltjesIntegral hf hf0 hp T
  dsimp only at hpre
  let a : ℝ := (p / (p - 1)) * max (f T) 0; let b : ℝ := m T ^ (p - 1)
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hp_pos.le hq) (le_max_right _ _)
  have hb : 0 ≤ b := Real.rpow_nonneg hmT _
  have hb_pow : b ^ (p / (p - 1)) = m T ^ p := by
    rw [← Real.rpow_mul hmT, mul_div_cancel₀ _ hq_pos.ne']
  have hyoung : a * b ≤ a ^ p / p + m T ^ p / (p / (p - 1)) :=
    hb_pow ▸ Real.young_inequality_of_nonneg ha hb hconj
  have hft_le : (p / (p - 1)) * (m T ^ (p - 1) * f T) ≤ a * b := by
    have := mul_le_mul_of_nonneg_left (le_max_left (f T) 0) hb; nlinarith [div_pos hp_pos hq_pos]
  have hcoeff : m T ^ p - m T ^ p / (p / (p - 1)) = m T ^ p / p := by
    field_simp [hq_pos.ne', hp_pos.ne']; ring
  have hmul_p : p * (a ^ p / p - (1 / (p - 1)) * m 0 ^ p -
      (p / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T) =
      (p / (p - 1)) ^ p * max (f T) 0 ^ p - (p / (p - 1)) * m 0 ^ p -
      (p ^ 2 / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T := by
    rw [Real.mul_rpow (div_nonneg hp_pos.le hq) (le_max_right _ _)]
    field_simp [hq_pos.ne', hp_pos.ne']
  have hineq : m T ^ p ≤ (p / (p - 1)) ^ p * max (f T) 0 ^ p - (p / (p - 1)) * m 0 ^ p -
      (p ^ 2 / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T := by
    have := mul_le_mul_of_nonneg_left (show m T ^ p / p ≤ a ^ p / p - (1 / (p - 1)) * m 0 ^ p -
      (p / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T by
      linarith [hpre.1]) hp_pos.le
    rwa [mul_div_cancel₀ _ hp_pos.ne', hmul_p] at this
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun ⟨hcont, hmt_eq⟩ ↦ ?_⟩⟩
  · have hdiv_eq : m T ^ p / p = a ^ p / p - (1 / (p - 1)) * m 0 ^ p -
        (p / (p - 1)) * pathwiseLeftStieltjesIntegral (rpowStieltjes m hm0 hq) f T := by
      apply mul_left_cancel₀ hp_pos.ne'; rw [mul_div_cancel₀ _ hp_pos.ne', hmul_p, heq]
    exact ⟨hpre.2.mp (by linarith [hpre.1]), ((Real.rpow_left_inj ha hmT hp_pos.ne').mp
      (hb_pow ▸ (Real.young_inequality_eq_iff_of_nonneg ha hb hconj).mp
        (by rw [hb_pow]; linarith [hpre.1]))).symm⟩
  · have hpre_eq := hpre.2.mpr hcont
    have hft_eq : (p / (p - 1)) * (m T ^ (p - 1) * f T) = a * b := by
      rcases le_or_gt 0 (f T) with hge | hlt
      · dsimp [a, b]; rw [max_eq_left hge]; ring
      · have hmT0 : m T = 0 := by rw [hmt_eq, max_eq_right hlt.le, mul_zero]
        simp [a, b, hmT0, max_eq_right hlt.le, Real.zero_rpow hq_pos.ne']
    have hyoung_eq : a * b = a ^ p / p + m T ^ p / (p / (p - 1)) := by
      rw [← hb_pow]; exact (Real.young_inequality_eq_iff_of_nonneg ha hb hconj).mpr
        (by rw [hb_pow, hmt_eq])
    rw [← hmul_p]; apply mul_left_cancel₀ (inv_ne_zero hp_pos.ne')
    rw [inv_mul_cancel_left₀ hp_pos.ne', ← div_eq_inv_mul]; linarith

/-- **Continuous-time deterministic `(Path-L^1)` inequality (pre-Fenchel form)** with exact
continuity characterization for any càdlàg `f : ℝ≥0 → ℝ` (`0 < f 0`). -/
theorem processRunningMax_le_pathwiseLeftStieltjesIntegral_log {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hf0 : 0 < f 0) (T : ℝ≥0) :
    let m := runningMaxStieltjes hf; have hm0 : 0 < m 0 := by simpa [m] using hf0
    m T - m 0 ≤ Real.log (m T) * f T - Real.log (m 0) * f 0 -
        pathwiseLeftStieltjesIntegral (logStieltjes m hm0) f T ∧
      (m T - m 0 = Real.log (m T) * f T - Real.log (m 0) * f 0 -
          pathwiseLeftStieltjesIntegral (logStieltjes m hm0) f T ↔
        ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f u) t ()) (Icc 0 T)) := by
  intro m hm0; have hst := stieltjes_log_integral_ge_sub m hm0 T
  have hae : ∫ t in Ioc 0 T, f t ∂(logStieltjes m hm0).measure =
      ∫ t in Ioc 0 T, m t ∂(logStieltjes m hm0).measure :=
    integral_congr_ae (ae_eq_processRunningMax_of_isCadlag hf _ _ T)
  rw [show Real.log (m T) * f T - Real.log (m 0) * f 0 -
      pathwiseLeftStieltjesIntegral (logStieltjes m hm0) f T =
      ∫ t in Ioc 0 T, m t ∂(logStieltjes m hm0).measure by
    rw [pathwiseLeftStieltjesIntegral_def, logStieltjes_apply, logStieltjes_apply, hae]; ring]
  exact ⟨sub_nonneg.mp hst.1, eq_comm.trans hst.2⟩

/-- **Continuous-time deterministic `(Path-L^1)` Doob `L log L` inequality (post-Fenchel form)**
with exact equality characterization `ContinuousOn bar f (Icc 0 T) ∧ bar f T = exp 1 * f T`. -/
theorem processRunningMax_le_pathwiseLeftStieltjesIntegral_log_doob {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hf0 : 0 < f 0) {T : ℝ≥0} (hfT : 0 < f T) :
    let m := runningMaxStieltjes hf; have hm0 : 0 < m 0 := by simpa [m] using hf0
    (1 - Real.exp (-1)) * m T ≤ m 0 + f T * Real.log (f T) - f 0 * Real.log (f 0) -
        pathwiseLeftStieltjesIntegral (logStieltjes m hm0) f T ∧
      ((1 - Real.exp (-1)) * m T = m 0 + f T * Real.log (f T) - f 0 * Real.log (f 0) -
          pathwiseLeftStieltjesIntegral (logStieltjes m hm0) f T ↔
        ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f u) t ()) (Icc 0 T) ∧
          m T = Real.exp 1 * f T) := by
  intro m hm0; have hmT : 0 < m T := hm0.trans_le (m.mono zero_le)
  have hpre := processRunningMax_le_pathwiseLeftStieltjesIntegral_log hf hf0 T; dsimp only at hpre
  let x : ℝ := m T / (Real.exp 1 * f T)
  have hx : 0 < x := div_pos hmT (mul_pos (Real.exp_pos 1) hfT)
  have hlog_exp : f T * Real.log x = f T * Real.log (m T) - f T * Real.log (f T) - f T := by
    dsimp [x]; rw [Real.log_div hmT.ne' (mul_pos (Real.exp_pos 1) hfT).ne',
      Real.log_mul (Real.exp_pos 1).ne' hfT.ne', Real.log_exp]; ring
  have hfx : f T * (x - 1) = Real.exp (-1) * m T - f T := by
    dsimp [x]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne', hfT.ne']
  have hfenchel : Real.log (m T) * f T ≤ f T * Real.log (f T) + Real.exp (-1) * m T := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hfT.le; linarith
  have hm0_eq : m 0 = f 0 := by simp [m]
  refine ⟨by have h1 := hpre.1; rw [hm0_eq] at h1 ⊢; linarith,
    ⟨fun heq ↦ ?_, fun ⟨hcont, hmt_eq⟩ ↦ ?_⟩⟩
  · have h1 := hpre.1; rw [hm0_eq] at h1 heq
    have hlog_eq : Real.log x = x - 1 := by
      apply mul_left_cancel₀ hfT.ne'; rw [hlog_exp, hfx]; linarith
    have hx1 : x = 1 := by by_contra hne; linarith [Real.log_lt_sub_one_of_pos hx hne]
    exact ⟨hpre.2.mp (by rw [hm0_eq]; linarith),
      (div_eq_one_iff_eq (mul_pos (Real.exp_pos 1) hfT).ne').mp hx1⟩
  · have hpre_eq := hpre.2.mpr hcont
    have hlog_eq : Real.log (m T) * f T = f T * Real.log (f T) + Real.exp (-1) * m T := by
      rw [hmt_eq, Real.log_mul (Real.exp_pos 1).ne' hfT.ne', Real.log_exp,
        show Real.exp (-1) * (Real.exp 1 * f T) = f T by
          rw [← mul_assoc, ← Real.exp_add]; simp]; ring
    rw [hm0_eq] at hpre_eq ⊢; linarith

end TonelliPathLpL1

/-! ### 4. Karandikar–Föllmer Coincidence and `[Nontrivial]` Separation Witnesses -/

section KarandikarCoincidence

/-- If a sequence `u : ℕ → Ω → E` converges in measure to `Y` and `μ`-a.e. pointwise to `Z`,
then `Y =ᵐ[μ] Z`. -/
theorem _root_.MeasureTheory.ae_eq_of_tendstoInMeasure_of_ae_tendsto {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [MetricSpace E] {u : ℕ → Ω → E} {Y Z : Ω → E}
    (hmeas : TendstoInMeasure μ u atTop Y)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω) atTop (𝓝 (Z ω))) : Y =ᵐ[μ] Z := by
  obtain ⟨ns, hns, hsub⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae, hsub] with ω hZ hY
  exact tendsto_nhds_unique hY (hZ.comp hns.tendsto_atTop)

/-- **Karandikar–Föllmer coincidence (right-continuous Stieltjes sums)**: whenever random
vanishing-mesh partitions `π k ω` have non-predictable Riemann–Stieltjes sums `leftItoSum (G · ω)
(X · ω) (π k ω)` converging in `P`-measure to `Y`, `Y` agrees `P`-a.e. with
`pathwiseLeftStieltjesIntegral (G ω) (X · ω) T`. -/
theorem ae_eq_pathwiseLeftStieltjesIntegral_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ≥0} (G : Ω → StieltjesFunction ℝ≥0) {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ X t ω))
    {N : ℕ → Ω → ℕ} {π : ∀ k ω, Fin (N k ω + 1) → ℝ≥0}
    (hπ : ∀ᵐ ω ∂P, ∀ k, IsGridPartition T (π k ω))
    (hm : ∀ᵐ ω ∂P, Tendsto (fun k ↦ partitionMesh (π k ω)) atTop (𝓝 0)) {Y : Ω → ℝ}
    (hmeas : TendstoInMeasure P (fun k ω ↦ leftItoSum (G ω) (X · ω) (π k ω)) atTop Y) :
    Y =ᵐ[P] fun ω ↦ pathwiseLeftStieltjesIntegral (G ω) (X · ω) T :=
  ae_eq_of_tendstoInMeasure_of_ae_tendsto hmeas <| by
    filter_upwards [hX, hπ, hm] with ω hXω hπω hmω
    exact tendsto_leftItoSum_pathwiseLeftStieltjesIntegral (G ω) hXω hπω hmω

/-- **Karandikar–Föllmer coincidence (predictable left-limit Stieltjes sums)**: whenever random
vanishing-mesh partitions `π k ω` have predictable left-limit Riemann–Stieltjes sums converging in
`P`-measure to `Y`, `Y` agrees `P`-a.e. with `pathwiseLeftStieltjesIntegral (G ω) (X · ω) T`. -/
theorem ae_eq_pathwiseLeftStieltjesIntegral_predictable_of_tendstoInMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0} (G : Ω → StieltjesFunction ℝ≥0)
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ X t ω))
    {N : ℕ → Ω → ℕ} {π : ∀ k ω, Fin (N k ω + 1) → ℝ≥0}
    (hπ : ∀ᵐ ω ∂P, ∀ k, IsGridPartition T (π k ω))
    (hm : ∀ᵐ ω ∂P, Tendsto (fun k ↦ partitionMesh (π k ω)) atTop (𝓝 0)) {Y : Ω → ℝ}
    (hmeas : TendstoInMeasure P
      (fun k ω ↦ leftItoSum (fun t ↦ if t = 0 then G ω 0 else Function.leftLim (G ω) t)
        (X · ω) (π k ω)) atTop Y) :
    Y =ᵐ[P] fun ω ↦ pathwiseLeftStieltjesIntegral (G ω) (X · ω) T :=
  ae_eq_of_tendstoInMeasure_of_ae_tendsto hmeas <| by
    filter_upwards [hX, hπ, hm] with ω hXω hπω hmω
    exact tendsto_leftItoSum_predictable_pathwiseLeftStieltjesIntegral (G ω) hXω hπω hmω

/-- **Domain-authentic `[Nontrivial]` separation witnesses**: on `[0, 1] ⊆ ℝ≥0`, there exist
càdlàg paths `f₁, f₂ : ℝ≥0 → ℝ` with `0 < f₁ 0`, `0 < f₂ 0` such that `f₁` has a continuous
running maximum (attaining equality in `(Path-L^p)` for `p = 2`), whereas `f₂` has a jumping
running maximum (giving strict inequality). -/
theorem exists_nontrivial_pathwise_stieltjes_doob_witness :
    ∃ (f₁ f₂ : ℝ≥0 → ℝ) (hf₁ : IsCadlag f₁) (hf₂ : IsCadlag f₂)
      (hf₁0 : 0 < f₁ 0) (hf₂0 : 0 < f₂ 0),
      ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f₁ u) t ()) (Icc 0 1) ∧
      ¬ ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f₂ u) t ()) (Icc 0 1) ∧
      (let m₁ := runningMaxStieltjes hf₁
       m₁ 1 ^ (2 : ℝ) = 2 * (m₁ 1 ^ (1 : ℝ) * f₁ 1) - m₁ 0 ^ (2 : ℝ) -
         2 * pathwiseLeftStieltjesIntegral (rpowStieltjes m₁ (by simpa [m₁] using hf₁0.le)
           zero_le_one) f₁ 1) ∧
      (let m₂ := runningMaxStieltjes hf₂
       m₂ 1 ^ (2 : ℝ) < 2 * (m₂ 1 ^ (1 : ℝ) * f₂ 1) - m₂ 0 ^ (2 : ℝ) -
         2 * pathwiseLeftStieltjesIntegral (rpowStieltjes m₂ (by simpa [m₂] using hf₂0.le)
           zero_le_one) f₂ 1) := by
  let f₁ : ℝ≥0 → ℝ := fun t ↦ 1 + (t : ℝ)
  let f₂ : ℝ≥0 → ℝ := fun t ↦ if t < 1 then 1 else 2
  have hf₁ : IsCadlag f₁ := (continuous_const.add NNReal.continuous_coe).isCadlag
  have hf₂_mono : Monotone f₂ := fun a b hab ↦ by
    dsimp [f₂]; split_ifs with ha hb hb
    · rfl
    · norm_num
    · exact absurd (hab.trans_lt hb) ha
    · rfl
  have hf₂ : IsCadlag f₂ := ⟨fun t ↦ by
    by_cases ht : t < 1
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht) fun s hs ↦ by simp [f₂, hs.2])
        (by simp [f₂, ht])
    · exact (continuousWithinAt_const (b := (2 : ℝ))).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦ by
          simp [f₂, not_lt.mpr ((not_lt.mp ht).trans hs.le)]) (by simp [f₂, ht]),
    fun t ↦ ⟨_, hf₂_mono.tendsto_nhdsLT t⟩⟩
  have hcont₁ : ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f₁ u) t ()) (Icc 0 1) :=
    fun _ _ ↦ (continuousAt_processRunningMax_of_continuousAt hf₁
      (continuous_const.add NNReal.continuous_coe).continuousAt).continuousWithinAt
  have hm₂_eq (t : ℝ≥0) : processRunningMax (fun u _ ↦ f₂ u) t () = f₂ t :=
    le_antisymm ((processRunningMax_le_iff_of_isCadlag (X := fun u _ ↦ f₂ u) (ω := ())
        hf₂ t (f₂ t)).mpr fun _ hu ↦ hf₂_mono hu.2)
      (le_processRunningMax_of_mem_Icc_of_isCadlag (X := fun u _ ↦ f₂ u) (ω := ()) hf₂
        ⟨bot_le, le_rfl⟩)
  have hdiscont₂ : ¬ ContinuousOn (fun t ↦ processRunningMax (fun u _ ↦ f₂ u) t ()) (Icc 0 1) := by
    simp_rw [hm₂_eq]; rw [continuousOn_Icc_iff_forall_leftLim_eq hf₂_mono hf₂.isRightContinuous 1]
    intro hll
    have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hleft1 : Function.leftLim f₂ 1 = 1 := leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s (hs : s < 1) ↦ by simp [f₂, hs]))
    have h1 := hll 1 ⟨zero_lt_one, le_rfl⟩
    simp only [hleft1, f₂, lt_self_iff_false, ↓reduceIte] at h1; norm_num at h1
  have h1 := processRunningMax_rpow_le_pathwiseLeftStieltjesIntegral hf₁ (by norm_num [f₁])
    (by norm_num : (1 : ℝ) < 2) 1
  have h2 := processRunningMax_rpow_le_pathwiseLeftStieltjesIntegral hf₂ (by norm_num [f₂])
    (by norm_num : (1 : ℝ) < 2) 1
  refine ⟨f₁, f₂, hf₁, hf₂, by norm_num [f₁], by norm_num [f₂], hcont₁, hdiscont₂, ?_, ?_⟩
  · simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h1.2.mpr hcont₁
  · exact lt_of_le_of_ne (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h2.1)
      fun heq ↦ hdiscont₂ (h2.2.mp (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using heq))

end KarandikarCoincidence

end ProbabilityTheory

end

