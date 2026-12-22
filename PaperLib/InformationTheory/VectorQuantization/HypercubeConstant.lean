module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Compactness.Compact

/-!
# Hypercube Quantization Constant and Subpartition Convergence

Develops the uniform probability measure on the $d$-dimensional unit hypercube $[0, 1]^d$,
norm equivalence for positive-definite seminorms on $\mathbb{R}^d$, $L^r$-optimal quantization
distortion on $[0, 1]^d$, ball-packing lower bounds, uniform cubic-grid upper bounds,
and Graf–Luschgy subpartition convergence to the hypercube quantization constant $Q_r([0, 1]^d, N)$.

## Main declarations

- `InformationTheory.unitCube`, `InformationTheory.unitCubeIco`,
  `InformationTheory.unitCubeMeasure`, `InformationTheory.volume_unitCube`,
  `InformationTheory.isCompact_unitCube`, `InformationTheory.convex_unitCube`.
- `InformationTheory.seminorm_equiv_norm`, `InformationTheory.absSeminorm1`.
- `InformationTheory.quantDistortion`, `InformationTheory.unitCubeQuantDistortion`,
  `InformationTheory.unitCubeOptDistortion`, `InformationTheory.unitCubeOptDistortion_mul_pow_le`,
  `InformationTheory.hypercubeConstantENNReal`, `InformationTheory.hypercubeConstant`,
  `InformationTheory.hypercubeConstant_pos`, `InformationTheory.tendsto_unitCubeOptDistortion`.

## References

- P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization
  dimension*, IEEE Trans. Inform. Theory **28** (1982), 139–149.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Section 6.2 (Lemma 6.1, Theorem 6.2).
- H. Luschgy and G. Pagès, *Functional Quantization Rate and Uniformity*, Springer, 2023.
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

noncomputable section

namespace InformationTheory

/-! ### 1. Unit Hypercube and Uniform Measure -/

section UnitCube

/-- The closed $d$-dimensional unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional expansion of `InformationTheory.unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The half-open $d$-dimensional unit hypercube $[0, 1)^d \subset \mathbb{R}^d$. -/
def unitCubeIco (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

/-- Definitional expansion of `InformationTheory.unitCubeIco`. -/
theorem unitCubeIco_def (d : ℕ) :
    unitCubeIco d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCubeIco_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeIco d ↔ ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

/-- Inclusion of `[0, 1)^d` into `[0, 1]^d`. -/
theorem unitCubeIco_subset_unitCube (d : ℕ) : unitCubeIco d ⊆ unitCube d :=
  fun _ hx i ↦ Set.Ico_subset_Icc_self (hx i)

/-- The origin lies in `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ Set.left_mem_Icc.mpr zero_le_one

/-- `unitCube d` is nonempty. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- `unitCube d` is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- `unitCube d` is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- `unitCubeIco d` is Borel measurable. -/
theorem measurableSet_unitCubeIco (d : ℕ) : MeasurableSet (unitCubeIco d) := by
  have heq : unitCubeIco d = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
    (EuclideanSpace.proj i).continuous.measurable

/-- `unitCube d` is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hxi hyi ⊢
  constructor <;> nlinarith

/-- `unitCube d` is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hpre : unitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma volume_euclideanBox {d : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ i, x i ∈ I} = volume I ^ d := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I) := by
    ext x; simp
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ hI).nullMeasurableSet, volume_pi_pi]
  simp

/-- The Lebesgue measure of `unitCube d` is `1`. -/
@[simp]
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  rw [unitCube_def, volume_euclideanBox measurableSet_Icc]
  simp [Real.volume_Icc]

/-- The Lebesgue measure of `unitCubeIco d` is `1`. -/
@[simp]
theorem volume_unitCubeIco (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCubeIco d) = 1 := by
  rw [unitCubeIco_def, volume_euclideanBox measurableSet_Ico]
  simp [Real.volume_Ico]

/-- `unitCubeIco d` and `unitCube d` agree almost everywhere under Lebesgue measure. -/
theorem unitCubeIco_ae_eq_unitCube (d : ℕ) : unitCubeIco d =ᵐ[volume] unitCube d := by
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr (unitCubeIco_subset_unitCube d)], ?_⟩
  rw [measure_sdiff (unitCubeIco_subset_unitCube d)
    (measurableSet_unitCubeIco d).nullMeasurableSet (by simp)]
  simp

/-- The uniform probability measure on `[0, 1]^d`. -/
def unitCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)

/-- Definitional expansion of `InformationTheory.unitCubeMeasure`. -/
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d) := rfl

instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) :=
  ⟨by rw [unitCubeMeasure_def, Measure.restrict_apply_univ, volume_unitCube]⟩

/-- The `unitCubeMeasure d` measure of `unitCube d` is `1`. -/
@[simp]
theorem unitCubeMeasure_unitCube (d : ℕ) : unitCubeMeasure d (unitCube d) = 1 := by
  rw [unitCubeMeasure_def, Measure.restrict_apply (measurableSet_unitCube d), inter_self,
    volume_unitCube]

/-- Restricting Lebesgue measure to `[0, 1)^d` equals `unitCubeMeasure d`. -/
theorem volume_restrict_unitCubeIco_eq (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIco d) = unitCubeMeasure d :=
  Measure.restrict_congr_set (unitCubeIco_ae_eq_unitCube d)

end UnitCube

/-! ### 2. Positive-Definite Seminorms and Norm Equivalence -/

section Seminorms

private lemma seminorm_sum_le {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d)) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)

/-- Every seminorm on `EuclideanSpace ℝ (Fin d)` is bounded by a multiple of the Euclidean norm. -/
theorem seminorm_le_const_mul_norm {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d), N x ≤ C * ‖x‖ := by
  let C : ℝ := 1 + ∑ i : Fin d, N (EuclideanSpace.single i 1)
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin d, N (EuclideanSpace.single i 1) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
    linarith
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hdecomp : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    N x = N (∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)) := by rw [← hdecomp]
    _ ≤ ∑ i : Fin d, N (x i • EuclideanSpace.single i (1 : ℝ)) :=
      seminorm_sum_le N Finset.univ _
    _ = ∑ i : Fin d, |x i| * N (EuclideanSpace.single i (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x‖ * N (EuclideanSpace.single i (1 : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (apply_nonneg N _)
    _ = (∑ i : Fin d, N (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ ≤ C * ‖x‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
      linarith

/-- Every seminorm on `EuclideanSpace ℝ (Fin d)` is Lipschitz continuous. -/
theorem seminorm_lipschitz {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzWith K N := by
  obtain ⟨C, hC, hle⟩ := seminorm_le_const_mul_norm N
  refine ⟨⟨C, hC.le⟩, hC, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : N x - N y ≤ N (x - y) := by
    have := map_add_le_add N (x - y) y
    rw [sub_add_cancel] at this
    linarith
  have h2 : N y - N x ≤ N (x - y) := by
    have := map_add_le_add N (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at this
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hle (x - y))

/-- Every seminorm on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem continuous_seminorm {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) : Continuous N :=
  (seminorm_lipschitz N).choose_spec.2.continuous

/-- Every positive-definite seminorm on `EuclideanSpace ℝ (Fin d)` dominates a positive multiple
of the Euclidean norm. -/
theorem exists_const_mul_norm_le_seminorm {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : EuclideanSpace ℝ (Fin d), c₁ * ‖x‖ ≤ N x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
      let i0 : Fin d := ⟨0, hd⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      simp [PiLp.norm_single]
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere 0 1
    obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_seminorm N).continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      simp only [h0, Metric.mem_sphere, dist_self] at hu₀
      norm_num at hu₀
    have hc₁ : 0 < N u₀ :=
      lt_of_le_of_ne (apply_nonneg N u₀) fun h ↦ hu₀_ne (hN u₀ h.symm)
    refine ⟨N u₀, hc₁, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [norm_smul, hnorm_pos.ne']
      have hle : N u₀ ≤ N (‖x‖⁻¹ • x) := hmin hmem
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hle
      calc
        N u₀ * ‖x‖ ≤ (‖x‖⁻¹ * N x) * ‖x‖ := mul_le_mul_of_nonneg_right hle hnorm_pos.le
        _ = N x := by rw [mul_assoc, mul_comm (N x) _, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne',
          one_mul]

/-- Equivalence between a positive-definite seminorm and the Euclidean norm on `ℝ^d`. -/
theorem seminorm_equiv_norm {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖ := by
  obtain ⟨c₁, hc₁, hlo⟩ := exists_const_mul_norm_le_seminorm N hN
  obtain ⟨c₂, hc₂, hhi⟩ := seminorm_le_const_mul_norm N
  refine ⟨c₁, max c₁ c₂, hc₁, le_max_left _ _, fun x ↦ ?_⟩
  exact ⟨hlo x, (hhi x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))⟩

/-- The canonical absolute-value seminorm `x ↦ |x 0|` on `EuclideanSpace ℝ (Fin 1)`. -/
def absSeminorm1 : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
  normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))

/-- Definitional expansion of `InformationTheory.absSeminorm1`. -/
theorem absSeminorm1_def :
    absSeminorm1 = normSeminorm ℝ (EuclideanSpace ℝ (Fin 1)) := rfl

@[simp, grind =]
theorem absSeminorm1_apply (x : EuclideanSpace ℝ (Fin 1)) : absSeminorm1 x = |x 0| := by
  rw [absSeminorm1_def, coe_normSeminorm, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- `absSeminorm1` is positive-definite on `EuclideanSpace ℝ (Fin 1)`. -/
theorem absSeminorm1_eq_zero_iff (x : EuclideanSpace ℝ (Fin 1)) :
    absSeminorm1 x = 0 ↔ x = 0 := by
  rw [absSeminorm1_def, coe_normSeminorm, norm_eq_zero]

end Seminorms

/-! ### 3. Hypercube Quantization Distortion, Subpartition Bound, and Convergence -/

section HypercubeDistortion

/-- Quantization distortion of order `r` for a finite nonempty codebook `Γ` on a measure `μ`
with respect to a seminorm `N`: `∫⁻ ξ, (min_{a ∈ Γ} N(ξ - a))^r ∂μ`. -/
def quantDistortion {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ N (ξ - a)) ^ r) ∂μ

/-- Definitional expansion of `InformationTheory.quantDistortion`. -/
theorem quantDistortion_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) :
    quantDistortion μ N r Γ hΓ =
      ∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ N (ξ - a)) ^ r) ∂μ := rfl

/-- Quantization distortion on the uniform unit cube `[0, 1]^d`. -/
def unitCubeQuantDistortion {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) : ℝ≥0∞ :=
  quantDistortion (unitCubeMeasure d) N r Γ hΓ

/-- Definitional expansion of `InformationTheory.unitCubeQuantDistortion`. -/
theorem unitCubeQuantDistortion_def {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) :
    unitCubeQuantDistortion N r Γ hΓ =
      ∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ N (ξ - a)) ^ r) ∂unitCubeMeasure d := rfl

/-- Optimal `n`-level `L^r`-distortion on `[0, 1]^d`: `e_{n,r}([0, 1]^d, N)^r`. -/
def unitCubeOptDistortion (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (Γ : Finset (EuclideanSpace ℝ (Fin d))) (_ : Γ.Nonempty) (_ : Γ.card ≤ n),
    unitCubeQuantDistortion N r Γ ‹_›

/-- Definitional expansion of `InformationTheory.unitCubeOptDistortion`. -/
theorem unitCubeOptDistortion_def (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    unitCubeOptDistortion d N r n =
      ⨅ (Γ : Finset (EuclideanSpace ℝ (Fin d))) (_ : Γ.Nonempty) (_ : Γ.card ≤ n),
        unitCubeQuantDistortion N r Γ ‹_› := rfl

/-- The infimal normalized `n^(r/d) e_{n,r}([0, 1]^d, N)^r` in `ℝ≥0∞`. -/
def hypercubeConstantENNReal (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n), ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n

/-- Definitional expansion of `InformationTheory.hypercubeConstantENNReal`. -/
theorem hypercubeConstantENNReal_def (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) :
    hypercubeConstantENNReal d N r =
      ⨅ (n : ℕ) (_ : 1 ≤ n),
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n := rfl

/-- The hypercube quantization constant `Q_r([0, 1]^d, N)` in `ℝ`. -/
def hypercubeConstant (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  (hypercubeConstantENNReal d N r).toReal

/-- Definitional expansion of `InformationTheory.hypercubeConstant`. -/
theorem hypercubeConstant_def (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    hypercubeConstant d N r = (hypercubeConstantENNReal d N r).toReal := rfl

lemma continuous_finset_inf'_seminorm {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ Γ.inf' hΓ fun a ↦ N (ξ - a) := by
  classical
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a => exact (continuous_seminorm N).comp (continuous_id.sub continuous_const)
  | cons a s ha hs ih =>
    simp_rw [Finset.inf'_cons hs]
    exact ((continuous_seminorm N).comp (continuous_id.sub continuous_const)).min ih

lemma finset_inf'_seminorm_nonneg {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Γ.inf' hΓ fun a ↦ N (ξ - a) := by
  obtain ⟨a, _, hmin⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ N (ξ - a)
  rw [hmin]
  exact apply_nonneg N _

lemma measurable_finset_inf'_seminorm_rpow {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ N (ξ - a)) ^ r) :=
  measurable_id.ennreal_ofReal.comp
    ((continuous_finset_inf'_seminorm N Γ hΓ).measurable.pow_const r)

lemma unitCubeQuantDistortion_mono {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 ≤ r) {Γ₁ Γ₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓ₁ : Γ₁.Nonempty) (hΓ₂ : Γ₂.Nonempty) (hsub : Γ₁ ⊆ Γ₂) :
    unitCubeQuantDistortion N r Γ₂ hΓ₂ ≤ unitCubeQuantDistortion N r Γ₁ hΓ₁ := by
  refine lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal ?_
  refine Real.rpow_le_rpow (finset_inf'_seminorm_nonneg N Γ₂ hΓ₂ ξ) ?_ hr
  exact Finset.le_inf' hΓ₁ _ fun a ha ↦ Finset.inf'_le (fun b ↦ N (ξ - b)) (hsub ha)

/-- Optimal distortion is antitone in the codebook size `n`. -/
theorem unitCubeOptDistortion_antitone (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    unitCubeOptDistortion d N r n ≤ unitCubeOptDistortion d N r m := by
  refine le_iInf fun Γ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
  exact iInf₂_le_of_le Γ hΓ (iInf_le _ (hcard.trans hmn))

/-- An `n`-quantizer distortion bounds `unitCubeOptDistortion` from above. -/
theorem unitCubeOptDistortion_le (d : ℕ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) {n : ℕ} {Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓ : Γ.Nonempty) (hcard : Γ.card ≤ n) :
    unitCubeOptDistortion d N r n ≤ unitCubeQuantDistortion N r Γ hΓ :=
  iInf₂_le_of_le Γ hΓ (iInf_le _ hcard)

/-- For `1 ≤ m`, subdividing `[0, 1]^d` into `m^d` subcubes of side `1/m` yields
`e_{m^d * k, r}([0, 1]^d, N)^r ≤ m^{-r} e_{k, r}([0, 1]^d, N)^r` (Graf–Luschgy Lemma 6.1). -/
theorem unitCubeOptDistortion_mul_pow_le {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) :
    unitCubeOptDistortion d N r (m ^ d * k) ≤
      ENNReal.ofReal ((m : ℝ) ^ (-r)) * unitCubeOptDistortion d N r k := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmul_ne0 : ENNReal.ofReal ((m : ℝ) ^ (-r)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hm_pos _)).ne'
  have hmul_top : ENNReal.ofReal ((m : ℝ) ^ (-r)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [unitCubeOptDistortion_def, unitCubeOptDistortion_def,
    ENNReal.mul_iInf_of_ne hmul_ne0 hmul_top]
  refine le_iInf fun Γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hmul_ne0 hmul_top]
  refine le_iInf fun hΓ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hmul_ne0 hmul_top]
  refine le_iInf fun hcard ↦ ?_
  let idx : Finset (Fin d → Fin m) := Finset.univ
  let shift : (Fin d → Fin m) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ ((j i : ℕ) : ℝ) / (m : ℝ))
  let Γ_sub : Finset (EuclideanSpace ℝ (Fin d)) :=
    idx.biUnion fun j ↦ Γ.image fun a ↦ shift j + (m : ℝ)⁻¹ • a
  have hidx_ne : idx.Nonempty := by
    refine ⟨fun _ ↦ ⟨0, hm⟩, Finset.mem_univ _⟩
  have hΓ_sub_ne : Γ_sub.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hidx_ne
    obtain ⟨a₀, ha₀⟩ := hΓ
    exact ⟨shift j₀ + (m : ℝ)⁻¹ • a₀, Finset.mem_biUnion.mpr ⟨j₀, hj₀,
      Finset.mem_image_of_mem _ ha₀⟩⟩
  have hcard_sub : Γ_sub.card ≤ m ^ d * k := by
    calc
      Γ_sub.card ≤ ∑ j ∈ idx, (Γ.image fun a ↦ shift j + (m : ℝ)⁻¹ • a).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ idx, k := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans hcard
      _ = idx.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = m ^ d * k := by simp [idx, Fintype.card_pi, Fintype.card_fin]
  refine (unitCubeOptDistortion_le d N r hΓ_sub_ne hcard_sub).trans ?_
  let subCube : (Fin d → Fin m) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ {ξ | ∀ i,
      ξ i ∈ Set.Ico (((j i : ℕ) : ℝ) / (m : ℝ)) ((((j i : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ))}
  have hsubCube_meas : ∀ j : Fin d → Fin m, MeasurableSet (subCube j) := by
    intro j
    have heq : subCube j = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹'
        Set.Ico (((j i : ℕ) : ℝ) / (m : ℝ)) ((((j i : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      ext ξ; simp [subCube]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
      (EuclideanSpace.proj i).continuous.measurable
  have hsubCube_cover : unitCubeIco d = ⋃ j ∈ idx, subCube j := by
    ext ξ
    simp only [mem_unitCubeIco_iff, Set.mem_Ico, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, subCube, Set.mem_ofPred_eq, idx]
    constructor
    · intro hξ
      have hcoord : ∀ i : Fin d, ∃ j : Fin m,
          ((j : ℕ) : ℝ) / (m : ℝ) ≤ ξ i ∧ ξ i < (((j : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ) := by
        intro i
        have hξi := hξ i
        have hfl0 : 0 ≤ ⌊(m : ℝ) * ξ i⌋ := Int.floor_nonneg.mpr (mul_nonneg hm_pos.le hξi.1)
        have hfl_lt : ⌊(m : ℝ) * ξ i⌋ < m := by
          rw [Int.floor_lt]
          exact_mod_cast mul_lt_of_lt_one_right hm_pos hξi.2
        let n0 : ℕ := ⌊(m : ℝ) * ξ i⌋.toNat
        have hn0_eq : (n0 : ℤ) = ⌊(m : ℝ) * ξ i⌋ := Int.toNat_of_nonneg hfl0
        have hn0_lt : n0 < m := by omega
        refine ⟨⟨n0, hn0_lt⟩, ?_, ?_⟩
        · rw [div_le_iff₀ hm_pos]
          have hfl : (n0 : ℝ) ≤ (m : ℝ) * ξ i := by
            have := Int.floor_le ((m : ℝ) * ξ i)
            rw [← hn0_eq] at this
            exact_mod_cast this
          change (n0 : ℝ) ≤ ξ i * (m : ℝ)
          linarith
        · rw [lt_div_iff₀ hm_pos]
          have hlt' : (m : ℝ) * ξ i < (n0 : ℝ) + 1 := by
            have := Int.lt_floor_add_one ((m : ℝ) * ξ i)
            rw [← hn0_eq] at this
            exact_mod_cast this
          push_cast
          linarith
      choose c hc using hcoord
      exact ⟨c, hc⟩
    · rintro ⟨j, hj⟩ i
      have hji := hj i
      have h0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) / (m : ℝ) := by positivity
      have h1 : (((j i : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]
        exact_mod_cast (j i).isLt
      exact ⟨h0.trans hji.1, hji.2.trans_le h1⟩
  have hsubCube_disj : Set.PairwiseDisjoint (↑idx) subCube := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    apply hne
    ext i
    have h1i := h1 i
    have h2i := h2 i
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : ((j₁ i : ℕ) + 1 : ℕ) ≤ (j₂ i : ℕ) := hlt
      have hleR : ((((j₁ i : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ ((j₂ i : ℕ) : ℝ) / (m : ℝ) := by
        gcongr
      linarith [h1i.2, h2i.1]
    · have hle : ((j₂ i : ℕ) + 1 : ℕ) ≤ (j₁ i : ℕ) := hlt
      have hleR : ((((j₂ i : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ ((j₁ i : ℕ) : ℝ) / (m : ℝ) := by
        gcongr
      linarith [h2i.2, h1i.1]
  have hT_mp : ∀ j : Fin d → Fin m,
      MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ shift j + (m : ℝ)⁻¹ • u)
        (ENNReal.ofReal ((m : ℝ)⁻¹ ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j
    have hsmul_mp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ (m : ℝ)⁻¹ • u)
        (ENNReal.ofReal ((m : ℝ)⁻¹ ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨(continuous_const_smul (m : ℝ)⁻¹).measurable, ?_⟩
      rw [Measure.map_smul _ (continuous_const_smul (m : ℝ)⁻¹).aemeasurable,
        Measure.map_addHaar_smul volume (inv_ne_zero hm_pos.ne'),
        finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hm_pos.le d),
        smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hm_pos.le d)),
        inv_mul_cancel₀ (pow_ne_zero d hm_pos.ne'), ENNReal.ofReal_one, one_smul]
    exact (MeasureTheory.measurePreserving_add_left volume (shift j)).comp hsmul_mp
  have hT_emb : ∀ j : Fin d → Fin m,
      MeasurableEmbedding (fun u : EuclideanSpace ℝ (Fin d) ↦ shift j + (m : ℝ)⁻¹ • u) := by
    intro j
    exact (Homeomorph.addLeft (shift j)).measurableEmbedding.comp
      (measurableEmbedding_const_smul₀ (inv_ne_zero hm_pos.ne'))
  have hT_img : ∀ j : Fin d → Fin m,
      (fun u : EuclideanSpace ℝ (Fin d) ↦ shift j + (m : ℝ)⁻¹ • u) '' unitCubeIco d =
        subCube j := by
    intro j
    ext ξ
    simp only [Set.mem_image, mem_unitCubeIco_iff, Set.mem_Ico, subCube, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have hui := hu i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shift]
      push_cast
      constructor
      · have h0 : 0 ≤ (m : ℝ)⁻¹ * u i := mul_nonneg (inv_nonneg.mpr hm_pos.le) hui.1
        linarith
      · have hlt : (m : ℝ)⁻¹ * u i < (m : ℝ)⁻¹ * 1 :=
          mul_lt_mul_of_pos_left hui.2 (inv_pos.mpr hm_pos)
        rw [mul_one] at hlt
        calc
          ((j i : ℕ) : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * u i <
              ((j i : ℕ) : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ := add_lt_add_right hlt _
          _ = (((j i : ℕ) : ℝ) + 1) / (m : ℝ) := by ring
    · intro hξ
      refine ⟨(m : ℝ) • (ξ - shift j), fun i ↦ ?_, ?_⟩
      · have hξi := hξ i
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, shift]
        constructor
        · have hsub : 0 ≤ ξ i - ((j i : ℕ) : ℝ) / (m : ℝ) := sub_nonneg.mpr hξi.1
          exact mul_nonneg hm_pos.le hsub
        · have hsub : ξ i - ((j i : ℕ) : ℝ) / (m : ℝ) < (m : ℝ)⁻¹ := by
            push_cast at hξi
            have : (((j i : ℕ) + 1) / (m : ℝ)) - ((j i : ℕ) : ℝ) / (m : ℝ) = (m : ℝ)⁻¹ := by
              ring
            linarith [hξi.2]
          calc
            (m : ℝ) * (ξ i - ((j i : ℕ) : ℝ) / (m : ℝ)) < (m : ℝ) * (m : ℝ)⁻¹ :=
              mul_lt_mul_of_pos_left hsub hm_pos
            _ = 1 := mul_inv_cancel₀ hm_pos.ne'
      · ext i
        simp [← mul_assoc, inv_mul_cancel₀ hm_pos.ne']
  have hpiece : ∀ j : Fin d → Fin m,
      ∫⁻ ξ in subCube j, ENNReal.ofReal ((Γ_sub.inf' hΓ_sub_ne fun b ↦ N (ξ - b)) ^ r) ∂volume ≤
        ENNReal.ofReal ((m : ℝ)⁻¹ ^ d) * ENNReal.ofReal ((m : ℝ) ^ (-r)) *
          unitCubeQuantDistortion N r Γ hΓ := by
    intro j
    rw [← hT_img j, ← (hT_mp j).setLIntegral_comp_emb (hT_emb j) _ (unitCubeIco d)]
    rw [Measure.restrict_smul, lintegral_smul_measure, volume_restrict_unitCubeIco_eq d,
      smul_eq_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [unitCubeQuantDistortion_def, ← lintegral_const_mul _
      (measurable_finset_inf'_seminorm_rpow N r Γ hΓ)]
    refine lintegral_mono fun u ↦ ?_
    have hmem_sub : ∀ a ∈ Γ, (shift j + (m : ℝ)⁻¹ • a) ∈ Γ_sub := fun a ha ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ ha⟩
    obtain ⟨a₀, ha₀, ha₀_min⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ N (u - a)
    have hinf_le : (Γ_sub.inf' hΓ_sub_ne fun b ↦ N ((shift j + (m : ℝ)⁻¹ • u) - b)) ≤
        N ((shift j + (m : ℝ)⁻¹ • u) - (shift j + (m : ℝ)⁻¹ • a₀)) :=
      Finset.inf'_le _ (hmem_sub a₀ ha₀)
    have hdiff : (shift j + (m : ℝ)⁻¹ • u) - (shift j + (m : ℝ)⁻¹ • a₀) =
        (m : ℝ)⁻¹ • (u - a₀) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [hdiff, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hinf_le
    have hnonneg_inf : 0 ≤ Γ_sub.inf' hΓ_sub_ne fun b ↦ N ((shift j + (m : ℝ)⁻¹ • u) - b) :=
      finset_inf'_seminorm_nonneg N Γ_sub hΓ_sub_ne _
    have hrpow_le : (Γ_sub.inf' hΓ_sub_ne fun b ↦ N ((shift j + (m : ℝ)⁻¹ • u) - b)) ^ r ≤
        (m : ℝ) ^ (-r) * (Γ.inf' hΓ fun a ↦ N (u - a)) ^ r := by
      calc
        (Γ_sub.inf' hΓ_sub_ne fun b ↦ N ((shift j + (m : ℝ)⁻¹ • u) - b)) ^ r ≤
            ((m : ℝ)⁻¹ * N (u - a₀)) ^ r := Real.rpow_le_rpow hnonneg_inf hinf_le hr.le
        _ = (m : ℝ)⁻¹ ^ r * (N (u - a₀)) ^ r :=
          Real.mul_rpow (inv_nonneg.mpr hm_pos.le) (apply_nonneg N _)
        _ = (m : ℝ) ^ (-r) * (Γ.inf' hΓ fun a ↦ N (u - a)) ^ r := by
          rw [Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, ha₀_min]
    calc
      ENNReal.ofReal ((Γ_sub.inf' hΓ_sub_ne fun b ↦ N ((shift j + (m : ℝ)⁻¹ • u) - b)) ^ r) ≤
          ENNReal.ofReal ((m : ℝ) ^ (-r) * (Γ.inf' hΓ fun a ↦ N (u - a)) ^ r) :=
        ENNReal.ofReal_le_ofReal hrpow_le
      _ = ENNReal.ofReal ((m : ℝ) ^ (-r)) *
          ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ N (u - a)) ^ r) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _)
  calc
    unitCubeQuantDistortion N r Γ_sub hΓ_sub_ne
      = ∫⁻ ξ in unitCubeIco d,
          ENNReal.ofReal ((Γ_sub.inf' hΓ_sub_ne fun b ↦ N (ξ - b)) ^ r) ∂volume := by
        rw [unitCubeQuantDistortion_def, ← volume_restrict_unitCubeIco_eq d]
    _ = ∑ j ∈ idx, ∫⁻ ξ in subCube j,
          ENNReal.ofReal ((Γ_sub.inf' hΓ_sub_ne fun b ↦ N (ξ - b)) ^ r) ∂volume := by
        rw [hsubCube_cover, lintegral_biUnion_finset hsubCube_disj fun j _ ↦ hsubCube_meas j]
    _ ≤ ∑ _j ∈ idx, ENNReal.ofReal ((m : ℝ)⁻¹ ^ d) * ENNReal.ofReal ((m : ℝ) ^ (-r)) *
          unitCubeQuantDistortion N r Γ hΓ :=
        Finset.sum_le_sum fun j _ ↦ hpiece j
    _ = (idx.card : ℝ≥0∞) * (ENNReal.ofReal ((m : ℝ)⁻¹ ^ d) * ENNReal.ofReal ((m : ℝ) ^ (-r)) *
          unitCubeQuantDistortion N r Γ hΓ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((m : ℝ) ^ (-r)) * unitCubeQuantDistortion N r Γ hΓ := by
        have hidx_card : (idx.card : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) ^ d) := by
          simp [idx, Fintype.card_pi, Fintype.card_fin]
        rw [hidx_card, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hm_pos.le d),
          inv_pow, mul_inv_cancel₀ (pow_ne_zero d hm_pos.ne'), ENNReal.ofReal_one, one_mul]

/-- Uniform cubic grid upper bound:
`(m^d)^(r/d) * e_{m^d, r}([0, 1]^d, N)^r ≤ e_{1, r}([0, 1]^d, N)^r`,
and `unitCubeOptDistortion d N r 1` is finite for any seminorm `N` and `r > 0`. -/
theorem unitCubeOptDistortion_one_lt_top {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    unitCubeOptDistortion d N r 1 < ⊤ := by
  let Γ₀ : Finset (EuclideanSpace ℝ (Fin d)) := {0}
  have hΓ₀ : Γ₀.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hcard : Γ₀.card ≤ 1 := by simp [Γ₀]
  obtain ⟨C, hC, hle⟩ := seminorm_le_const_mul_norm N
  have hdist_le : ∀ ξ ∈ unitCube d, (Γ₀.inf' hΓ₀ fun a ↦ N (ξ - a)) ^ r ≤
      (C * Real.sqrt d) ^ r := by
    intro ξ hξ
    simp only [Γ₀, Finset.inf'_singleton, sub_zero]
    have hnorm : ‖ξ‖ ≤ Real.sqrt d := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ i : Fin d, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := hξ i
          rw [Real.norm_eq_abs, abs_of_nonneg hxi.1]
          nlinarith [hxi.1, hxi.2]
        _ = (d : ℝ) := by simp
    exact Real.rpow_le_rpow (apply_nonneg N ξ) ((hle ξ).trans
      (mul_le_mul_of_nonneg_left hnorm hC.le)) hr.le
  refine (unitCubeOptDistortion_le d N r hΓ₀ hcard).trans_lt ?_
  rw [unitCubeQuantDistortion_def, unitCubeMeasure_def]
  have hmono : ∫⁻ ξ in unitCube d,
      ENNReal.ofReal ((Γ₀.inf' hΓ₀ fun a ↦ N (ξ - a)) ^ r) ∂volume ≤
      ∫⁻ _ξ in unitCube d, ENNReal.ofReal ((C * Real.sqrt d) ^ r) ∂volume := by
    refine setLIntegral_mono' (measurableSet_unitCube d) fun ξ hξ ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hdist_le ξ hξ)
  refine hmono.trans_lt ?_
  rw [setLIntegral_const, volume_unitCube, mul_one]
  exact ENNReal.ofReal_lt_top

/-- The hypercube quantization constant `Q_r([0, 1]^d, N)` is finite for every seminorm `N`
and `r > 0`. -/
theorem hypercubeConstantENNReal_lt_top {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    hypercubeConstantENNReal d N r < ⊤ := by
  refine (iInf₂_le_of_le 1 le_rfl le_rfl).trans_lt ?_
  simp only [Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  exact unitCubeOptDistortion_one_lt_top N hr

/-- Ball-packing lower bound on `[0, 1]^d`: for `1 ≤ d`, positive-definite seminorm `N`,
and `r > 0`, there exists `c > 0` with `c ≤ n^(r/d) * unitCubeOptDistortion d N r n`
for all `1 ≤ n`. -/
theorem exists_pos_le_unitCubeOptDistortion {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal c ≤
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_const_mul_norm_le_seminorm N hN
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let Vd : ℝ := (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hVd_pos : 0 < Vd := by
    have hgamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) hgamma
  let κ : ℝ := Vd / c₁ ^ d
  have hκ_pos : 0 < κ := div_pos hVd_pos (pow_pos hc₁ d)
  let t₀ : ℝ := (2 * κ) ^ (-(1 : ℝ) / (d : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  let c : ℝ := (1 / 2) * t₀ ^ r
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht₀_pos r)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul_ne0 : ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne'
  have hmul_top : ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_le_iInf : ENNReal.ofReal c ≤
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n := by
    rw [unitCubeOptDistortion_def, ENNReal.mul_iInf_of_ne hmul_ne0 hmul_top]
    refine le_iInf fun Γ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hmul_ne0 hmul_top]
    refine le_iInf fun hΓ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hmul_ne0 hmul_top]
    refine le_iInf fun hcard ↦ ?_
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Γ.inf' hΓ fun a ↦ N (ξ - a)
    have hf_nn : 0 ≤ᵐ[unitCubeMeasure d] f :=
      ae_of_all _ fun ξ ↦ finset_inf'_seminorm_nonneg N Γ hΓ ξ
    have hf_mble : AEMeasurable f (unitCubeMeasure d) :=
      (continuous_finset_inf'_seminorm N Γ hΓ).measurable.aemeasurable
    have hlayer :=
      MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul (unitCubeMeasure d) hf_nn hf_mble hr
    have htail_bound : ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal (1 - (n : ℝ) * κ * t ^ d) ≤
          unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | t ≤ f ξ} := by
      intro t ht
      have hset_sub : {ξ : EuclideanSpace ℝ (Fin d) | f ξ < t} ⊆
          ⋃ a ∈ Γ, Metric.ball a (t / c₁) := by
        intro ξ hξ
        obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ N (ξ - a)
        simp only [f, Set.mem_ofPred_eq, ha_eq] at hξ
        refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hlt : c₁ * ‖ξ - a‖ < t := (hlow (ξ - a)).trans_lt hξ
        exact (lt_div_iff₀ hc₁).mpr (by linarith)
      have hmeas_lt : unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | f ξ < t} ≤
          ENNReal.ofReal ((n : ℝ) * κ * t ^ d) := by
        calc
          unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | f ξ < t}
            ≤ unitCubeMeasure d (⋃ a ∈ Γ, Metric.ball a (t / c₁)) := measure_mono hset_sub
          _ ≤ ∑ a ∈ Γ, unitCubeMeasure d (Metric.ball a (t / c₁)) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ a ∈ Γ, (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball a (t / c₁)) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [unitCubeMeasure_def]
              exact Measure.restrict_le_self _
          _ = ∑ _a ∈ Γ, ENNReal.ofReal (κ * t ^ d) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
              rw [EuclideanSpace.volume_ball (Fin d) a (t / c₁), Fintype.card_fin]
              rw [← ENNReal.ofReal_pow (div_nonneg ht hc₁.le),
                ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg ht hc₁.le) d)]
              congr 1
              rw [div_pow]
              change (t ^ d / c₁ ^ d) * Vd = κ * t ^ d
              ring
          _ = (Γ.card : ℝ≥0∞) * ENNReal.ofReal (κ * t ^ d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (κ * t ^ d) :=
              mul_le_mul_left (Nat.cast_le.mpr hcard) _
          _ = ENNReal.ofReal ((n : ℝ) * κ * t ^ d) := by
              rw [← ENNReal.ofReal_natCast n,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]
      have hcomp_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | t ≤ f ξ} :=
        measurableSet_le measurable_const (continuous_finset_inf'_seminorm N Γ hΓ).measurable
      have hcompl_eq : {ξ : EuclideanSpace ℝ (Fin d) | t ≤ f ξ}ᶜ =
          {ξ : EuclideanSpace ℝ (Fin d) | f ξ < t} := by
        ext ξ; simp
      have hprob_add : unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | t ≤ f ξ} +
          unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | f ξ < t} = 1 := by
        rw [← hcompl_eq]
        exact (measure_add_measure_compl hcomp_meas).trans
          (instIsProbabilityMeasureUnitCubeMeasure d).measure_univ
      have hsub_le : 1 - ENNReal.ofReal ((n : ℝ) * κ * t ^ d) ≤
          unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | t ≤ f ξ} := by
        have hfin : unitCubeMeasure d {ξ : EuclideanSpace ℝ (Fin d) | f ξ < t} ≠ ⊤ :=
          measure_ne_top _ _
        calc
          1 - ENNReal.ofReal ((n : ℝ) * κ * t ^ d)
            = (unitCubeMeasure d {ξ | t ≤ f ξ} + unitCubeMeasure d {ξ | f ξ < t}) -
                ENNReal.ofReal ((n : ℝ) * κ * t ^ d) := by rw [hprob_add]
          _ ≤ (unitCubeMeasure d {ξ | t ≤ f ξ} + unitCubeMeasure d {ξ | f ξ < t}) -
                unitCubeMeasure d {ξ | f ξ < t} := tsub_le_tsub_left hmeas_lt _
          _ = unitCubeMeasure d {ξ | t ≤ f ξ} := ENNReal.add_sub_cancel_right hfin
      rwa [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    let tn : ℝ := (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * t₀
    have htn_pos : 0 < tn := mul_pos (Real.rpow_pos_of_pos hn_pos _) ht₀_pos
    have htn_pow : (n : ℝ) * κ * tn ^ d = 1 / 2 := by
      have hpow1 : ((n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, neg_div, neg_mul,
          div_mul_cancel₀ _ hd_pos.ne', Real.rpow_neg_one]
      have hpow2 : t₀ ^ d = (2 * κ)⁻¹ := by
        rw [← Real.rpow_natCast]
        change ((2 * κ) ^ (-(1 : ℝ) / (d : ℝ))) ^ (d : ℝ) = (2 * κ)⁻¹
        rw [← Real.rpow_mul (by positivity), neg_div, neg_mul,
          div_mul_cancel₀ _ hd_pos.ne', Real.rpow_neg_one]
      rw [mul_pow, hpow1, hpow2]
      field_simp [hn_pos.ne', hκ_pos.ne']
    have hdist_eq : unitCubeQuantDistortion N r Γ hΓ =
        ∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂unitCubeMeasure d := rfl
    rw [hdist_eq, hlayer]
    have hIoo_sub : Set.Ioo (0 : ℝ) tn ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
    have hmono_int : ENNReal.ofReal r *
        ∫⁻ t in Set.Ioo 0 tn, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (t ^ (r - 1)) ≤
        ENNReal.ofReal r *
          ∫⁻ t in Set.Ioi 0,
            unitCubeMeasure d {a | t ≤ f a} * ENNReal.ofReal (t ^ (r - 1)) := by
      refine mul_le_mul_right ?_ _
      refine (setLIntegral_mono_ae' measurableSet_Ioo ?_).trans
        (lintegral_mono_set hIoo_sub)
      refine ae_of_all _ fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := ht.1.le
      have hpow_mono : t ^ d ≤ tn ^ d := by
        gcongr
        exact ht.2.le
      have h12 : (1 / 2 : ℝ) ≤ 1 - (n : ℝ) * κ * t ^ d := by
        have : (n : ℝ) * κ * t ^ d ≤ (n : ℝ) * κ * tn ^ d := by gcongr
        linarith [htn_pow]
      refine mul_le_mul_left ?_ _
      exact (ENNReal.ofReal_le_ofReal h12).trans (htail_bound t ht_nn)
    have hcalc : ENNReal.ofReal r *
        ∫⁻ t in Set.Ioo 0 tn, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (t ^ (r - 1)) =
        ENNReal.ofReal ((1 / 2) * tn ^ r) := by
      have hlt : ∫⁻ t in Set.Ioo 0 tn, ENNReal.ofReal (t ^ (r - 1)) =
          ENNReal.ofReal (tn ^ r / r) := by
        have hint_pos : -1 < r - 1 := by linarith
        have hI : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1)) (Set.Ioc 0 tn) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le htn_pos.le]
          exact intervalIntegral.intervalIntegrable_rpow' hint_pos
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hI
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
              Real.rpow_nonneg ht.1.le _),
          ← intervalIntegral.integral_of_le htn_pos.le,
          integral_rpow (Or.inl hint_pos)]
        simp [Real.zero_rpow hr.ne', sub_add_cancel]
      have hmul_const :
          ∫⁻ t in Set.Ioo 0 tn, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (t ^ (r - 1)) =
            ENNReal.ofReal (1 / 2) * ∫⁻ t in Set.Ioo 0 tn, ENNReal.ofReal (t ^ (r - 1)) :=
        lintegral_const_mul (ENNReal.ofReal (1 / 2)) (measurable_id.pow_const _).ennreal_ofReal
      rw [hmul_const, hlt, ← mul_assoc, mul_comm (ENNReal.ofReal r) (ENNReal.ofReal (1 / 2)),
        mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne',
        ← ENNReal.ofReal_mul (by norm_num)]
    have hpow_tn : (n : ℝ) ^ (r / (d : ℝ)) * ((1 / 2) * tn ^ r) = c := by
      rw [show tn = (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * t₀ from rfl,
        Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) ht₀_pos.le,
        ← Real.rpow_mul hn_pos.le]
      have hexp : (-(1 : ℝ) / (d : ℝ)) * r = -(r / (d : ℝ)) := by ring
      rw [hexp, Real.rpow_neg hn_pos.le]
      calc
        (n : ℝ) ^ (r / (d : ℝ)) * ((1 / 2) * (((n : ℝ) ^ (r / (d : ℝ)))⁻¹ * t₀ ^ r))
          = (1 / 2) * (((n : ℝ) ^ (r / (d : ℝ)) * ((n : ℝ) ^ (r / (d : ℝ)))⁻¹) * t₀ ^ r) := by
              ring
        _ = (1 / 2) * (1 * t₀ ^ r) := by
              rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne']
        _ = c := by dsimp [c]; ring
    have hmul_le := mul_le_mul_right (hcalc.symm.le.trans hmono_int)
      (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _), hpow_tn] at hmul_le
    exact hmul_le
  exact h_le_iInf

/-- Positivity and finiteness of the hypercube quantization constant `Q_r([0, 1]^d, N)`:
for `1 ≤ d`, positive-definite `N`, and `r > 0`, `0 < hypercubeConstant d N r`. -/
theorem hypercubeConstant_pos {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) :
    0 < hypercubeConstant d N r := by
  obtain ⟨c, hc_pos, hle⟩ := exists_pos_le_unitCubeOptDistortion hd N hN hr
  have hle_const : ENNReal.ofReal c ≤ hypercubeConstantENNReal d N r :=
    le_iInf₂ fun n hn ↦ hle n hn
  have hne_top : hypercubeConstantENNReal d N r ≠ ⊤ :=
    (hypercubeConstantENNReal_lt_top N hr).ne
  rw [hypercubeConstant_def]
  have hreal_le : c ≤ (hypercubeConstantENNReal d N r).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_const
  exact hc_pos.trans_le hreal_le

/-- Positivity and finiteness of `hypercubeConstantENNReal d N r`:
`0 < hypercubeConstantENNReal d N r < ⊤`. -/
theorem hypercubeConstantENNReal_pos {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) :
    0 < hypercubeConstantENNReal d N r := by
  obtain ⟨c, hc_pos, hle⟩ := exists_pos_le_unitCubeOptDistortion hd N hN hr
  exact (ENNReal.ofReal_pos.mpr hc_pos).trans_le (le_iInf₂ fun n hn ↦ hle n hn)

/-- Normalized `n`-level hypercube distortion converges to `hypercubeConstant d N r`
as `n → ∞` (Graf–Luschgy Theorem 6.2). -/
theorem tendsto_unitCubeOptDistortion_ennreal {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h_fin_const : hypercubeConstantENNReal d N r < ⊤ :=
    hypercubeConstantENNReal_lt_top N hr
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε ↦ ?_
  let ε₀ : ℝ≥0∞ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_top : ε₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨k, hk1, hk_lt⟩ : ∃ k : ℕ, 1 ≤ k ∧
      ENNReal.ofReal ((k : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r k <
        hypercubeConstantENNReal d N r + ε₀ / 2 := by
    have hlt : hypercubeConstantENNReal d N r < hypercubeConstantENNReal d N r + ε₀ / 2 :=
      ENNReal.lt_add_right h_fin_const.ne (ENNReal.half_pos hε₀.ne').ne'
    simpa [hypercubeConstantENNReal_def, iInf_lt_iff] using hlt
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_fin : ENNReal.ofReal ((k : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r k ≠ ⊤ := by
    have hsum_top : hypercubeConstantENNReal d N r + ε₀ / 2 < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨h_fin_const, ENNReal.div_lt_top hε₀_top (by norm_num)⟩
    exact (hk_lt.trans hsum_top).ne
  let Ak : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r k
  have htend_ratio : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((((m : ℝ) + 1) / (m : ℝ)) ^ r))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / (m : ℝ)) ^ r) atTop (𝓝 ((1 : ℝ) ^ r)) := by
      have hdiv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
        have : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0]
        rw [tendsto_congr' this]
        have hsum : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa using hsum
      exact hdiv.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h1
    have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp h1
    simpa [Function.comp_def, ENNReal.ofReal_one] using hcomp
  have hmul_tend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((((m : ℝ) + 1) / (m : ℝ)) ^ r) * Ak)
      atTop (𝓝 Ak) := by
    simpa using (ENNReal.Tendsto.mul_const htend_ratio (Or.inr hk_fin))
  have hAk_lt : Ak < hypercubeConstantENNReal d N r + ε := by
    have hlt1 : Ak < hypercubeConstantENNReal d N r + ε₀ :=
      hk_lt.trans (ENNReal.add_lt_add_left h_fin_const.ne
        (ENNReal.half_lt_self hε₀.ne' hε₀_top))
    exact hlt1.trans_le (add_le_add_right (min_le_left _ _) _)
  have hM : ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      ENNReal.ofReal ((((m : ℝ) + 1) / (m : ℝ)) ^ r) * Ak ≤
        hypercubeConstantENNReal d N r + ε := by
    have hev := hmul_tend.eventually (gt_mem_nhds hAk_lt)
    rw [eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    refine ⟨max 1 M₀, le_max_left _ _, fun m hm ↦ (hM₀ m ((le_max_right _ _).trans hm)).le⟩
  obtain ⟨M, hM1, hM_bound⟩ := hM
  rw [eventually_atTop]
  refine ⟨M ^ d * k, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hn1 : 1 ≤ n := by
      have : 1 ≤ M ^ d * k := Nat.mul_pos (Nat.one_le_pow d M hM1) hk1
      exact this.trans hn
    exact le_trans tsub_le_self (iInf₂_le n hn1)
  · let m : ℕ := Nat.floor (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
    have hm_ge_M : M ≤ m := by
      apply Nat.le_floor
      have hM_pow : (M : ℝ) ^ d ≤ (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast hn
      have h1d : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by positivity
      calc
        (M : ℝ) = ((M : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ = ((M : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ ((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg M) d) hM_pow h1d
    have hm1 : 1 ≤ m := hM1.trans hm_ge_M
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmd_le : m ^ d * k ≤ n := by
      have hm_le_real : (m : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
        Nat.floor_le (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hk_pos.le) _)
      have hpow_le : (m : ℝ) ^ d ≤ (n : ℝ) / (k : ℝ) := by
        calc
          (m : ℝ) ^ d = (m : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
          _ ≤ (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_real hd_pos.le
          _ = (n : ℝ) / (k : ℝ) := by
            rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg n) hk_pos.le),
              one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      rw [le_div_iff₀ hk_pos] at hpow_le
      exact_mod_cast hpow_le
    have hn_lt_succ : (n : ℝ) < ((m : ℝ) + 1) ^ d * (k : ℝ) := by
      have hlt_floor : ((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpow_lt : (n : ℝ) / (k : ℝ) < ((m : ℝ) + 1) ^ d := by
        calc
          (n : ℝ) / (k : ℝ) = (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) := by
            rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg n) hk_pos.le),
              one_div_mul_cancel hd_pos.ne', Real.rpow_one]
          _ < ((m : ℝ) + 1) ^ (d : ℝ) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hk_pos.le) _)
              hlt_floor hd_pos
          _ = ((m : ℝ) + 1) ^ d := Real.rpow_natCast _ d
      rwa [div_lt_iff₀ hk_pos] at hpow_lt
    have hopt_le : unitCubeOptDistortion d N r n ≤
        ENNReal.ofReal ((m : ℝ) ^ (-r)) * unitCubeOptDistortion d N r k :=
      (unitCubeOptDistortion_antitone d N r hmd_le).trans
        (unitCubeOptDistortion_mul_pow_le N hr hm1 hk1)
    have hn_rpow_le : (n : ℝ) ^ (r / (d : ℝ)) * (m : ℝ) ^ (-r) ≤
        (((m : ℝ) + 1) / (m : ℝ)) ^ r * (k : ℝ) ^ (r / (d : ℝ)) := by
      have hn_le_rpow : (n : ℝ) ^ (r / (d : ℝ)) ≤
          (((m : ℝ) + 1) ^ d * (k : ℝ)) ^ (r / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_lt_succ.le (div_pos hr hd_pos).le
      have hsplit : (((m : ℝ) + 1) ^ d * (k : ℝ)) ^ (r / (d : ℝ)) =
          ((m : ℝ) + 1) ^ r * (k : ℝ) ^ (r / (d : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg (by positivity) d) hk_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        have hexp : (d : ℝ) * (r / (d : ℝ)) = r := mul_div_cancel₀ r hd_pos.ne'
        rw [hexp]
      rw [hsplit] at hn_le_rpow
      calc
        (n : ℝ) ^ (r / (d : ℝ)) * (m : ℝ) ^ (-r)
          ≤ (((m : ℝ) + 1) ^ r * (k : ℝ) ^ (r / (d : ℝ))) * (m : ℝ) ^ (-r) := by gcongr
        _ = (((m : ℝ) + 1) ^ r / (m : ℝ) ^ r) * (k : ℝ) ^ (r / (d : ℝ)) := by
          rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv]; ring
        _ = (((m : ℝ) + 1) / (m : ℝ)) ^ r * (k : ℝ) ^ (r / (d : ℝ)) := by
          rw [Real.div_rpow (by positivity) hm_pos.le]
    calc
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n
        ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            (ENNReal.ofReal ((m : ℝ) ^ (-r)) * unitCubeOptDistortion d N r k) :=
          mul_le_mul_right hopt_le _
      _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ)) * (m : ℝ) ^ (-r)) *
            unitCubeOptDistortion d N r k := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      _ ≤ ENNReal.ofReal ((((m : ℝ) + 1) / (m : ℝ)) ^ r * (k : ℝ) ^ (r / (d : ℝ))) *
            unitCubeOptDistortion d N r k :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hn_rpow_le) _
      _ = ENNReal.ofReal ((((m : ℝ) + 1) / (m : ℝ)) ^ r) * Ak := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]
      _ ≤ hypercubeConstantENNReal d N r + ε := hM_bound m hm_ge_M

/-- Real-valued convergence:
`n^(r/d) * (unitCubeOptDistortion d N r n).toReal → hypercubeConstant d N r` as `n → ∞`. -/
theorem tendsto_unitCubeOptDistortion {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * (unitCubeOptDistortion d N r n).toReal)
      atTop (𝓝 (hypercubeConstant d N r)) := by
  have h_enn := tendsto_unitCubeOptDistortion_ennreal hd N hr
  have h_top : hypercubeConstantENNReal d N r ≠ ⊤ :=
    (hypercubeConstantENNReal_lt_top N hr).ne
  have h_toReal : Tendsto
      (fun n : ℕ ↦
        (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r n).toReal)
      atTop (𝓝 (hypercubeConstantENNReal d N r).toReal) :=
    (ENNReal.tendsto_toReal h_top).comp h_enn
  refine h_toReal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

end HypercubeDistortion

end InformationTheory
