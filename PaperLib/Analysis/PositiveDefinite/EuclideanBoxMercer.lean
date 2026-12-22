/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import PaperLib.Analysis.PositiveDefinite.MercerExpansion
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mercer Spectral Expansion on Compact Euclidean Boxes

Specializes `MeasureTheory.exists_mercer_expansion` (from
`PaperLib.Analysis.PositiveDefinite.MercerExpansion`) to compact axis-aligned hyperrectangles
`Convex.euclideanBox a b = {x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x.ofLp i ∧ x.ofLp i ≤ b i}`
(from `PaperLib.Analysis.PolyhedralBanach.Hyperrectangle`) equipped with restricted
`volume` measure `Measure.comap Subtype.val volume`:

1. **Measurability, compactness, and Lebesgue measure on `Convex.euclideanBox a b`**:
   - `MeasureTheory.measurableSet_euclideanBox`, `MeasureTheory.isCompact_euclideanBox`,
     `MeasureTheory.instCompactSpaceEuclideanBox`: measurability and compactness for any
     `[Finite ι]`.
   - `MeasureTheory.instIsFiniteMeasureComapSubtypeEuclideanBox`,
     `MeasureTheory.measureReal_comap_subtype_euclideanBox_univ`,
     `MeasureTheory.isOpenPosMeasure_comap_subtype_euclideanBox`: finiteness, exact product-volume
     formula `∏ i, (b i - a i)` when `∀ i, a i ≤ b i`, and open-positivity when `∀ i, a i < b i`.
2. **Compact Euclidean box Mercer expansion** (`exists_mercer_expansion_euclideanBox`):
   for `[Fintype ι]` and `a, b : ι → ℝ` with `∀ i, a i < b i`, every continuous PSD kernel on
   `Convex.euclideanBox a b × Convex.euclideanBox a b` admits nonnegative antitone summable
   eigenvalues `lam : ℕ → ℝ` and continuous eigenfunctions `e : ℕ → C(Convex.euclideanBox a b, ℝ)`
   satisfying the trace identity, `L²`-orthonormality, eigenfunction equations, pointwise
   `HasSum`, and joint `TendstoUniformly` convergence.
3. **Witnesses and sharpness**:
   - `MeasureTheory.mercer_expansion_const_one_witness_euclideanBox`: explicit Mercer expansion for
     `K ≡ 1` on `Convex.euclideanBox (0 : ι → ℝ) 1`.
   - `MeasureTheory.mercer_expansion_rank_one_witness_euclideanBox`: explicit non-constant rank-one
     Mercer expansion for `K (x, y) = 3 * x.1.ofLp i₀ * y.1.ofLp i₀` on
     `Convex.euclideanBox (0 : Fin (d + 1) → ℝ) 1`.
   - `MeasureTheory.not_exists_nonneg_mercer_const_neg_one_euclideanBox`: sharpness witness
     showing `K ≡ -1` admits no nonnegative Mercer expansion on any nonempty `Convex.euclideanBox`.
   - `MeasureTheory.not_exists_mercer_expansion_euclideanBox_of_eq`: degenerate-box sharpness
     witness showing collapse along any coordinate `a i = b i` prevents trace-preserving Mercer
     expansions and `μ`-orthonormal systems for `K ≡ 1`.

## Main declarations

- `MeasureTheory.measurableSet_euclideanBox`, `MeasureTheory.isCompact_euclideanBox`,
  `MeasureTheory.instCompactSpaceEuclideanBox`,
  `MeasureTheory.instIsFiniteMeasureComapSubtypeEuclideanBox`,
  `MeasureTheory.measureReal_comap_subtype_euclideanBox_univ`,
  `MeasureTheory.isOpenPosMeasure_comap_subtype_euclideanBox`,
  `MeasureTheory.exists_mercer_expansion_euclideanBox`,
  `MeasureTheory.mercer_expansion_const_one_witness_euclideanBox`,
  `MeasureTheory.mercer_expansion_rank_one_witness_euclideanBox`,
  `MeasureTheory.not_exists_nonneg_mercer_const_neg_one_euclideanBox`,
  `MeasureTheory.not_exists_mercer_expansion_euclideanBox_of_eq`.

## References

* Xiuyuan Cheng, Zheng Dong, Yao Xie, *Deep spatio-temporal point processes: Advances and new
  directions*, arXiv:2504.06364 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped ENNReal Matrix

namespace MeasureTheory

/-! ### Measure-theoretic properties and Mercer theorem on `Convex.euclideanBox` -/

section BoxMercer

section FiniteBox

variable {ι : Type*} [Finite ι]

/-- `Convex.euclideanBox a b` is Borel measurable in `EuclideanSpace ℝ ι`. -/
theorem measurableSet_euclideanBox (a b : ι → ℝ) :
    MeasurableSet (Convex.euclideanBox a b) := by
  have := Fintype.ofFinite ι
  have heq : Convex.euclideanBox a b =
      ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) ⁻¹' Set.Icc (a i) (b i) := by
    ext x
    simp [Convex.mem_euclideanBox_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable

/-- `Convex.euclideanBox a b` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_euclideanBox (a b : ι → ℝ) :
    IsCompact (Convex.euclideanBox a b) := by
  have := Fintype.ofFinite ι
  rw [← Convex.image_symm_equiv_piBox, Convex.piBox_eq_univ_pi]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv ι ℝ).symm.continuous

/-- Compactness instance for the subtype `Convex.euclideanBox a b`. -/
instance instCompactSpaceEuclideanBox (a b : ι → ℝ) :
    CompactSpace (Convex.euclideanBox a b) :=
  isCompact_iff_compactSpace.1 (isCompact_euclideanBox a b)

end FiniteBox

variable {ι : Type*} [Fintype ι]

/-- The canonical Lebesgue subtype measure on `Convex.euclideanBox a b` is finite. -/
instance instIsFiniteMeasureComapSubtypeEuclideanBox (a b : ι → ℝ) :
    IsFiniteMeasure
      (Measure.comap (Subtype.val : Convex.euclideanBox a b → EuclideanSpace ℝ ι) volume) := by
  refine ⟨?_⟩
  rw [comap_subtypeVal_apply (measurableSet_euclideanBox a b), Subtype.coe_image_univ]
  exact (isCompact_euclideanBox a b).measure_lt_top

/-- When `∀ i, a i ≤ b i`, the Lebesgue subtype measure of `Convex.euclideanBox a b` equals
`∏ i, (b i - a i)`. -/
theorem measureReal_comap_subtype_euclideanBox_univ {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    (Measure.comap (Subtype.val : Convex.euclideanBox a b → EuclideanSpace ℝ ι)
      volume).real Set.univ = ∏ i : ι, (b i - a i) := by
  have hpre : Convex.euclideanBox a b =
      (@WithLp.ofLp 2 (ι → ℝ)) ⁻¹' Convex.piBox a b := by
    ext x
    simp [Convex.mem_euclideanBox_iff, Convex.mem_piBox_iff]
  have hpi : Convex.piBox a b = Set.Icc a b := by
    ext y
    simp [Convex.mem_piBox_iff, Set.mem_Icc, Pi.le_def, forall_and]
  rw [measureReal_def, comap_subtypeVal_apply (measurableSet_euclideanBox a b),
    Subtype.coe_image_univ, hpre,
    (PiLp.volume_preserving_ofLp (ι := ι)).measure_preimage
      ((hpi ▸ measurableSet_Icc).nullMeasurableSet),
    hpi, Real.volume_Icc_pi]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (sub_nonneg.2 (hab _))]

/-- When `∀ i, a i < b i`, the canonical Lebesgue subtype measure on `Convex.euclideanBox a b`
is open-positive. -/
theorem isOpenPosMeasure_comap_subtype_euclideanBox {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    (Measure.comap (Subtype.val : Convex.euclideanBox a b → EuclideanSpace ℝ ι)
      volume).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  rw [comap_subtypeVal_apply (measurableSet_euclideanBox a b)]
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 hU
  let e := (EuclideanSpace.equiv ι ℝ).toHomeomorph
  have hint_pi : interior (Convex.piBox a b) = Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := by
    rw [Convex.interior_piBox]
    ext y
    simp
  have hclos_pi : closure (interior (Convex.piBox a b)) = Convex.piBox a b := by
    rw [hint_pi, closure_pi_set, Convex.piBox_eq_univ_pi]
    exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (hab i).ne
  have hclos_euc : closure (interior (Convex.euclideanBox a b)) = Convex.euclideanBox a b := by
    have himg : e.symm '' interior (Convex.piBox a b) =
        interior (Convex.euclideanBox a b) := by
      rw [← Convex.image_symm_equiv_piBox]
      exact e.symm.image_interior (Convex.piBox a b)
    rw [← himg, ← e.symm.image_closure, hclos_pi]
    exact Convex.image_symm_equiv_piBox a b
  have hx₀_clos : (x₀ : EuclideanSpace ℝ ι) ∈ closure (interior (Convex.euclideanBox a b)) :=
    hclos_euc.symm ▸ x₀.property
  obtain ⟨y, hyV, hyInt⟩ := mem_closure_iff.1 hx₀_clos V hV_open hx₀
  refine (((hV_open.inter isOpen_interior).measure_pos volume ⟨y, hyV, hyInt⟩).trans_le
    (measure_mono ?_)).ne'
  rintro z ⟨hzV, hzInt⟩
  exact ⟨⟨z, interior_subset hzInt⟩, hzV, rfl⟩

/-- **Mercer's theorem on compact Euclidean boxes** (`Convex.euclideanBox a b`, `∀ i, a i < b i`):
every continuous finite-matrix positive-semidefinite kernel on
`Convex.euclideanBox a b × Convex.euclideanBox a b` admits nonnegative, antitone, summable
eigenvalues `lam : ℕ → ℝ` and continuous eigenfunctions `e : ℕ → C(Convex.euclideanBox a b, ℝ)`
satisfying the trace identity, `L²`-orthonormality on `{k | 0 < lam k}`, eigenfunction equations,
pointwise `HasSum`, and joint uniform convergence on
`Convex.euclideanBox a b × Convex.euclideanBox a b`. -/
theorem exists_mercer_expansion_euclideanBox {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {K : C(Convex.euclideanBox a b × Convex.euclideanBox a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Convex.euclideanBox a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    let μ := Measure.comap (Subtype.val : Convex.euclideanBox a b → EuclideanSpace ℝ ι) volume
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(Convex.euclideanBox a b, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
      (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
      (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
      (∀ x y : Convex.euclideanBox a b,
        HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      TendstoUniformly
        (fun N (p : Convex.euclideanBox a b × Convex.euclideanBox a b) ↦
          ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  have := isOpenPosMeasure_comap_subtype_euclideanBox hab
  exact exists_mercer_expansion
    (μ := Measure.comap (Subtype.val : Convex.euclideanBox a b → EuclideanSpace ℝ ι) volume) hK_psd

end BoxMercer

/-! ### Positive and sharpness witnesses on `Convex.euclideanBox` -/

section Witnesses

/-- **Positive witness on the unit hypercube `[0, 1]^ι`**: for the constant kernel `K ≡ 1` on
`Convex.euclideanBox (0 : ι → ℝ) 1`, `lam k = if k = 0 then 1 else 0` and
`e k = if k = 0 then 1 else 0` satisfy every conclusion of
`exists_mercer_expansion_euclideanBox`. -/
theorem mercer_expansion_const_one_witness_euclideanBox (ι : Type*) [Fintype ι] :
    let B := Convex.euclideanBox (0 : ι → ℝ) 1
    let μ := Measure.comap (Subtype.val : B → EuclideanSpace ℝ ι) volume
    let K : C(B × B, ℝ) := ContinuousMap.const _ 1
    let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let e : ℕ → C(B, ℝ) := fun k ↦ if k = 0 then ContinuousMap.const _ 1 else 0
    (∀ k, 0 ≤ lam k) ∧ Antitone lam ∧ Summable lam ∧ (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
    (∀ k, lam k = 0 → e k = 0) ∧ (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
    (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
    (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
    (∀ x y : B, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
    TendstoUniformly
      (fun N (p : B × B) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  intro B μ K lam e
  have h1_int : (∫ _ : B, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one,
      measureReal_comap_subtype_euclideanBox_univ (fun _ ↦ zero_le_one)]
    simp
  refine ⟨fun k ↦ by dsimp [lam]; split_ifs <;> norm_num, fun j k hjk ↦ ?_,
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [lam, show k ≠ 0 by simpa using hk],
    ?_, fun k hk ↦ ?_, fun j k hjk ↦ ?_, fun k hk ↦ ?_, fun k x ↦ ?_, fun x y ↦ ?_, ?_⟩
  · dsimp only [lam]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
    omega
  · rw [tsum_eq_single 0 (fun k hk ↦ by simp [lam, hk])]
    simpa [lam, K] using h1_int.symm
  · have hk0 : k ≠ 0 := by rintro rfl; norm_num [lam] at hk
    simp [e, hk0]
  · by_cases hj : j = 0
    · have hk0 : k ≠ 0 := by omega
      simp [e, hj, hk0]
    · simp [e, hj]
  · have hk0 : k = 0 := by by_contra hne; simp [lam, hne] at hk
    subst hk0
    simpa [e] using h1_int
  · by_cases hk : k = 0
    · subst hk
      simpa [lam, e, K] using h1_int
    · simp [lam, e, hk]
  · simpa [lam, e, K] using
      hasSum_single 0 (f := fun k ↦ lam k * e k x * e k y) fun k hk ↦ by simp [lam, hk]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1] with N hN p
    have hsum_eq : (∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [lam, e]
      · intro k _ hk; simp [lam, hk]
      · intro h0; exfalso; exact (Finset.mem_range.not.1 h0) (Nat.succ_le_iff.1 hN)
    rw [hsum_eq]
    simpa [K] using hε

/-- **Rank-one non-constant witness on `[0, 1]^(d + 1)`**: the kernel
`K (x, y) = 3 * x.1.ofLp i₀ * y.1.ofLp i₀` on `Convex.euclideanBox (0 : Fin (d + 1) → ℝ) 1` admits
an explicit Mercer expansion with `lam 0 = 1`, `e 0 x = √3 * x.1.ofLp i₀`, and
`lam (k + 1) = 0`. -/
theorem mercer_expansion_rank_one_witness_euclideanBox (d : ℕ) (i₀ : Fin (d + 1)) :
    let B := Convex.euclideanBox (0 : Fin (d + 1) → ℝ) 1
    let μ := Measure.comap (Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) volume
    let K : C(B × B, ℝ) :=
      ⟨fun p ↦ 3 * p.1.val.ofLp i₀ * p.2.val.ofLp i₀,
        ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).comp
          (continuous_subtypeVal.comp continuous_fst))).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).comp
            (continuous_subtypeVal.comp continuous_snd)))⟩
    let e₀ : C(B, ℝ) :=
      ⟨fun x ↦ √3 * x.val.ofLp i₀,
        continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).comp continuous_subtypeVal)⟩
    let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let e : ℕ → C(B, ℝ) := fun k ↦ if k = 0 then e₀ else 0
    (∀ k, 0 ≤ lam k) ∧ Antitone lam ∧
    Summable lam ∧ (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧ (∀ k, lam k = 0 → e k = 0) ∧
    (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧ (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
    (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
    (∀ x y : B, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
    TendstoUniformly (fun N (p : B × B) ↦
      ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  intro B μ K e₀ lam e
  have hB_eq : Convex.euclideanBox (0 : Fin (d + 1) → ℝ) 1 =
      (@WithLp.ofLp 2 (Fin (d + 1) → ℝ)) ⁻¹' Convex.piBox 0 1 := by
    ext x; simp [Convex.mem_euclideanBox_iff, Convex.mem_piBox_iff]
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i₀
  have hmp_split : MeasurePreserving eSplit volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i₀
  have hsq_int : ∫ x : B, (x.val.ofLp i₀) ^ 2 ∂μ = 1 / 3 := by
    rw [integral_subtype_comap (measurableSet_euclideanBox (0 : Fin (d + 1) → ℝ) 1)
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (x.ofLp i₀) ^ 2), hB_eq,
      (PiLp.volume_preserving_ofLp (ι := Fin (d + 1))).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.measurableEmbedding
        (fun x : Fin (d + 1) → ℝ ↦ (x i₀) ^ 2) (Convex.piBox 0 1)]
    have hpre_split : Convex.piBox (0 : Fin (d + 1) → ℝ) 1 =
        eSplit ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [Convex.mem_piBox_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
        Set.mem_univ_pi, eSplit, MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro hx
        exact ⟨hx i₀, fun j ↦ hx (i₀.succAbove j)⟩
      · rintro ⟨h0, hj⟩ i
        by_cases hi : i = i₀
        · subst hi; exact h0
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hj j
    rw [hpre_split,
      show (fun x : Fin (d + 1) → ℝ ↦ (x i₀) ^ 2) = fun x ↦ (eSplit x).1 ^ 2 by
        ext x; simp [eSplit, MeasurableEquiv.piFinSuccAbove_apply],
      hmp_split.setIntegral_preimage_emb eSplit.measurableEmbedding
        (fun p : ℝ × (Fin d → ℝ) ↦ p.1 ^ 2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)]
    rw [show (fun p : ℝ × (Fin d → ℝ) ↦ p.1 ^ 2) = fun p ↦ p.1 ^ 2 * (1 : ℝ) by ext p; ring,
      setIntegral_prod_mul (fun u : ℝ ↦ u ^ 2) (fun _ : Fin d → ℝ ↦ (1 : ℝ)) _ _]
    have h1 : (∫ u in Set.Icc (0 : ℝ) 1, u ^ 2) = 1 / 3 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      norm_num
    have h2 : (∫ _ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1), (1 : ℝ)) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        show (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
          Set.Icc (0 : Fin d → ℝ) 1 by
          ext y; simp [Set.mem_Icc, Pi.le_def],
        Real.volume_Icc_pi]
      simp
    rw [h1, h2, mul_one]
  have he₀_sq : ∫ x : B, (e₀ x) ^ 2 ∂μ = 1 := by
    have hrew : (fun x : B ↦ (e₀ x) ^ 2) = fun x : B ↦ 3 * (x.val.ofLp i₀) ^ 2 := by
      ext x
      dsimp only [e₀, ContinuousMap.coe_mk]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hrew, integral_const_mul, hsq_int]
    norm_num
  have hK_trace : ∫ x : B, K (x, x) ∂μ = 1 := by
    have hrew : (fun x : B ↦ K (x, x)) = fun x : B ↦ 3 * (x.val.ofLp i₀) ^ 2 := by
      ext x
      dsimp only [K, ContinuousMap.coe_mk]
      ring
    rw [hrew, integral_const_mul, hsq_int]
    norm_num
  refine ⟨fun k ↦ by dsimp [lam]; split_ifs <;> norm_num, fun j k hjk ↦ ?_,
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [lam, show k ≠ 0 by simpa using hk],
    ?_, fun k hk ↦ ?_, fun j k hjk ↦ ?_, fun k hk ↦ ?_, fun k x ↦ ?_, fun x y ↦ ?_, ?_⟩
  · dsimp only [lam]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
    omega
  · rw [tsum_eq_single 0 (fun k hk ↦ by simp [lam, hk]), hK_trace]
    simp [lam]
  · have hk0 : k ≠ 0 := by rintro rfl; norm_num [lam] at hk
    simp [e, hk0]
  · by_cases hj : j = 0
    · have hk0 : k ≠ 0 := by omega
      simp [e, hj, hk0]
    · simp [e, hj]
  · have hk0 : k = 0 := by by_contra hne; simp [lam, hne] at hk
    subst hk0
    simpa [e] using he₀_sq
  · by_cases hk : k = 0
    · subst hk
      simp only [lam, e, K, e₀, ↓reduceIte, ContinuousMap.coe_mk, one_mul]
      have hrew : (fun y : B ↦ 3 * x.val.ofLp i₀ * y.val.ofLp i₀ * (√3 * y.val.ofLp i₀)) =
          fun y : B ↦ (3 * √3 * x.val.ofLp i₀) * (y.val.ofLp i₀) ^ 2 := by
        ext y; ring
      rw [hrew, integral_const_mul, hsq_int]
      ring
    · simp [lam, e, hk]
  · have hsingle := hasSum_single 0 (f := fun k ↦ lam k * e k x * e k y) fun k hk ↦ by
      simp [lam, hk]
    have h0 : lam 0 * e 0 x * e 0 y = K (x, y) := by
      simp only [lam, e, e₀, K, ↓reduceIte, ContinuousMap.coe_mk, one_mul]
      calc √3 * x.val.ofLp i₀ * (√3 * y.val.ofLp i₀)
          = (√3 * √3) * x.val.ofLp i₀ * y.val.ofLp i₀ := by ring
        _ = 3 * x.val.ofLp i₀ * y.val.ofLp i₀ := by rw [Real.mul_self_sqrt (by norm_num)]
    simpa [h0] using hsingle
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1] with N hN p
    have hsum_eq : (∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) = K p := by
      rw [Finset.sum_eq_single 0]
      · simp only [lam, e, e₀, K, ↓reduceIte, ContinuousMap.coe_mk, one_mul]
        calc √3 * p.1.val.ofLp i₀ * (√3 * p.2.val.ofLp i₀)
            = (√3 * √3) * p.1.val.ofLp i₀ * p.2.val.ofLp i₀ := by ring
          _ = 3 * p.1.val.ofLp i₀ * p.2.val.ofLp i₀ := by rw [Real.mul_self_sqrt (by norm_num)]
      · intro k _ hk; simp [lam, hk]
      · intro h0; exfalso; exact (Finset.mem_range.not.1 h0) (Nat.succ_le_iff.1 hN)
    rw [hsum_eq, dist_self]
    exact hε

/-- **Negative sharpness witness**: on any nonempty `Convex.euclideanBox a b`, the constant kernel
`K ≡ -1` admits no nonnegative Mercer expansion `HasSum (fun k ↦ lam k * e k x * e k y) (-1)`
with `∀ k, 0 ≤ lam k`. -/
theorem not_exists_nonneg_mercer_const_neg_one_euclideanBox {ι : Type*}
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    let B := Convex.euclideanBox a b
    let K : C(B × B, ℝ) := ContinuousMap.const _ (-1)
    ¬ ∃ (lam : ℕ → ℝ) (e : ℕ → C(B, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      (∀ x y : B, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) := by
  rintro B K ⟨lam, e, hlam_nn, hsum⟩
  let x₀ : B := ⟨WithLp.toLp 2 a, fun i ↦ ⟨le_rfl, hab i⟩⟩
  have h0 := (hsum x₀ x₀).nonneg fun k ↦ by
    have hrew : lam k * e k x₀ * e k x₀ = lam k * (e k x₀) ^ 2 := by ring
    rw [hrew]
    exact mul_nonneg (hlam_nn k) (sq_nonneg _)
  simp [K] at h0
  linarith

/-- **Degenerate-box sharpness witness**: if a Euclidean box `Convex.euclideanBox a b` satisfies
`∀ i, a i ≤ b i` and collapses along at least one coordinate `a i = b i`, then `μ = 0` on `B`, so
`K ≡ 1` admits neither a trace-preserving nonnegative Mercer expansion nor a `μ`-orthonormal
system in `C(B, ℝ)`. -/
theorem not_exists_mercer_expansion_euclideanBox_of_eq {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (heq : ∃ i, a i = b i) :
    let B := Convex.euclideanBox a b
    let μ := Measure.comap (Subtype.val : B → EuclideanSpace ℝ ι) volume
    let K : C(B × B, ℝ) := ContinuousMap.const _ 1
    (¬ ∃ (lam : ℕ → ℝ) (e : ℕ → C(B, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ x y : B, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y)))) ∧
    (¬ ∃ e : ℕ → C(B, ℝ),
      ∀ j k, ∫ x : B, e j x * e k x ∂μ = if j = k then 1 else 0) := by
  intro B μ K
  have hμ_real0 : μ.real Set.univ = 0 := by
    rw [measureReal_comap_subtype_euclideanBox_univ hab]
    rcases heq with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 hi.symm)
  have hμ_univ0 : μ Set.univ = 0 := by
    have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    exact ((ENNReal.toReal_eq_zero_iff (μ Set.univ)).1 hμ_real0).resolve_right hfin
  have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.1 hμ_univ0
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, e, hlam_nn, hsumm, htrace, hsum⟩
    rw [hμ_zero, integral_zero_measure] at htrace
    have hall0 : ∀ k, lam k = 0 := fun k ↦
      le_antisymm ((hsumm.le_tsum k fun n _ ↦ hlam_nn n).trans_eq htrace) (hlam_nn k)
    let x₀ : B := ⟨WithLp.toLp 2 a, fun i ↦ ⟨le_rfl, hab i⟩⟩
    have h0 := (hsum x₀ x₀).tsum_eq
    simp [hall0, K] at h0
  · rintro ⟨e, horth⟩
    have h0 := horth 0 0
    rw [hμ_zero, integral_zero_measure] at h0
    simp at h0

end Witnesses

end MeasureTheory
