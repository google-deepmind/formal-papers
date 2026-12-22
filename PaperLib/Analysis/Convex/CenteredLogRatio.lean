/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Convex.StdSimplex.Boundary
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Centered Log-Ratio Coordinates, the Open Simplex, and the Softmax Diffeomorphism

This module develops the finite-index centered log-ratio (CLR) coordinate theory bridging the open
probability simplex `TauCeti.openStdSimplex ℝ ι` and the zero-sum hyperplane
`Convexity.zeroSumHyperplane ι` (defined as the canonical `TauCeti.singleParityCheckCode ℝ ι`) on
`ι → ℝ` (`[Fintype ι]`):

1. **Open and truncated probability simplices**: `TauCeti.openStdSimplex ℝ ι` consists of strictly
   positive probability vectors on `ι`, characterized as the complement of
   `TauCeti.stdSimplexBoundary ℝ ι` in the standard simplex `Convexity.StdSimplex` and via positive
   `ProbabilityTheory.IsProbDist` distributions. We establish convexity, upper coordinate bounds,
   barycenter membership, failure of closedness when `[Nontrivial ι]`, and closedness/compactness
   of `Convexity.truncatedSimplex ι ε` for `0 < ε`.
2. **Zero-sum hyperplane**: `Convexity.zeroSumHyperplane` is an abbreviation for
   `TauCeti.singleParityCheckCode ℝ ι`, the kernel submodule of the coordinate sum linear
   functional on `ι → ℝ`, which is closed and has dimension `Fintype.card ι - 1` when
   `[Nonempty ι]`.
3. **Centered log-ratio map and softmax duality**: `Convexity.centeredLogRatio` sends `π : ι → ℝ`
   to `i ↦ Real.log (π i) - (∑ j, Real.log (π j)) / Fintype.card ι`. It sums to zero, vanishes on
   constants and the uniform barycenter, is positive-scale invariant, and on `[Nonempty ι]` forms
   an exact mutual inverse with `Finset.univ.softmax`, yielding the explicit equivalence
   `Convexity.centeredLogRatioEquiv`, homeomorphism `Convexity.centeredLogRatioHomeomorph`, and
   `C^n` diffeomorphism `Convexity.centeredLogRatioDiffeomorph` (for every regularity `n : ℕ∞ω`,
   in particular `C^∞` and real analytic `ω`) between the barycenter-shifted open submanifold
   `Convexity.openSimplexOffset ι` and `Convexity.zeroSumHyperplane ι`, together with explicit
   mutually inverse Fréchet differentials `Convexity.hasFDerivAt_centeredLogRatio` and
   `Convexity.hasFDerivAt_softmax`.
4. **Uniform `L^∞` bounds and boundary blowup**: on `Convexity.truncatedSimplex ι ε` (`0 < ε`),
   `‖centeredLogRatio π‖ ≤ -Real.log ε`; when `2 ≤ Fintype.card ι` and one coordinate tends to
   `0⁺` while all other coordinates remain bounded below by `c > 0`, `centeredLogRatio` diverges
   to `-∞`.
5. **Nontrivial witnesses**: positive and negative witnesses on `Fin 2` and `Fin 3` for
   `TauCeti.openStdSimplex ℝ`, `truncatedSimplex`, `zeroSumHyperplane`, uniform barycenters, and
   explicit non-uniform `centeredLogRatioEquiv` evaluations.

## Main declarations

- `Convexity.convex_openSimplex`, `Convexity.openSimplex_eq_sdiff_stdSimplexBoundary`,
  `Convexity.openSimplex_iff_isProbDist_pos`, `Convexity.apply_lt_one_of_mem_openSimplex`,
  `Convexity.uniform_mem_openSimplex`, `Convexity.not_isClosed_openSimplex`.
- `Convexity.truncatedSimplex`, `Convexity.truncatedSimplex_def`,
  `Convexity.mem_truncatedSimplex_iff`, `Convexity.truncatedSimplex_subset_openSimplex`,
  `Convexity.convex_truncatedSimplex`, `Convexity.isClosed_truncatedSimplex`,
  `Convexity.isCompact_truncatedSimplex`, `Convexity.uniform_mem_truncatedSimplex`.
- `Convexity.zeroSumHyperplane`, `Convexity.zeroSumHyperplane_def`,
  `Convexity.mem_zeroSumHyperplane`, `Convexity.isClosed_zeroSumHyperplane`,
  `Convexity.finrank_zeroSumHyperplane`, `Convexity.zeroSumProj`.
- `Convexity.centeredLogRatio`, `Convexity.centeredLogRatio_def`,
  `Convexity.centeredLogRatio_apply`, `Convexity.sum_centeredLogRatio`,
  `Convexity.centeredLogRatio_mem_zeroSumHyperplane`, `Convexity.centeredLogRatio_const`,
  `Convexity.centeredLogRatio_uniform`, `Convexity.centeredLogRatio_smul`,
  `Convexity.centeredLogRatio_eq_zero_iff`, `Convexity.centeredLogRatio_eq_zero_iff_eq_uniform`.
- `Convexity.softmax_centeredLogRatio_apply`,
  `Convexity.softmax_centeredLogRatio_of_mem_openSimplex`,
  `Convexity.centeredLogRatio_softmax_apply`,
  `Convexity.centeredLogRatio_softmax_of_mem_zeroSumHyperplane`,
  `Convexity.centeredLogRatioEquiv`, `Convexity.centeredLogRatioHomeomorph`.
- `Convexity.openSimplexOffset`, `Convexity.openSimplexOffsetHomeomorph`,
  `Convexity.contDiffAt_centeredLogRatio`, `Convexity.contDiffOn_centeredLogRatio`,
  `Convexity.contDiffOn_centeredLogRatio_openSimplex`, `Convexity.contDiff_softmax`,
  `Convexity.centeredLogRatioDerivCLM`, `Convexity.hasFDerivAt_centeredLogRatio`,
  `Convexity.softmaxDerivCLM`, `Convexity.hasFDerivAt_softmax`,
  `Convexity.centeredLogRatioDerivCLM_comp_softmaxDerivCLM`,
  `Convexity.softmaxDerivCLM_comp_centeredLogRatioDerivCLM`,
  `Convexity.centeredLogRatioDiffeomorph`.
- `Convexity.abs_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex`,
  `Convexity.norm_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex`,
  `Convexity.centeredLogRatio_le_of_others_ge`,
  `Convexity.tendsto_centeredLogRatio_atBot`,
  `Convexity.exists_mem_openSimplex_tendsto_centeredLogRatio_atBot`.

## References

* Xun Tang, Lexing Ying, *Solving the Fokker-Planck equation of discretized Dean-Kawasaki models
  with functional hierarchical tensor*, arXiv:2503.22816 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Finset
open scoped Topology Manifold ContDiff

namespace Convexity

/-! ### 1. Open and Truncated Probability Simplices -/

section OpenSimplex

/-- `TauCeti.openStdSimplex ℝ ι` is convex. -/
theorem convex_openSimplex (ι : Type*) : Convex ℝ (TauCeti.openStdSimplex ℝ ι) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  obtain ⟨⟨s₁, rfl⟩, hpos₁⟩ := TauCeti.mem_openStdSimplex_iff.mp h₁
  obtain ⟨⟨s₂, rfl⟩, hpos₂⟩ := TauCeti.mem_openStdSimplex_iff.mp h₂
  refine TauCeti.mem_openStdSimplex_iff.mpr ⟨⟨⟨a • s₁.weights + b • s₂.weights, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro x
    simpa using add_nonneg (mul_nonneg ha (s₁.weights_nonneg x))
      (mul_nonneg hb (s₂.weights_nonneg x))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum, s₁.total, s₂.total,
      hab]
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : 0 < b := by linarith
      linarith [mul_pos hb' (hpos₂ i)]
    · linarith [mul_pos ha' (hpos₁ i), mul_nonneg hb (hpos₂ i).le]

/-- Any type supporting a member of `TauCeti.openStdSimplex ℝ` is nonempty. -/
theorem nonempty_of_mem_openSimplex {ι : Type*} {π : ι → ℝ} (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) :
    Nonempty ι := by
  obtain ⟨s, _⟩ := TauCeti.openStdSimplex_subset hπ
  exact s.nonempty

/-- The open simplex equals the standard simplex minus its relative boundary
`TauCeti.stdSimplexBoundary`. -/
theorem openSimplex_eq_sdiff_stdSimplexBoundary {ι : Type*} :
    TauCeti.openStdSimplex ℝ ι =
      (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) \ TauCeti.stdSimplexBoundary ℝ ι := by
  ext π
  constructor
  · intro hπ
    refine ⟨TauCeti.openStdSimplex_subset hπ, fun hbd ↦ ?_⟩
    obtain ⟨_, i, hi⟩ := TauCeti.mem_stdSimplexBoundary.mp hbd
    exact ((TauCeti.mem_openStdSimplex_iff.mp hπ).2 i).ne' hi
  · rintro ⟨hrange, hnotbd⟩
    rcases TauCeti.mem_stdSimplexBoundary_or_forall_pos hrange with hbd | hpos
    · exact (hnotbd hbd).elim
    · exact TauCeti.mem_openStdSimplex_iff.mpr ⟨hrange, hpos⟩

/-- Every coordinate of a point in `TauCeti.openStdSimplex ℝ` is at most `1`. -/
theorem apply_le_one_of_mem_openSimplex {ι : Type*} {π : ι → ℝ}
    (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) (i : ι) : π i ≤ 1 := by
  obtain ⟨s, rfl⟩ := TauCeti.openStdSimplex_subset hπ
  exact s.weights_apply_le_one i

section

variable {ι : Type*} [Fintype ι]

/-- Characterization of `TauCeti.openStdSimplex ℝ` as strictly positive finite probability
distributions (`ProbabilityTheory.IsProbDist`). -/
theorem openSimplex_iff_isProbDist_pos {π : ι → ℝ} :
    π ∈ TauCeti.openStdSimplex ℝ ι ↔ ProbabilityTheory.IsProbDist π ∧ ∀ i, 0 < π i := by
  rw [TauCeti.mem_openStdSimplex_iff_sum_eq_one, ProbabilityTheory.isProbDist_iff]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩,
    fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩⟩

/-- Every member of `TauCeti.openStdSimplex ℝ` defines a simplex weight on `Finset.univ`. -/
theorem isSimplexWeightOn_of_mem_openSimplex {π : ι → ℝ} (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) :
    (Finset.univ : Finset ι).IsSimplexWeightOn π := by
  obtain ⟨hpos, hsum⟩ := TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ
  exact Finset.isSimplexWeightOn_iff.mpr ⟨fun i _ ↦ (hpos i).le, hsum⟩

/-- For any nonempty finite index type `ι` and vector `s : ι → ℝ`, `Finset.univ.softmax s`
lies in `TauCeti.openStdSimplex ℝ ι`. -/
theorem softmax_mem_openSimplex [Nonempty ι] (s : ι → ℝ) :
    Finset.univ.softmax s ∈ TauCeti.openStdSimplex ℝ ι :=
  TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr
    ⟨fun i ↦ Finset.softmax_pos Finset.univ_nonempty s i, Finset.sum_softmax Finset.univ_nonempty s⟩

/-- When `2 ≤ Fintype.card ι`, every coordinate of a point in `TauCeti.openStdSimplex ℝ` is
strictly less than `1`. -/
theorem apply_lt_one_of_mem_openSimplex (hcard : 2 ≤ Fintype.card ι) {π : ι → ℝ}
    (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) (i : ι) : π i < 1 := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  exact StdSimplex.apply_lt_one_of_mem_range_weights
    (TauCeti.openStdSimplex_subset hπ) hji
    ((TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).1 j)

/-- Every point of `TauCeti.openStdSimplex ℝ` has supremum norm at most `1`. -/
theorem norm_le_one_of_mem_openSimplex {π : ι → ℝ} (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) :
    ‖π‖ ≤ 1 := by
  have hmem := StdSimplex.range_toFun_comp_weights_subset_closedBall ι
    (TauCeti.openStdSimplex_subset hπ)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hmem

/-- On a nonempty finite type, the uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹` lies in
`TauCeti.openStdSimplex ℝ ι`. -/
theorem uniform_mem_openSimplex [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ TauCeti.openStdSimplex ℝ ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr
    ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), ?_⟩
  simp [hcard]

/-- The weight vector of `Convexity.StdSimplex.barycenter` lies in `TauCeti.openStdSimplex ℝ ι`. -/
theorem weights_barycenter_mem_openSimplex [Nonempty ι] :
    ⇑(StdSimplex.barycenter : StdSimplex ℝ ι).weights ∈ TauCeti.openStdSimplex ℝ ι := by
  convert uniform_mem_openSimplex (ι := ι) using 1
  ext i; exact StdSimplex.weights_barycenter_apply i

end

/-- `TauCeti.openStdSimplex ℝ ι` is nonempty if and only if `ι` is nonempty. -/
theorem openSimplex_nonempty_iff {ι : Type*} [Finite ι] :
    (TauCeti.openStdSimplex ℝ ι).Nonempty ↔ Nonempty ι := by
  have := Fintype.ofFinite ι
  exact ⟨fun ⟨_, hπ⟩ ↦ nonempty_of_mem_openSimplex hπ, fun _ ↦ ⟨_, uniform_mem_openSimplex⟩⟩

section

variable {ι : Type*} [Fintype ι]

private noncomputable def boundaryRay [DecidableEq ι] (i₀ : ι) (t : ℝ) (j : ι) : ℝ :=
  if j = i₀ then t else (1 - t) / ((Fintype.card ι : ℝ) - 1)

private lemma boundaryRay_mem_openSimplex [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    boundaryRay i₀ t ∈ TauCeti.openStdSimplex ℝ ι := by
  have hm1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr ⟨fun j ↦ ?_, ?_⟩
  · simp only [boundaryRay]
    split_ifs
    · exact ht0
    · exact div_pos (sub_pos.mpr ht1) hm1
  · rw [← Finset.add_sum_erase Finset.univ (boundaryRay i₀ t) (Finset.mem_univ i₀)]
    have hi₀ : boundaryRay i₀ t i₀ = t := by simp [boundaryRay]
    have hrest :
        ∑ j ∈ Finset.univ.erase i₀, boundaryRay i₀ t j =
          ((Fintype.card ι : ℝ) - 1) * ((1 - t) / ((Fintype.card ι : ℝ) - 1)) := by
      have hconst : ∀ j ∈ Finset.univ.erase i₀,
          boundaryRay i₀ t j = (1 - t) / ((Fintype.card ι : ℝ) - 1) := by
        intro j hj
        simp [boundaryRay, (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hi₀, hrest, mul_div_cancel₀ _ hm1.ne']
    ring

private lemma boundaryRay_inv_mem_openSimplex [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) (n : ℕ) : boundaryRay i₀ (n + 2 : ℝ)⁻¹ ∈ TauCeti.openStdSimplex ℝ ι :=
  boundaryRay_mem_openSimplex hcard i₀ (inv_pos.mpr (by positivity))
    (inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n by positivity]))

end

private lemma tendsto_inv_add_two :
    Filter.Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 2
    tendsto_natCast_atTop_atTop)

/-- On any nontrivial finite type, `TauCeti.openStdSimplex ℝ ι` is not closed in `ι → ℝ`. -/
theorem not_isClosed_openSimplex {ι : Type*} [Finite ι] [Nontrivial ι] :
    ¬ IsClosed (TauCeti.openStdSimplex ℝ ι) := by
  have := Fintype.ofFinite ι
  classical
  intro hclosed
  have hcard : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let seq : ℕ → ι → ℝ := fun n ↦ boundaryRay i₀ (n + 2 : ℝ)⁻¹
  let lim : ι → ℝ := boundaryRay i₀ 0
  have htend : Filter.Tendsto seq Filter.atTop (nhds lim) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hj : j = i₀
    · simpa only [seq, lim, boundaryRay, hj, ↓reduceIte] using tendsto_inv_add_two
    · simpa only [seq, lim, boundaryRay, hj, ↓reduceIte] using
        (tendsto_const_nhds.sub tendsto_inv_add_two).div_const _
  have hlim_mem : lim ∈ TauCeti.openStdSimplex ℝ ι := hclosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall (boundaryRay_inv_mem_openSimplex hcard i₀))
  have hi₀_pos : 0 < lim i₀ := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hlim_mem).1 i₀
  simp [lim, boundaryRay] at hi₀_pos

/-- The truncated probability simplex `{π ∈ TauCeti.openStdSimplex ℝ ι | ∀ i, ε ≤ π i}` bounded
away from the relative boundary by coordinate threshold `ε`. -/
def truncatedSimplex (ι : Type*) [Fintype ι] (ε : ℝ) : Set (ι → ℝ) :=
  {π ∈ TauCeti.openStdSimplex ℝ ι | ∀ i, ε ≤ π i}

/-- Definitional expansion of `Convexity.truncatedSimplex`. -/
lemma truncatedSimplex_def (ι : Type*) [Fintype ι] (ε : ℝ) :
    truncatedSimplex ι ε = {π ∈ TauCeti.openStdSimplex ℝ ι | ∀ i, ε ≤ π i} := rfl

/-- Every truncated simplex is contained in `TauCeti.openStdSimplex ℝ`. -/
theorem truncatedSimplex_subset_openSimplex (ι : Type*) [Fintype ι] (ε : ℝ) :
    truncatedSimplex ι ε ⊆ TauCeti.openStdSimplex ℝ ι := fun _ h ↦ h.1

/-- `Convexity.truncatedSimplex ι ε` is convex for every `ε : ℝ`. -/
theorem convex_truncatedSimplex (ι : Type*) [Fintype ι] (ε : ℝ) :
    Convex ℝ (truncatedSimplex ι ε) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  refine ⟨convex_openSimplex ι h₁.1 h₂.1 ha hb hab, fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
    _ ≤ a * π₁ i + b * π₂ i :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁.2 i) ha)
          (mul_le_mul_of_nonneg_left (h₂.2 i) hb)

section

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `Convexity.truncatedSimplex`. -/
@[simp, grind =]
lemma mem_truncatedSimplex_iff {ε : ℝ} {π : ι → ℝ} :
    π ∈ truncatedSimplex ι ε ↔ π ∈ TauCeti.openStdSimplex ℝ ι ∧ ∀ i, ε ≤ π i := Iff.rfl

/-- `Convexity.truncatedSimplex` is antitone in the threshold `ε`. -/
theorem truncatedSimplex_anti {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    truncatedSimplex ι ε₂ ⊆ truncatedSimplex ι ε₁ := fun _ hπ ↦ ⟨hπ.1, fun i ↦ h.trans (hπ.2 i)⟩

/-- When `ε ≤ 0`, `Convexity.truncatedSimplex ι ε` coincides with `TauCeti.openStdSimplex ℝ ι`. -/
theorem truncatedSimplex_eq_openSimplex_of_nonpos {ε : ℝ} (hε : ε ≤ 0) :
    truncatedSimplex ι ε = TauCeti.openStdSimplex ℝ ι := by
  ext π; simp only [mem_truncatedSimplex_iff, and_iff_left_iff_imp]
  exact fun hπ i ↦ hε.trans ((TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).1 i).le

/-- On a nonempty finite type, `Convexity.truncatedSimplex ι ε` is empty whenever
`(Fintype.card ι : ℝ)⁻¹ < ε`. -/
theorem truncatedSimplex_eq_empty_of_lt [Nonempty ι] {ε : ℝ}
    (hε : (Fintype.card ι : ℝ)⁻¹ < ε) : truncatedSimplex ι ε = ∅ := by
  ext π; simp only [mem_truncatedSimplex_iff, mem_empty_iff_false, iff_false, not_and]
  intro hπ hge
  have hsum_ge : (Fintype.card ι : ℝ) * ε ≤ ∑ i : ι, π i := by
    calc (Fintype.card ι : ℝ) * ε = ∑ _i : ι, ε := by simp
      _ ≤ ∑ i : ι, π i := Finset.sum_le_sum fun i _ ↦ hge i
  rw [(TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).2] at hsum_ge
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : 1 < (Fintype.card ι : ℝ) * ε := by
    calc 1 = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ := (mul_inv_cancel₀ hcard.ne').symm
      _ < (Fintype.card ι : ℝ) * ε := mul_lt_mul_of_pos_left hε hcard
  linarith

/-- For `0 < ε`, `Convexity.truncatedSimplex ι ε` equals the intersection of closed coordinate
half-spaces `{π | ε ≤ π i}` with the affine hyperplane `{π | ∑ i, π i = 1}`. -/
theorem truncatedSimplex_eq_inter_of_pos {ε : ℝ} (hε : 0 < ε) :
    truncatedSimplex ι ε = (⋂ i : ι, {π : ι → ℝ | ε ≤ π i}) ∩ {π | ∑ i, π i = 1} := by
  ext π
  simp only [mem_truncatedSimplex_iff, TauCeti.mem_openStdSimplex_iff_sum_eq_one, mem_inter_iff,
    mem_iInter, mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hsum⟩, hge⟩ ↦ ⟨hge, hsum⟩,
    fun ⟨hge, hsum⟩ ↦ ⟨⟨fun i ↦ hε.trans_le (hge i), hsum⟩, hge⟩⟩

/-- For `0 < ε`, `Convexity.truncatedSimplex ι ε` is closed in `ι → ℝ`. -/
theorem isClosed_truncatedSimplex {ε : ℝ} (hε : 0 < ε) : IsClosed (truncatedSimplex ι ε) := by
  rw [truncatedSimplex_eq_inter_of_pos hε]
  refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
  exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
    continuous_const

/-- For `0 < ε`, `Convexity.truncatedSimplex ι ε` is compact in `ι → ℝ`. -/
theorem isCompact_truncatedSimplex {ε : ℝ} (hε : 0 < ε) : IsCompact (truncatedSimplex ι ε) := by
  have hcomp : IsCompact (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  exact hcomp.of_isClosed_subset (isClosed_truncatedSimplex hε)
    ((truncatedSimplex_subset_openSimplex ι ε).trans TauCeti.openStdSimplex_subset)

/-- On a nonempty finite type, the uniform barycenter belongs to `Convexity.truncatedSimplex ι ε`
if and only if `ε ≤ (Fintype.card ι : ℝ)⁻¹`. -/
theorem uniform_mem_truncatedSimplex_iff [Nonempty ι] {ε : ℝ} :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ truncatedSimplex ι ε ↔ ε ≤ (Fintype.card ι : ℝ)⁻¹ :=
  ⟨fun h ↦ h.2 (Classical.arbitrary ι),
    fun h ↦ mem_truncatedSimplex_iff.mpr ⟨uniform_mem_openSimplex, fun _ ↦ h⟩⟩

/-- On a nonempty finite type, the uniform barycenter belongs to `Convexity.truncatedSimplex ι ε`
whenever `ε ≤ (Fintype.card ι : ℝ)⁻¹`. -/
theorem uniform_mem_truncatedSimplex [Nonempty ι] {ε : ℝ} (hε : ε ≤ (Fintype.card ι : ℝ)⁻¹) :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ truncatedSimplex ι ε :=
  uniform_mem_truncatedSimplex_iff.mpr hε

/-- On a nontrivial finite type, `Convexity.truncatedSimplex ι ε` fails to be closed whenever
`ε ≤ 0`, showing that `0 < ε` in `Convexity.isClosed_truncatedSimplex` is sharp. -/
theorem not_isClosed_truncatedSimplex_of_nonpos [Nontrivial ι] {ε : ℝ} (hε : ε ≤ 0) :
    ¬ IsClosed (truncatedSimplex ι ε) := by
  rw [truncatedSimplex_eq_openSimplex_of_nonpos hε]; exact not_isClosed_openSimplex

end

end OpenSimplex

/-! ### 2. Zero-Sum Hyperplane and Dimension -/

section ZeroSumHyperplane

/-- The zero-sum hyperplane `{s : ι → ℝ | ∑ i, s i = 0}` as an `ℝ`-submodule of `ι → ℝ`,
defined transparently as the canonical `TauCeti.singleParityCheckCode ℝ ι`. -/
abbrev zeroSumHyperplane (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) :=
  TauCeti.singleParityCheckCode ℝ ι

/-- Carrier characterization of `Convexity.zeroSumHyperplane`. -/
lemma zeroSumHyperplane_def (ι : Type*) [Fintype ι] :
    (zeroSumHyperplane ι : Set (ι → ℝ)) = {s | ∑ i, s i = 0} := by
  ext s; exact TauCeti.mem_singleParityCheckCode ℝ ι

/-- `Convexity.zeroSumHyperplane ι` is the kernel of the coordinate sum linear map
`∑ i, LinearMap.proj i`. -/
theorem zeroSumHyperplane_eq_ker (ι : Type*) [Fintype ι] :
    zeroSumHyperplane ι = LinearMap.ker (∑ i : ι, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)) := by
  ext s
  simp only [TauCeti.mem_singleParityCheckCode, LinearMap.mem_ker, LinearMap.sum_apply,
    LinearMap.proj_apply]

/-- `Convexity.zeroSumHyperplane ι` is closed as a subset of `ι → ℝ`. -/
theorem isClosed_zeroSumHyperplane (ι : Type*) [Fintype ι] :
    IsClosed (zeroSumHyperplane ι : Set (ι → ℝ)) := by
  rw [zeroSumHyperplane_def]
  exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
    continuous_const

section

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `Convexity.zeroSumHyperplane`. -/
lemma mem_zeroSumHyperplane {s : ι → ℝ} : s ∈ zeroSumHyperplane ι ↔ ∑ i, s i = 0 :=
  TauCeti.mem_singleParityCheckCode ℝ ι

/-- On a nonempty finite type `ι`, `Convexity.zeroSumHyperplane ι` has `ℝ`-rank
`Fintype.card ι - 1`. -/
theorem finrank_zeroSumHyperplane [Nonempty ι] :
    Module.finrank ℝ (zeroSumHyperplane ι) = Fintype.card ι - 1 :=
  TauCeti.finrank_singleParityCheckCode ℝ ι

end

/-- Continuous linear centering projection `x ↦ x - (∑ j, x j) / |ι|` from `ι → ℝ` onto
`Convexity.zeroSumHyperplane ι`. -/
noncomputable def zeroSumProj (ι : Type*) [Fintype ι] [Nonempty ι] :
    (ι → ℝ) →L[ℝ] zeroSumHyperplane ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨fun i ↦ x i - (∑ j, x j) / Fintype.card ι, by
        have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [mem_zeroSumHyperplane]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard, sub_self]⟩
      map_add' := fun x y ↦ by
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }

section

variable {ι : Type*} [Fintype ι]

/-- Pointwise coordinate formula for `Convexity.zeroSumProj`. -/
@[simp, grind =]
lemma zeroSumProj_apply [Nonempty ι] (x : ι → ℝ) (i : ι) :
    ((zeroSumProj ι x : zeroSumHyperplane ι) : ι → ℝ) i =
      x i - (∑ j, x j) / Fintype.card ι := rfl

/-- `Convexity.zeroSumProj` fixes elements of `Convexity.zeroSumHyperplane ι`. -/
@[simp]
lemma zeroSumProj_of_mem [Nonempty ι] {s : ι → ℝ} (hs : s ∈ zeroSumHyperplane ι) :
    (zeroSumProj ι s : zeroSumHyperplane ι) = ⟨s, hs⟩ := by
  ext i
  rw [zeroSumProj_apply, mem_zeroSumHyperplane.mp hs, zero_div, sub_zero]

end

end ZeroSumHyperplane

/-! ### 3. Centered Log-Ratio Map, Algebraic Properties, and Softmax Duality -/

section CenteredLogRatio

variable {ι : Type*} [Fintype ι]

/-- The centered log-ratio (CLR) transformation `centeredLogRatio π i =
Real.log (π i) - (∑ j, Real.log (π j)) / Fintype.card ι`. -/
noncomputable def centeredLogRatio (π : ι → ℝ) (i : ι) : ℝ :=
  Real.log (π i) - (∑ j, Real.log (π j)) / Fintype.card ι

/-- Function-level definitional expansion of `Convexity.centeredLogRatio`. -/
lemma centeredLogRatio_def (π : ι → ℝ) :
    centeredLogRatio π = fun i ↦ Real.log (π i) - (∑ j, Real.log (π j)) / Fintype.card ι := rfl

/-- Pointwise evaluation formula for `Convexity.centeredLogRatio`. -/
@[simp, grind =]
lemma centeredLogRatio_apply (π : ι → ℝ) (i : ι) :
    centeredLogRatio π i = Real.log (π i) - (∑ j, Real.log (π j)) / Fintype.card ι := rfl

/-- For any nonempty finite index type `ι`, the coordinates of `centeredLogRatio π` sum to `0`. -/
theorem sum_centeredLogRatio [Nonempty ι] (π : ι → ℝ) : ∑ i, centeredLogRatio π i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredLogRatio_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hcard, sub_self]

/-- For any nonempty finite index type `ι`, `centeredLogRatio π` lies in
`Convexity.zeroSumHyperplane ι`. -/
theorem centeredLogRatio_mem_zeroSumHyperplane [Nonempty ι] (π : ι → ℝ) :
    centeredLogRatio π ∈ zeroSumHyperplane ι :=
  mem_zeroSumHyperplane.mpr (sum_centeredLogRatio π)

/-- On a nonempty finite type, `Convexity.centeredLogRatio` maps every constant function to `0`. -/
theorem centeredLogRatio_const [Nonempty ι] (c : ℝ) : centeredLogRatio (fun _ : ι ↦ c) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i; simp [centeredLogRatio_apply, mul_div_cancel_left₀ _ hcard]

/-- On a nonempty finite type, `Convexity.centeredLogRatio` maps the uniform barycenter
`fun _ ↦ (Fintype.card ι : ℝ)⁻¹` to `0`. -/
theorem centeredLogRatio_uniform [Nonempty ι] :
    centeredLogRatio (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = 0 := centeredLogRatio_const _

/-- On a nonempty finite type, `Convexity.centeredLogRatio` maps `Convexity.StdSimplex.barycenter`
to `0`. -/
theorem centeredLogRatio_barycenter [Nonempty ι] :
    centeredLogRatio (StdSimplex.barycenter : StdSimplex ℝ ι).weights = 0 := by
  convert centeredLogRatio_uniform (ι := ι) using 2
  ext i; exact StdSimplex.weights_barycenter_apply i

/-- Positive scale invariance of `Convexity.centeredLogRatio` on strictly positive vectors:
for `0 < c` and `∀ i, 0 < π i`, `centeredLogRatio (c • π) = centeredLogRatio π`. -/
theorem centeredLogRatio_smul {c : ℝ} (hc : 0 < c) {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    centeredLogRatio (c • π) = centeredLogRatio π := by
  ext i
  have : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog (j : ι) : Real.log ((c • π) j) = Real.log c + Real.log (π j) := by
    rw [Pi.smul_apply, smul_eq_mul, Real.log_mul hc.ne' (hπ j).ne']
  simp only [centeredLogRatio_apply, hlog, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hcard]
  ring

/-- A strictly positive vector `π` on a nonempty finite type has `centeredLogRatio π = 0` if and
only if `π` is constant. -/
theorem centeredLogRatio_eq_zero_iff [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    centeredLogRatio π = 0 ↔ ∃ c : ℝ, π = fun _ ↦ c := by
  constructor
  · intro h
    refine ⟨Real.exp ((∑ j, Real.log (π j)) / Fintype.card ι), funext fun i ↦ ?_⟩
    have hi := congr_fun h i
    rw [centeredLogRatio_apply, Pi.zero_apply, sub_eq_zero] at hi
    rw [← hi, Real.exp_log (hπ i)]
  · rintro ⟨c, rfl⟩; exact centeredLogRatio_const c

/-- A point `π ∈ TauCeti.openStdSimplex ℝ ι` has `centeredLogRatio π = 0` if and only if it is the
uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`. -/
theorem centeredLogRatio_eq_zero_iff_eq_uniform [Nonempty ι] {π : ι → ℝ}
    (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) :
    centeredLogRatio π = 0 ↔ π = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
  rw [centeredLogRatio_eq_zero_iff (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).1]
  constructor
  · rintro ⟨c, rfl⟩
    have hsum := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    simp [eq_inv_of_mul_eq_one_right hsum]
  · exact fun h ↦ ⟨(Fintype.card ι : ℝ)⁻¹, h⟩

/-- Two strictly positive vectors have the same centered log-ratio image if and only if they
differ by a positive scalar multiple. -/
theorem centeredLogRatio_eq_centeredLogRatio_iff {π₁ π₂ : ι → ℝ}
    (h₁ : ∀ i, 0 < π₁ i) (h₂ : ∀ i, 0 < π₂ i) :
    centeredLogRatio π₁ = centeredLogRatio π₂ ↔ ∃ c : ℝ, 0 < c ∧ π₁ = c • π₂ := by
  constructor
  · intro h
    let m₁ := (∑ j, Real.log (π₁ j)) / Fintype.card ι
    let m₂ := (∑ j, Real.log (π₂ j)) / Fintype.card ι
    refine ⟨Real.exp (m₁ - m₂), Real.exp_pos _, funext fun i ↦ ?_⟩
    have hi := congr_fun h i
    simp only [centeredLogRatio_apply] at hi
    have hlog_eq : Real.log (π₁ i) = (m₁ - m₂) + Real.log (π₂ i) := by dsimp [m₁, m₂]; linarith
    rw [Pi.smul_apply, smul_eq_mul, ← Real.exp_log (h₁ i), ← Real.exp_log (h₂ i), hlog_eq,
      Real.exp_add]
  · rintro ⟨c, hc, rfl⟩; exact centeredLogRatio_smul hc h₂

/-- General softmax inversion identity: for any strictly positive vector `π : ι → ℝ`,
`Finset.univ.softmax (centeredLogRatio π) i = π i / ∑ j, π j`. -/
theorem softmax_centeredLogRatio_apply {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (i : ι) :
    Finset.univ.softmax (centeredLogRatio π) i = π i / ∑ j, π j := by
  have hshift :
      centeredLogRatio π =
        fun j ↦ Real.log (π j) + (-((∑ k, Real.log (π k)) / Fintype.card ι)) := by
    ext j; rw [centeredLogRatio_apply, sub_eq_add_neg]
  rw [hshift, Finset.softmax_add_const Finset.univ (fun j ↦ Real.log (π j)) _,
    Finset.softmax_apply]
  simp only [Real.exp_log (hπ _)]

/-- Function-level softmax inversion identity on strictly positive vectors. -/
theorem softmax_centeredLogRatio {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    Finset.univ.softmax (centeredLogRatio π) = fun i ↦ π i / ∑ j, π j :=
  funext (softmax_centeredLogRatio_apply hπ)

/-- On `TauCeti.openStdSimplex ℝ ι`, `Finset.univ.softmax` is an exact left inverse to
`Convexity.centeredLogRatio`. -/
@[simp]
theorem softmax_centeredLogRatio_of_mem_openSimplex {π : ι → ℝ}
    (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) :
    Finset.univ.softmax (centeredLogRatio π) = π := by
  ext i
  rw [softmax_centeredLogRatio_apply (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).1 i,
    (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).2, div_one]

/-- General CLR inversion identity for `Finset.univ.softmax`: on a nonempty finite type,
`centeredLogRatio (Finset.univ.softmax s) i = s i - (∑ j, s j) / Fintype.card ι`. -/
theorem centeredLogRatio_softmax_apply [Nonempty ι] (s : ι → ℝ) (i : ι) :
    centeredLogRatio (Finset.univ.softmax s) i = s i - (∑ j, s j) / Fintype.card ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog (j : ι) : Real.log (Finset.univ.softmax s j) = s j - Finset.univ.logSumExp s :=
    Finset.log_softmax Finset.univ_nonempty s j
  simp only [centeredLogRatio_apply, hlog, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hcard]
  ring

/-- On `Convexity.zeroSumHyperplane ι`, `Convexity.centeredLogRatio` is an exact left inverse to
`Finset.univ.softmax`. -/
@[simp]
theorem centeredLogRatio_softmax_of_mem_zeroSumHyperplane [Nonempty ι] {s : ι → ℝ}
    (hs : s ∈ zeroSumHyperplane ι) : centeredLogRatio (Finset.univ.softmax s) = s := by
  ext i; rw [centeredLogRatio_softmax_apply s i, mem_zeroSumHyperplane.mp hs, zero_div, sub_zero]

/-- `Convexity.centeredLogRatio` is injective on `TauCeti.openStdSimplex ℝ ι`. -/
theorem centeredLogRatio_injOn_openSimplex :
    Set.InjOn centeredLogRatio (TauCeti.openStdSimplex ℝ ι) := by
  intro π₁ h₁ π₂ h₂ heq
  rw [← softmax_centeredLogRatio_of_mem_openSimplex h₁,
    ← softmax_centeredLogRatio_of_mem_openSimplex h₂, heq]

/-- On a nonempty finite type, the image of `TauCeti.openStdSimplex ℝ ι` under
`Convexity.centeredLogRatio` equals `Convexity.zeroSumHyperplane ι`. -/
theorem centeredLogRatio_image_openSimplex [Nonempty ι] :
    centeredLogRatio '' TauCeti.openStdSimplex ℝ ι = (zeroSumHyperplane ι : Set (ι → ℝ)) := by
  ext s
  refine ⟨?_, fun hs ↦ ⟨Finset.univ.softmax s, softmax_mem_openSimplex s,
    centeredLogRatio_softmax_of_mem_zeroSumHyperplane hs⟩⟩
  rintro ⟨π, _, rfl⟩; exact centeredLogRatio_mem_zeroSumHyperplane π

end CenteredLogRatio

/-! ### 4. Equivalence and Homeomorphism Between the Open Simplex and Hyperplane -/

section EquivAndHomeomorph

variable {ι : Type*} [Fintype ι]

/-- Continuity of `Convexity.centeredLogRatio` restricted to `TauCeti.openStdSimplex ℝ ι`. -/
theorem continuous_centeredLogRatio_openSimplex :
    Continuous (fun π : TauCeti.openStdSimplex ℝ ι ↦ centeredLogRatio π.val) := by
  rw [continuous_pi_iff]
  intro i
  have hlog : ∀ j : ι, Continuous (fun π : TauCeti.openStdSimplex ℝ ι ↦ Real.log (π.val j)) :=
    fun j ↦ ((continuous_apply j).comp continuous_subtypeVal).log fun π ↦
      ((TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp π.property).1 j).ne'
  simp only [centeredLogRatio_apply]
  exact (hlog i).sub ((continuous_finsetSum Finset.univ fun j _ ↦ hlog j).div_const _)

/-- Global continuity of `Finset.univ.softmax : (ι → ℝ) → (ι → ℝ)` on any nonempty finite index
type `ι`. -/
theorem continuous_softmax [Nonempty ι] :
    Continuous (Finset.univ.softmax : (ι → ℝ) → (ι → ℝ)) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Finset.softmax_apply]
  refine Continuous.div (Real.continuous_exp.comp (continuous_apply i))
    (continuous_finsetSum Finset.univ fun j _ ↦ Real.continuous_exp.comp (continuous_apply j))
    fun s ↦ (Finset.univ.sum_exp_pos Finset.univ_nonempty s).ne'

variable (ι) [Nonempty ι]

/-- Explicit bijection between `TauCeti.openStdSimplex ℝ ι` and `Convexity.zeroSumHyperplane ι`
witnessed by `Convexity.centeredLogRatio` and `Finset.univ.softmax`. -/
noncomputable def centeredLogRatioEquiv :
    TauCeti.openStdSimplex ℝ ι ≃ zeroSumHyperplane ι where
  toFun π := ⟨centeredLogRatio π.val, centeredLogRatio_mem_zeroSumHyperplane π.val⟩
  invFun s := ⟨Finset.univ.softmax s.val, softmax_mem_openSimplex s.val⟩
  left_inv π := Subtype.ext (softmax_centeredLogRatio_of_mem_openSimplex π.property)
  right_inv s := Subtype.ext (centeredLogRatio_softmax_of_mem_zeroSumHyperplane s.property)

/-- Definitional expansion of `Convexity.centeredLogRatioEquiv`. -/
lemma centeredLogRatioEquiv_def :
    centeredLogRatioEquiv ι =
      { toFun := fun π ↦ ⟨centeredLogRatio π.val, centeredLogRatio_mem_zeroSumHyperplane π.val⟩
        invFun := fun s ↦ ⟨Finset.univ.softmax s.val, softmax_mem_openSimplex s.val⟩
        left_inv := fun π ↦ Subtype.ext (softmax_centeredLogRatio_of_mem_openSimplex π.property)
        right_inv := fun s ↦
          Subtype.ext (centeredLogRatio_softmax_of_mem_zeroSumHyperplane s.property) } := rfl

/-- Forward evaluation of `Convexity.centeredLogRatioEquiv` on the underlying function. -/
@[simp, grind =]
lemma centeredLogRatioEquiv_apply (π : TauCeti.openStdSimplex ℝ ι) :
    ((centeredLogRatioEquiv ι π : zeroSumHyperplane ι) : ι → ℝ) = centeredLogRatio π.val := rfl

/-- Inverse evaluation of `Convexity.centeredLogRatioEquiv` on the underlying function. -/
@[simp, grind =]
lemma centeredLogRatioEquiv_symm_apply (s : zeroSumHyperplane ι) :
    (((centeredLogRatioEquiv ι).symm s : TauCeti.openStdSimplex ℝ ι) : ι → ℝ) =
      Finset.univ.softmax s.val := rfl

/-- Explicit homeomorphism between `TauCeti.openStdSimplex ℝ ι` and
`Convexity.zeroSumHyperplane ι` induced by `Convexity.centeredLogRatio` and
`Finset.univ.softmax`. -/
noncomputable def centeredLogRatioHomeomorph :
    TauCeti.openStdSimplex ℝ ι ≃ₜ zeroSumHyperplane ι where
  toEquiv := centeredLogRatioEquiv ι
  continuous_toFun := continuous_centeredLogRatio_openSimplex.subtype_mk _
  continuous_invFun := (continuous_softmax.comp continuous_subtypeVal).subtype_mk _

/-- The underlying equivalence of `Convexity.centeredLogRatioHomeomorph` is
`Convexity.centeredLogRatioEquiv`. -/
lemma centeredLogRatioHomeomorph_toEquiv :
    (centeredLogRatioHomeomorph ι).toEquiv = centeredLogRatioEquiv ι := rfl

/-- Forward evaluation of `Convexity.centeredLogRatioHomeomorph` on the underlying function. -/
@[simp, grind =]
lemma centeredLogRatioHomeomorph_apply (π : TauCeti.openStdSimplex ℝ ι) :
    ((centeredLogRatioHomeomorph ι π : zeroSumHyperplane ι) : ι → ℝ) = centeredLogRatio π.val := rfl

/-- Inverse evaluation of `Convexity.centeredLogRatioHomeomorph` on the underlying function. -/
@[simp, grind =]
lemma centeredLogRatioHomeomorph_symm_apply (s : zeroSumHyperplane ι) :
    (((centeredLogRatioHomeomorph ι).symm s : TauCeti.openStdSimplex ℝ ι) : ι → ℝ) =
      Finset.univ.softmax s.val := rfl

end EquivAndHomeomorph

/-! ### 4b. Smoothness, Fréchet Derivatives, and the CLR–Softmax Diffeomorphism -/

section SmoothAndDiffeomorph

section

variable {ι : Type*} [Fintype ι]

/-- At any point `π : ι → ℝ` with nonvanishing coordinates, `Convexity.centeredLogRatio` is `C^n`
for every regularity `n : ℕ∞ω` (in particular `C^∞` and real analytic `ω`). -/
theorem contDiffAt_centeredLogRatio {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (centeredLogRatio (ι := ι)) π := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hlog : ∀ j : ι, ContDiffAt ℝ n (fun x : ι → ℝ ↦ Real.log (x j)) π := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff.contDiffAt.log (hπ j)
  exact (hlog i).sub ((ContDiffAt.sum fun j _ ↦ hlog j).div_const _)

/-- `Convexity.centeredLogRatio` is `C^n` on the positive orthant `{π : ι → ℝ | ∀ i, 0 < π i}`
for every regularity `n : ℕ∞ω`. -/
theorem contDiffOn_centeredLogRatio (n : ℕ∞ω) :
    ContDiffOn ℝ n (centeredLogRatio (ι := ι)) {π : ι → ℝ | ∀ i, 0 < π i} :=
  fun _ hπ ↦ (contDiffAt_centeredLogRatio (fun i ↦ (hπ i).ne') n).contDiffWithinAt

/-- `Convexity.centeredLogRatio` is `C^n` on `TauCeti.openStdSimplex ℝ ι` for every regularity
`n : ℕ∞ω`. -/
theorem contDiffOn_centeredLogRatio_openSimplex (n : ℕ∞ω) :
    ContDiffOn ℝ n (centeredLogRatio (ι := ι)) (TauCeti.openStdSimplex ℝ ι) :=
  (contDiffOn_centeredLogRatio n).mono fun _ hπ ↦
    (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).1

/-- Global `C^n` regularity of `Finset.univ.softmax : (ι → ℝ) → (ι → ℝ)` on any nonempty finite
index type `ι`, for every regularity `n : ℕ∞ω`. -/
theorem contDiff_softmax [Nonempty ι] (n : ℕ∞ω) :
    ContDiff ℝ n (Finset.univ.softmax : (ι → ℝ) → (ι → ℝ)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hexp : ∀ j : ι, ContDiff ℝ n (fun s : ι → ℝ ↦ Real.exp (s j)) := fun j ↦
    Real.contDiff_exp.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff
  simp only [Finset.softmax_apply]
  exact (hexp i).div (ContDiff.sum fun j _ ↦ hexp j)
    fun s ↦ (Finset.univ.sum_exp_pos Finset.univ_nonempty s).ne'

/-- Explicit Fréchet differential of `Convexity.centeredLogRatio` at `π : ι → ℝ`:
`v ↦ (v i / π i - (∑ j, v j / π j) / |ι|)_i`. -/
noncomputable def centeredLogRatioDerivCLM (π : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ v i / π i - (∑ j, v j / π j) / Fintype.card ι
      map_add' := fun u v ↦ by
        ext i
        simp only [Pi.add_apply, add_div, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc, ← Finset.mul_sum]
        ring }

/-- Pointwise evaluation formula for `Convexity.centeredLogRatioDerivCLM`. -/
@[simp, grind =]
lemma centeredLogRatioDerivCLM_apply (π v : ι → ℝ) (i : ι) :
    centeredLogRatioDerivCLM π v i = v i / π i - (∑ j, v j / π j) / Fintype.card ι := rfl

/-- Exact Fréchet derivative of `Convexity.centeredLogRatio` at any point `π` with nonvanishing
coordinates. -/
theorem hasFDerivAt_centeredLogRatio {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) :
    HasFDerivAt (centeredLogRatio (ι := ι)) (centeredLogRatioDerivCLM π) π := by
  rw [hasFDerivAt_pi']
  intro i
  have hlog (j : ι) :
      HasFDerivAt (fun x : ι → ℝ ↦ Real.log (x j))
        ((π j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) π :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt).log (hπ j)
  have hsum : HasFDerivAt (fun x : ι → ℝ ↦ ∑ j : ι, Real.log (x j))
      (∑ j : ι, (π j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) π :=
    HasFDerivAt.fun_sum fun j _ ↦ hlog j
  have hmean : HasFDerivAt (fun x : ι → ℝ ↦ (∑ j : ι, Real.log (x j)) / Fintype.card ι)
      ((Fintype.card ι : ℝ)⁻¹ •
        ∑ j : ι, (π j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) π := by
    simpa only [div_eq_inv_mul] using hsum.const_mul (Fintype.card ι : ℝ)⁻¹
  have hcoord :
      HasFDerivAt (fun x : ι → ℝ ↦ centeredLogRatio x i)
        ((π i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i -
          (Fintype.card ι : ℝ)⁻¹ •
            ∑ j : ι, (π j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) π :=
    (hlog i).fun_sub hmean
  refine hcoord.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    centeredLogRatioDerivCLM_apply, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Explicit Fréchet differential of `Finset.univ.softmax` at `s : ι → ℝ`:
`w ↦ (p i * (w i - ∑ j, p j * w j))_i` where `p = Finset.univ.softmax s`. -/
noncomputable def softmaxDerivCLM (s : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w i ↦
        Finset.univ.softmax s i * (w i - ∑ j, Finset.univ.softmax s j * w j)
      map_add' := fun u v ↦ by
        ext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ j : ι, Finset.univ.softmax s j * (c * w j)) =
            c * ∑ j : ι, Finset.univ.softmax s j * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]
        ring }

/-- Pointwise evaluation formula for `Convexity.softmaxDerivCLM`. -/
@[simp, grind =]
lemma softmaxDerivCLM_apply (s w : ι → ℝ) (i : ι) :
    softmaxDerivCLM s w i =
      Finset.univ.softmax s i * (w i - ∑ j, Finset.univ.softmax s j * w j) := rfl

/-- Exact Fréchet derivative of `Finset.univ.softmax` at every `s : ι → ℝ` (`[Nonempty ι]`). -/
theorem hasFDerivAt_softmax [Nonempty ι] (s : ι → ℝ) :
    HasFDerivAt (Finset.univ.softmax : (ι → ℝ) → (ι → ℝ)) (softmaxDerivCLM s) s := by
  rw [hasFDerivAt_pi']
  intro i
  have hZpos : 0 < ∑ j : ι, Real.exp (s j) := Finset.univ.sum_exp_pos Finset.univ_nonempty s
  have hZne : (∑ j : ι, Real.exp (s j)) ≠ 0 := hZpos.ne'
  have hexp (j : ι) :
      HasFDerivAt (fun x : ι → ℝ ↦ Real.exp (x j))
        (Real.exp (s j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt).exp
  have hsum : HasFDerivAt (fun x : ι → ℝ ↦ ∑ j : ι, Real.exp (x j))
      (∑ j : ι, Real.exp (s j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) s :=
    HasFDerivAt.fun_sum fun j _ ↦ hexp j
  have hprod := (hexp i).fun_mul ((hasFDerivAt_inv hZne).comp s hsum)
  have hEq : (fun x : ι → ℝ ↦ Finset.univ.softmax x i) =
      fun x : ι → ℝ ↦ Real.exp (x i) * (∑ j : ι, Real.exp (x j))⁻¹ := by
    ext x
    rw [Finset.softmax_apply, div_eq_mul_inv]
  rw [hEq]
  refine hprod.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, softmaxDerivCLM_apply,
    FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.softmax_apply]
  have hfac :
      (∑ j : ι, Real.exp (s j) / (∑ k : ι, Real.exp (s k)) * w j) =
        (∑ j : ι, Real.exp (s j) * w j) / (∑ k : ι, Real.exp (s k)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac]
  field_simp [hZne]
  ring

/-- Exact left-inverse identity between the Fréchet differentials of `centeredLogRatio` and
`Finset.univ.softmax` on tangent vectors in `Convexity.zeroSumHyperplane ι`. -/
theorem centeredLogRatioDerivCLM_comp_softmaxDerivCLM [Nonempty ι] (s : ι → ℝ) {w : ι → ℝ}
    (hw : w ∈ zeroSumHyperplane ι) :
    centeredLogRatioDerivCLM (Finset.univ.softmax s) (softmaxDerivCLM s w) = w := by
  ext i
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : ∀ j, Finset.univ.softmax s j ≠ 0 := fun j ↦
    (Finset.softmax_pos Finset.univ_nonempty s j).ne'
  simp only [centeredLogRatioDerivCLM_apply, softmaxDerivCLM_apply, mul_div_cancel_left₀ _ (hp _),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mem_zeroSumHyperplane.mp hw, zero_sub, neg_div, mul_div_cancel_left₀ _ hcard, sub_neg_eq_add,
    sub_add_cancel]

/-- Exact right-inverse identity between the Fréchet differentials of `Finset.univ.softmax` and
`centeredLogRatio` on tangent vectors in `Convexity.zeroSumHyperplane ι`. -/
theorem softmaxDerivCLM_comp_centeredLogRatioDerivCLM {π : ι → ℝ}
    (hπ : π ∈ TauCeti.openStdSimplex ℝ ι) {v : ι → ℝ} (hv : v ∈ zeroSumHyperplane ι) :
    softmaxDerivCLM (centeredLogRatio π) (centeredLogRatioDerivCLM π v) = v := by
  ext i
  have hp : ∀ j, π j ≠ 0 := fun j ↦
    ((TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).1 j).ne'
  have hsumπ : ∑ j : ι, π j = 1 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ).2
  have hsumv : ∑ j : ι, v j = 0 := mem_zeroSumHyperplane.mp hv
  simp only [softmaxDerivCLM_apply, softmax_centeredLogRatio_of_mem_openSimplex hπ,
    centeredLogRatioDerivCLM_apply, mul_sub, Finset.sum_sub_distrib, mul_div_cancel₀ _ (hp _),
    ← Finset.sum_mul, hsumv, hsumπ, one_mul, zero_sub, sub_neg_eq_add, sub_add_cancel]

end

/-- Open submanifold model of `TauCeti.openStdSimplex ℝ ι` inside the Banach space
`Convexity.zeroSumHyperplane ι`, obtained by translating `TauCeti.openStdSimplex ℝ ι` by the
uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`. -/
noncomputable def openSimplexOffset (ι : Type*) [Fintype ι] :
    TopologicalSpace.Opens (zeroSumHyperplane ι) where
  carrier := {v : zeroSumHyperplane ι | ∀ i, 0 < (Fintype.card ι : ℝ)⁻¹ + v.val i}
  is_open' := by
    have heq :
        {v : zeroSumHyperplane ι | ∀ i, 0 < (Fintype.card ι : ℝ)⁻¹ + v.val i} =
          ⋂ i : ι, {v : zeroSumHyperplane ι | 0 < (Fintype.card ι : ℝ)⁻¹ + v.val i} := by
      ext v; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_const.add ((continuous_apply i).comp
        continuous_subtypeVal))

/-- Membership characterization for `Convexity.openSimplexOffset`. -/
@[simp, grind =]
lemma mem_openSimplexOffset_iff {ι : Type*} [Fintype ι] {v : zeroSumHyperplane ι} :
    v ∈ openSimplexOffset ι ↔ ∀ i, 0 < (Fintype.card ι : ℝ)⁻¹ + v.val i := Iff.rfl

/-- Canonical homeomorphism identifying `Convexity.openSimplexOffset ι` with
`TauCeti.openStdSimplex ℝ ι` via translation by the uniform barycenter. -/
noncomputable def openSimplexOffsetHomeomorph (ι : Type*) [Fintype ι] [Nonempty ι] :
    openSimplexOffset ι ≃ₜ TauCeti.openStdSimplex ℝ ι where
  toFun v := ⟨fun i ↦ (Fintype.card ι : ℝ)⁻¹ + v.val.val i, by
    refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr ⟨v.property, ?_⟩
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard, mem_zeroSumHyperplane.mp v.val.property, add_zero]⟩
  invFun π := ⟨⟨fun i ↦ π.val i - (Fintype.card ι : ℝ)⁻¹, by
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mem_zeroSumHyperplane]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard, (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp π.property).2,
      sub_self]⟩, fun i ↦ by
    simpa only [add_sub_cancel] using
      (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp π.property).1 i⟩
  left_inv v := by ext i; simp
  right_inv π := by ext i; simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_const.add ((continuous_apply i).comp
      (continuous_subtypeVal.comp continuous_subtypeVal))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
    exact ((continuous_apply i).comp continuous_subtypeVal).sub continuous_const

/-- Pointwise evaluation of `Convexity.openSimplexOffsetHomeomorph`. -/
@[simp, grind =]
lemma openSimplexOffsetHomeomorph_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : openSimplexOffset ι) (i : ι) :
    ((openSimplexOffsetHomeomorph ι v : TauCeti.openStdSimplex ℝ ι) : ι → ℝ) i =
      (Fintype.card ι : ℝ)⁻¹ + v.val.val i := rfl

/-- Pointwise inverse evaluation of `Convexity.openSimplexOffsetHomeomorph`. -/
@[simp, grind =]
lemma openSimplexOffsetHomeomorph_symm_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (π : TauCeti.openStdSimplex ℝ ι) (i : ι) :
    (((openSimplexOffsetHomeomorph ι).symm π : openSimplexOffset ι).val : ι → ℝ) i =
      π.val i - (Fintype.card ι : ℝ)⁻¹ := rfl

/-- Explicit `C^n` diffeomorphism between the open probability simplex (realized as the open
submanifold `Convexity.openSimplexOffset ι` of `Convexity.zeroSumHyperplane ι`) and the zero-sum
hyperplane `Convexity.zeroSumHyperplane ι`, for every regularity `n : ℕ∞ω` (in particular `C^∞`
and real analytic `ω`). -/
noncomputable def centeredLogRatioDiffeomorph (ι : Type*) [Fintype ι] [Nonempty ι] (n : ℕ∞ω) :
    openSimplexOffset ι ≃ₘ^n⟮𝓘(ℝ, zeroSumHyperplane ι), 𝓘(ℝ, zeroSumHyperplane ι)⟯
      zeroSumHyperplane ι where
  toEquiv := (openSimplexOffsetHomeomorph ι).toEquiv.trans (centeredLogRatioEquiv ι)
  contMDiff_toFun := by
    intro v
    let g : zeroSumHyperplane ι → zeroSumHyperplane ι := fun u ↦
      zeroSumProj ι (fun i ↦ Real.log ((Fintype.card ι : ℝ)⁻¹ + u.val i))
    have hEq :
        ⇑((openSimplexOffsetHomeomorph ι).toEquiv.trans (centeredLogRatioEquiv ι)) =
          fun w : openSimplexOffset ι ↦ g w.val := by
      ext w i
      rfl
    rw [hEq, contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    have hlog :
        ContDiffAt ℝ n (fun u : zeroSumHyperplane ι ↦
          fun i ↦ Real.log ((Fintype.card ι : ℝ)⁻¹ + u.val i)) v.val := by
      refine contDiffAt_pi.mpr fun i ↦ ?_
      have hcoord : ContDiff ℝ n (fun u : zeroSumHyperplane ι ↦ (Fintype.card ι : ℝ)⁻¹ + u.val i) :=
        contDiff_const.add ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
          (zeroSumHyperplane ι).subtypeL.contDiff)
      exact hcoord.contDiffAt.log (v.property i).ne'
    exact (zeroSumProj ι).contDiff.contDiffAt.comp v.val hlog
  contMDiff_invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (openSimplexOffset ι)]
    have hEq :
        (Subtype.val ∘
          ((openSimplexOffsetHomeomorph ι).toEquiv.trans (centeredLogRatioEquiv ι)).symm) =
          fun s : zeroSumHyperplane ι ↦ zeroSumProj ι (Finset.univ.softmax s.val) := by
      ext s i
      change Finset.univ.softmax s.val i - (Fintype.card ι : ℝ)⁻¹ =
        Finset.univ.softmax s.val i - (∑ j, Finset.univ.softmax s.val j) / Fintype.card ι
      rw [Finset.sum_softmax Finset.univ_nonempty s.val, one_div]
    rw [hEq, contMDiff_iff_contDiff]
    exact (zeroSumProj ι).contDiff.comp
      ((contDiff_softmax n).comp (zeroSumHyperplane ι).subtypeL.contDiff)

/-- Forward evaluation of `Convexity.centeredLogRatioDiffeomorph` on the underlying function. -/
@[simp, grind =]
lemma centeredLogRatioDiffeomorph_apply {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ∞ω)
    (v : openSimplexOffset ι) :
    ((centeredLogRatioDiffeomorph ι n v : zeroSumHyperplane ι) : ι → ℝ) =
      centeredLogRatio (openSimplexOffsetHomeomorph ι v).val := rfl

/-- Inverse evaluation of `Convexity.centeredLogRatioDiffeomorph` on the underlying function. -/
@[simp, grind =]
lemma centeredLogRatioDiffeomorph_symm_apply {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ∞ω)
    (s : zeroSumHyperplane ι) :
    ((openSimplexOffsetHomeomorph ι ((centeredLogRatioDiffeomorph ι n).symm s) :
        TauCeti.openStdSimplex ℝ ι) : ι → ℝ) = Finset.univ.softmax s.val := by
  change (openSimplexOffsetHomeomorph ι ((openSimplexOffsetHomeomorph ι).symm
    ((centeredLogRatioEquiv ι).symm s))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Compatibility between `Convexity.centeredLogRatioDiffeomorph` and
`Convexity.centeredLogRatioHomeomorph`. -/
theorem centeredLogRatioDiffeomorph_eq_homeomorph {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ∞ω)
    (v : openSimplexOffset ι) :
    centeredLogRatioDiffeomorph ι n v =
      centeredLogRatioHomeomorph ι (openSimplexOffsetHomeomorph ι v) := rfl

end SmoothAndDiffeomorph

/-! ### 5. Uniform Bounds on Truncated Simplices and Boundary Blowup -/

section BoundsAndBlowup

variable {ι : Type*} [Fintype ι]

/-- Lower coordinate bound on `Convexity.truncatedSimplex ι ε` (`0 < ε`). -/
theorem log_le_centeredLogRatio_of_mem_truncatedSimplex {ε : ℝ} (hε : 0 < ε) {π : ι → ℝ}
    (hπ : π ∈ truncatedSimplex ι ε) (i : ι) : Real.log ε ≤ centeredLogRatio π i := by
  have : Nonempty ι := ⟨i⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_le_zero (j : ι) : Real.log (π j) ≤ 0 :=
    Real.log_nonpos ((TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ.1).1 j).le
      (apply_le_one_of_mem_openSimplex hπ.1 j)
  have hmean_nonpos : (∑ j : ι, Real.log (π j)) / Fintype.card ι ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun j _ ↦ hlog_le_zero j) hcard.le
  have hlog_ge : Real.log ε ≤ Real.log (π i) := Real.log_le_log hε (hπ.2 i)
  rw [centeredLogRatio_apply]; linarith

/-- Upper coordinate bound on `Convexity.truncatedSimplex ι ε` (`0 < ε`). -/
theorem centeredLogRatio_le_neg_log_of_mem_truncatedSimplex {ε : ℝ} (hε : 0 < ε) {π : ι → ℝ}
    (hπ : π ∈ truncatedSimplex ι ε) (i : ι) : centeredLogRatio π i ≤ -Real.log ε := by
  have : Nonempty ι := ⟨i⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_le_zero : Real.log (π i) ≤ 0 :=
    Real.log_nonpos ((TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp hπ.1).1 i).le
      (apply_le_one_of_mem_openSimplex hπ.1 i)
  have hsum_ge : (Fintype.card ι : ℝ) * Real.log ε ≤ ∑ j : ι, Real.log (π j) := by
    calc (Fintype.card ι : ℝ) * Real.log ε = ∑ _j : ι, Real.log ε := by simp
      _ ≤ ∑ j : ι, Real.log (π j) := Finset.sum_le_sum fun j _ ↦ Real.log_le_log hε (hπ.2 j)
  have hmean_ge : Real.log ε ≤ (∑ j : ι, Real.log (π j)) / Fintype.card ι := by
    rw [le_div_iff₀ hcard, mul_comm]; exact hsum_ge
  rw [centeredLogRatio_apply]; linarith

/-- Uniform coordinatewise `|·|` bound on `Convexity.truncatedSimplex ι ε` (`0 < ε`):
`|centeredLogRatio π i| ≤ -Real.log ε`. -/
theorem abs_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex {ε : ℝ} (hε : 0 < ε) {π : ι → ℝ}
    (hπ : π ∈ truncatedSimplex ι ε) (i : ι) : |centeredLogRatio π i| ≤ -Real.log ε :=
  abs_le.mpr ⟨by linarith [log_le_centeredLogRatio_of_mem_truncatedSimplex hε hπ i],
    centeredLogRatio_le_neg_log_of_mem_truncatedSimplex hε hπ i⟩

/-- Uniform coordinatewise `|·|` bound on `Convexity.truncatedSimplex ι ε` (`0 < ε`) written in
terms of `Real.log (1 / ε)`. -/
theorem abs_centeredLogRatio_le_log_one_div_of_mem_truncatedSimplex {ε : ℝ} (hε : 0 < ε)
    {π : ι → ℝ} (hπ : π ∈ truncatedSimplex ι ε) (i : ι) :
    |centeredLogRatio π i| ≤ Real.log (1 / ε) := by
  simpa only [one_div, Real.log_inv] using
    abs_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex hε hπ i

/-- Uniform `L^∞` bound on `Convexity.truncatedSimplex ι ε` (`0 < ε`):
`‖centeredLogRatio π‖ ≤ -Real.log ε` in `ι → ℝ`. -/
theorem norm_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex {ε : ℝ} (hε : 0 < ε)
    {π : ι → ℝ} (hπ : π ∈ truncatedSimplex ι ε) : ‖centeredLogRatio π‖ ≤ -Real.log ε := by
  have hnonneg : 0 ≤ -Real.log ε := by
    obtain ⟨i₀⟩ := nonempty_of_mem_openSimplex hπ.1
    exact neg_nonneg.mpr (Real.log_nonpos hε.le
      ((hπ.2 i₀).trans (apply_le_one_of_mem_openSimplex hπ.1 i₀)))
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro i
  simpa only [Real.norm_eq_abs] using
    abs_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex hε hπ i

/-- Uniform `L^∞` bound on `Convexity.truncatedSimplex ι ε` (`0 < ε`) written with
`Real.log (1 / ε)`. -/
theorem norm_centeredLogRatio_le_log_one_div_of_mem_truncatedSimplex {ε : ℝ} (hε : 0 < ε)
    {π : ι → ℝ} (hπ : π ∈ truncatedSimplex ι ε) :
    ‖centeredLogRatio π‖ ≤ Real.log (1 / ε) := by
  simpa only [one_div, Real.log_inv] using
    norm_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex hε hπ

/-- Quantitative boundary blowup inequality: when `2 ≤ Fintype.card ι`, `0 < c`, and all
coordinates `j ≠ i₀` of `π : ι → ℝ` satisfy `c ≤ π j`, the `i₀`-th CLR coordinate satisfies
`centeredLogRatio π i₀ ≤ (1 - (Fintype.card ι : ℝ)⁻¹) * Real.log (π i₀) -
((Fintype.card ι : ℝ) - 1) / Fintype.card ι * Real.log c`. -/
theorem centeredLogRatio_le_of_others_ge (hcard : 2 ≤ Fintype.card ι)
    {c : ℝ} (hc : 0 < c) {π : ι → ℝ} {i₀ : ι} (hother : ∀ j ≠ i₀, c ≤ π j) :
    centeredLogRatio π i₀ ≤
      (1 - (Fintype.card ι : ℝ)⁻¹) * Real.log (π i₀) -
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * Real.log c := by
  classical
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  have herase : ((Fintype.card ι : ℝ) - 1) * Real.log c ≤
      ∑ j ∈ Finset.univ.erase i₀, Real.log (π j) := by
    calc ((Fintype.card ι : ℝ) - 1) * Real.log c
        = ∑ _j ∈ Finset.univ.erase i₀, Real.log c := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
              nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, Real.log (π j) :=
            Finset.sum_le_sum fun j hj ↦ Real.log_le_log hc (hother j (Finset.mem_erase.mp hj).1)
  have hsum : Real.log (π i₀) + ((Fintype.card ι : ℝ) - 1) * Real.log c ≤
      ∑ j : ι, Real.log (π j) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Real.log (π j)) (Finset.mem_univ i₀)]
    exact add_le_add le_rfl herase
  have hdiv : (Real.log (π i₀) + ((Fintype.card ι : ℝ) - 1) * Real.log c) / Fintype.card ι ≤
      (∑ j : ι, Real.log (π j)) / Fintype.card ι := div_le_div_of_nonneg_right hsum hN.le
  rw [centeredLogRatio_apply]
  have hlin : Real.log (π i₀) -
        (Real.log (π i₀) + ((Fintype.card ι : ℝ) - 1) * Real.log c) / Fintype.card ι =
      (1 - (Fintype.card ι : ℝ)⁻¹) * Real.log (π i₀) -
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * Real.log c := by
    field_simp [hN.ne']; ring
  linarith

/-- Boundary divergence of `Convexity.centeredLogRatio`: when `2 ≤ Fintype.card ι`, for any
sequence `π : ℕ → ι → ℝ` in `TauCeti.openStdSimplex ℝ ι` whose `i₀`-th coordinate converges to `0`
while all other coordinates remain uniformly bounded below by `c > 0`,
`centeredLogRatio (π n) i₀ → -∞`. -/
theorem tendsto_centeredLogRatio_atBot (hcard : 2 ≤ Fintype.card ι) {i₀ : ι} {π : ℕ → ι → ℝ}
    (hπ : ∀ n, π n ∈ TauCeti.openStdSimplex ℝ ι)
    (hlim : Filter.Tendsto (fun n ↦ π n i₀) Filter.atTop (nhds 0))
    {c : ℝ} (hc : 0 < c) (hother : ∀ n, ∀ j ≠ i₀, c ≤ π n j) :
    Filter.Tendsto (fun n ↦ centeredLogRatio (π n) i₀) Filter.atTop Filter.atBot := by
  have hcoeff : 0 < 1 - (Fintype.card ι : ℝ)⁻¹ := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hnhdsGT : Filter.Tendsto (fun n ↦ π n i₀) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall fun n ↦
        (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp (hπ n)).1 i₀)
  have hlog : Filter.Tendsto (fun n ↦ Real.log (π n i₀)) Filter.atTop Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hnhdsGT
  have hbound : Filter.Tendsto (fun n ↦ (1 - (Fintype.card ι : ℝ)⁻¹) * Real.log (π n i₀) -
      ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * Real.log c) Filter.atTop Filter.atBot := by
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atBot_add_const_right _ _ (hlog.const_mul_atBot hcoeff)
  exact Filter.tendsto_atBot_mono
    (fun n ↦ centeredLogRatio_le_of_others_ge hcard hc (hother n)) hbound

/-- Explicit sequence witness in `TauCeti.openStdSimplex ℝ ι` approaching the `i₀`-th boundary
facet with all other coordinates bounded away from zero, along which
`centeredLogRatio (π n) i₀ → -∞`. -/
theorem exists_mem_openSimplex_tendsto_centeredLogRatio_atBot (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) : ∃ (π : ℕ → ι → ℝ) (c : ℝ), 0 < c ∧ (∀ n, π n ∈ TauCeti.openStdSimplex ℝ ι) ∧
      (∀ n, ∀ j ≠ i₀, c ≤ π n j) ∧ Filter.Tendsto (fun n ↦ π n i₀) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ centeredLogRatio (π n) i₀) Filter.atTop Filter.atBot := by
  classical
  let m : ℝ := (Fintype.card ι : ℝ) - 1
  have hm : 0 < m := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    dsimp [m]; linarith
  let π : ℕ → ι → ℝ := fun n ↦ boundaryRay i₀ (n + 2 : ℝ)⁻¹
  let c : ℝ := (2 * m)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos two_pos hm)
  have hmem : ∀ n, π n ∈ TauCeti.openStdSimplex ℝ ι := boundaryRay_inv_mem_openSimplex hcard i₀
  have hother : ∀ n, ∀ j ≠ i₀, c ≤ π n j := fun n j hj ↦ by
    have hle_half : (n + 2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ two_pos (by linarith [show (0 : ℝ) ≤ n by positivity])
    simp only [π, boundaryRay, hj, ↓reduceIte, c]
    rw [show (2 * m)⁻¹ = (2 : ℝ)⁻¹ / m by rw [div_eq_mul_inv, mul_inv]]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have hlim : Filter.Tendsto (fun n ↦ π n i₀) Filter.atTop (nhds 0) := by
    simpa only [π, boundaryRay, ↓reduceIte] using tendsto_inv_add_two
  exact ⟨π, c, hc, hmem, hother, hlim, tendsto_centeredLogRatio_atBot hcard hmem hlim hc hother⟩

/-- When `2 ≤ Fintype.card ι`, each coordinate of `Convexity.centeredLogRatio` is unbounded below
on `TauCeti.openStdSimplex ℝ ι`. -/
theorem not_bddBelow_centeredLogRatio_openSimplex (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) :
    ¬ BddBelow ((fun π : ι → ℝ ↦ centeredLogRatio π i₀) '' TauCeti.openStdSimplex ℝ ι) := by
  rintro ⟨B, hB⟩
  obtain ⟨π, _, _, hmem, _, _, hbot⟩ :=
    exists_mem_openSimplex_tendsto_centeredLogRatio_atBot hcard i₀
  obtain ⟨N, hN⟩ := (Filter.tendsto_atBot.mp hbot (B - 1)).exists
  have hle : B ≤ centeredLogRatio (π N) i₀ := hB ⟨π N, hmem N, rfl⟩
  linarith

end BoundsAndBlowup

/-! ### 6. Nontrivial Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Positive witness: the uniform barycenter `(1/2, 1/2)` lies in
`TauCeti.openStdSimplex ℝ (Fin 2)`. -/
theorem uniform_fin2_mem_openSimplex :
    (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) ∈ TauCeti.openStdSimplex ℝ (Fin 2) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using uniform_mem_openSimplex (ι := Fin 2)

/-- Positive witness: `ProbabilityTheory.binaryPrior (1 / 4)` lies in
`TauCeti.openStdSimplex ℝ (Fin 2)`. -/
theorem binaryPrior_one_fourth_mem_openSimplex :
    ProbabilityTheory.binaryPrior (1 / 4 : ℝ) ∈ TauCeti.openStdSimplex ℝ (Fin 2) := by
  refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr
    ⟨fun i ↦ ?_, ProbabilityTheory.sum_binaryPrior _⟩
  fin_cases i <;> norm_num

/-- Positive witness: `(4/7, 2/7, 1/7)` lies in `TauCeti.openStdSimplex ℝ (Fin 3)`. -/
theorem fin3_simplex_mem_openSimplex :
    ![(4 / 7 : ℝ), 2 / 7, 1 / 7] ∈ TauCeti.openStdSimplex ℝ (Fin 3) := by
  refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr
    ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num

/-- Negative boundary witness: `Pi.single 0 1` lies in `TauCeti.stdSimplexBoundary ℝ (Fin 2)` and
hence not in `TauCeti.openStdSimplex ℝ (Fin 2)`. -/
theorem pi_single_zero_fin2_not_mem_openSimplex :
    Pi.single (0 : Fin 2) (1 : ℝ) ∉ TauCeti.openStdSimplex ℝ (Fin 2) := by
  intro h; have h1 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp h).1 1; simp at h1

/-- Negative sign witness: `(-1, 2)` sums to `1` yet fails to lie in
`TauCeti.openStdSimplex ℝ (Fin 2)`. -/
theorem neg_coord_fin2_not_mem_openSimplex :
    ![(-1 : ℝ), 2] ∉ TauCeti.openStdSimplex ℝ (Fin 2) := by
  intro h
  have h0 : (0 : ℝ) < (![(-1 : ℝ), 2]) 0 :=
    (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp h).1 0
  norm_num at h0

/-- Negative boundary witness on `Fin 3`: `(1/2, 1/2, 0)` lies in the closed simplex yet fails to
lie in `TauCeti.openStdSimplex ℝ (Fin 3)`. -/
theorem boundary_fin3_not_mem_openSimplex :
    ![(1 / 2 : ℝ), 1 / 2, 0] ∉ TauCeti.openStdSimplex ℝ (Fin 3) := by
  intro h
  have h2 : (0 : ℝ) < (![(1 / 2 : ℝ), 1 / 2, 0]) 2 :=
    (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp h).1 2
  norm_num at h2

/-- Nontrivial positive witness for `TauCeti.openStdSimplex ℝ`. -/
theorem exists_nontrivial_mem_openSimplex.{u} :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nontrivial ι) (π : ι → ℝ),
      π ∈ TauCeti.openStdSimplex ℝ ι := by
  refine ⟨ULift.{u} (Fin 2), inferInstance, inferInstance, fun _ ↦ (2 : ℝ)⁻¹, ?_⟩
  refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr ⟨fun _ ↦ by norm_num, ?_⟩
  simp

/-- Nontrivial negative witness for `TauCeti.openStdSimplex ℝ`. -/
theorem exists_nontrivial_not_mem_openSimplex.{u} :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nontrivial ι) (π : ι → ℝ),
      π ∉ TauCeti.openStdSimplex ℝ ι := by
  refine ⟨ULift.{u} (Fin 2), inferInstance, inferInstance,
    fun x ↦ if x.down = 0 then (1 : ℝ) else 0, ?_⟩
  intro h
  have h1 := (TauCeti.mem_openStdSimplex_iff_sum_eq_one.mp h).1 (ULift.up.{u} (1 : Fin 2))
  simp at h1

/-- Positive witness: `(1/2, 1/2)` lies in `truncatedSimplex (Fin 2) (1 / 4)`. -/
theorem uniform_fin2_mem_truncatedSimplex :
    (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) ∈ truncatedSimplex (Fin 2) (1 / 4) :=
  mem_truncatedSimplex_iff.mpr ⟨uniform_fin2_mem_openSimplex, fun _ ↦ by norm_num⟩

/-- Positive witness: `(4/7, 2/7, 1/7)` lies in `truncatedSimplex (Fin 3) (1 / 7)`. -/
theorem fin3_simplex_mem_truncatedSimplex :
    ![(4 / 7 : ℝ), 2 / 7, 1 / 7] ∈ truncatedSimplex (Fin 3) (1 / 7) := by
  refine mem_truncatedSimplex_iff.mpr ⟨fin3_simplex_mem_openSimplex, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- Negative separation witness on `Fin 2`: `binaryPrior (1 / 10)` lies in
`TauCeti.openStdSimplex ℝ (Fin 2)` yet not in `truncatedSimplex (Fin 2) (1 / 4)`. -/
theorem binaryPrior_one_tenth_mem_openSimplex_not_truncated :
    ProbabilityTheory.binaryPrior (1 / 10 : ℝ) ∈ TauCeti.openStdSimplex ℝ (Fin 2) ∧
      ProbabilityTheory.binaryPrior (1 / 10 : ℝ) ∉ truncatedSimplex (Fin 2) (1 / 4) := by
  refine ⟨TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr
      ⟨fun i ↦ ?_, ProbabilityTheory.sum_binaryPrior _⟩, fun h ↦ ?_⟩
  · fin_cases i <;> norm_num
  · have h0 := (mem_truncatedSimplex_iff.mp h).2 0; norm_num at h0

/-- Negative witness on `Fin 3`: `(4/7, 2/7, 1/7) ∉ truncatedSimplex (Fin 3) (1 / 4)`. -/
theorem fin3_simplex_not_mem_truncatedSimplex :
    ![(4 / 7 : ℝ), 2 / 7, 1 / 7] ∉ truncatedSimplex (Fin 3) (1 / 4) := by
  intro h; have h2 := (mem_truncatedSimplex_iff.mp h).2 2; norm_num at h2

/-- Negative closedness sharpness witness: `truncatedSimplex (Fin 2) 0` is not closed. -/
theorem not_isClosed_truncatedSimplex_zero_fin2 : ¬ IsClosed (truncatedSimplex (Fin 2) 0) :=
  not_isClosed_truncatedSimplex_of_nonpos le_rfl

/-- Positive witness on `Fin 2`: `(1, -1) ∈ zeroSumHyperplane (Fin 2)`. -/
theorem pair_one_neg_one_mem_zeroSumHyperplane :
    ![(1 : ℝ), -1] ∈ zeroSumHyperplane (Fin 2) := by
  rw [mem_zeroSumHyperplane, Fin.sum_univ_two]; norm_num

/-- Positive witness on `Fin 3`: `(1, 2, -3) ∈ zeroSumHyperplane (Fin 3)`. -/
theorem fin3_mem_zeroSumHyperplane : ![(1 : ℝ), 2, -3] ∈ zeroSumHyperplane (Fin 3) := by
  rw [mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num

/-- Negative witness on `Fin 2`: `(1, 1) ∉ zeroSumHyperplane (Fin 2)`. -/
theorem const_one_fin2_not_mem_zeroSumHyperplane :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ zeroSumHyperplane (Fin 2) := by
  rw [mem_zeroSumHyperplane, Fin.sum_univ_two]; norm_num

/-- Negative witness on `Fin 3`: `(1, 1, 1) ∉ zeroSumHyperplane (Fin 3)`. -/
theorem const_one_fin3_not_mem_zeroSumHyperplane :
    (fun _ : Fin 3 ↦ (1 : ℝ)) ∉ zeroSumHyperplane (Fin 3) := by
  rw [mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num

/-- Dimension witness on `Fin 2`: `Module.finrank ℝ (zeroSumHyperplane (Fin 2)) = 1`. -/
theorem finrank_zeroSumHyperplane_fin2 : Module.finrank ℝ (zeroSumHyperplane (Fin 2)) = 1 := by
  rw [finrank_zeroSumHyperplane, Fintype.card_fin]

/-- Dimension witness on `Fin 3`: `Module.finrank ℝ (zeroSumHyperplane (Fin 3)) = 2`. -/
theorem finrank_zeroSumHyperplane_fin3 : Module.finrank ℝ (zeroSumHyperplane (Fin 3)) = 2 := by
  rw [finrank_zeroSumHyperplane, Fintype.card_fin]

/-- Uniform barycenter witness on `Fin 3`: `centeredLogRatio` vanishes at `(1/3, 1/3, 1/3)`. -/
theorem centeredLogRatio_uniform_fin3 : centeredLogRatio (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) = 0 := by
  simpa using centeredLogRatio_uniform (ι := Fin 3)

/-- Explicit `centeredLogRatioEquiv` evaluation at the uniform barycenter on `Fin 2`. -/
theorem centeredLogRatioEquiv_uniform_fin2 :
    ((centeredLogRatioEquiv (Fin 2)
      ⟨fun _ ↦ (2 : ℝ)⁻¹, uniform_fin2_mem_openSimplex⟩ : zeroSumHyperplane (Fin 2)) :
        Fin 2 → ℝ) = 0 := by
  simpa [centeredLogRatioEquiv_apply] using centeredLogRatio_uniform (ι := Fin 2)

/-- Explicit non-uniform `centeredLogRatioEquiv` witness on `Fin 2`:
`(2/3, 1/3)` maps to `(log 2 / 2, -log 2 / 2)` and back via `.symm`. -/
theorem centeredLogRatioEquiv_fin2_explicit :
    let π : TauCeti.openStdSimplex ℝ (Fin 2) :=
      ⟨![(2 / 3 : ℝ), 1 / 3], by
        refine TauCeti.mem_openStdSimplex_iff_sum_eq_one.mpr
          ⟨fun i ↦ ?_, by rw [Fin.sum_univ_two]; norm_num⟩
        fin_cases i <;> norm_num⟩
    let s : zeroSumHyperplane (Fin 2) :=
      ⟨![Real.log 2 / 2, -(Real.log 2 / 2)], by
        rw [mem_zeroSumHyperplane, Fin.sum_univ_two]; norm_num⟩
    centeredLogRatioEquiv (Fin 2) π = s ∧ (centeredLogRatioEquiv (Fin 2)).symm s = π := by
  intro π s
  have hfwd : centeredLogRatioEquiv (Fin 2) π = s := by
    ext i
    rw [centeredLogRatioEquiv_apply, centeredLogRatio_apply, Fin.sum_univ_two, Fintype.card_fin]
    have h0 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have h1 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by simp
    fin_cases i <;> (dsimp [π, s]; rw [h0, h1]; ring)
  exact ⟨hfwd, by rw [← hfwd, Equiv.symm_apply_apply]⟩

/-- Explicit non-uniform `centeredLogRatioEquiv` witness on `Fin 3`:
`(4/7, 2/7, 1/7)` maps to `(log 2, 0, -log 2)` and back via `.symm`. -/
theorem centeredLogRatioEquiv_fin3_explicit :
    let π : TauCeti.openStdSimplex ℝ (Fin 3) :=
      ⟨![(4 / 7 : ℝ), 2 / 7, 1 / 7], fin3_simplex_mem_openSimplex⟩
    let s : zeroSumHyperplane (Fin 3) :=
      ⟨![Real.log 2, 0, -Real.log 2], by
        rw [mem_zeroSumHyperplane, Fin.sum_univ_three]; norm_num⟩
    centeredLogRatioEquiv (Fin 3) π = s ∧ (centeredLogRatioEquiv (Fin 3)).symm s = π := by
  intro π s
  have hfwd : centeredLogRatioEquiv (Fin 3) π = s := by
    ext i
    rw [centeredLogRatioEquiv_apply, centeredLogRatio_apply, Fin.sum_univ_three, Fintype.card_fin]
    have h4 : Real.log (4 / 7 : ℝ) = 2 * Real.log 2 - Real.log 7 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have h2 : Real.log (2 / 7 : ℝ) = Real.log 2 - Real.log 7 :=
      Real.log_div (by norm_num) (by norm_num)
    have h1 : Real.log (1 / 7 : ℝ) = -Real.log 7 := by simp
    fin_cases i <;> (dsimp [π, s]; rw [h4, h2, h1]; ring)
  exact ⟨hfwd, by rw [← hfwd, Equiv.symm_apply_apply]⟩

end Witnesses

end Convexity
