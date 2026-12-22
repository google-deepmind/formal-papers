module

public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.GenericChaining.MajorizingMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Half-Space Covering from Majorizing Measures

This module establishes Talagrand's Gaussian half-space covering theorem for bounded subsets of
`Fin d → ℝ` as a geometric consequence of the Majorizing Measures Theorem: whenever a bounded set
`T ⊆ Fin d → ℝ` has pointwise nonnegative linear suprema `sup_{t ∈ T} ∑ i, t i * g i ≥ 0` and
strictly positive Gaussian expectation `E = ∫ g, sup_{t ∈ T} ∑ i, t i * g i ∂γ_d > 0`, for every
`ε > 0` there exists a dimension-free constant `L = L(ε) > 0` such that the upper excursion set
`{g | L * E ≤ sup_{t ∈ T} ∑ i, t i * g i}` is covered by a sequence of closed affine half-spaces
of total standard Gaussian measure at most `ε`. We also establish origin-containing, symmetric, and
random-vector corollaries, together with standard Lean axioms non-vacuity and sharpness
counterexamples showing
that both `0 < E` and `∀ g, 0 ≤ sup_{t ∈ T} ∑ i, t i * g i` are essential.

## Main declarations

* `ProbabilityTheory.IsClosedHalfSpace`, `isClosedHalfSpace_def`,
  `IsClosedHalfSpace.nonempty`, `IsClosedHalfSpace.ne_univ`,
  `not_isClosedHalfSpace_empty`, `not_isClosedHalfSpace_univ`, `not_isClosedHalfSpace_fin_zero`,
  `IsClosedHalfSpace.isClosed`, `IsClosedHalfSpace.measurableSet`, `IsClosedHalfSpace.convex`,
  `IsClosedHalfSpace.not_isBounded`, `isClosedHalfSpace_iff_exists_norm_sq_eq_one`:
  closed affine half-spaces in `Fin d → ℝ` and their unit-normal characterization.
* `ProbabilityTheory.hasLaw_sum_mul_pi_gaussianReal`,
  `hasLaw_sum_mul_pi_gaussianReal_of_sum_sq_eq_one`,
  `map_sum_mul_pi_gaussianReal_of_sum_sq_eq_one`,
  `measure_halfSpace_pi_gaussianReal_of_sum_sq_eq_one`,
  `measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one`,
  `measureReal_Ici_gaussianReal_zero`, `measureReal_Ici_gaussianReal_pos`,
  `measureReal_Ici_gaussianReal_le_exp`, `half_sub_le_measureReal_Ici_gaussianReal`,
  `nonneg_of_measureReal_Ici_gaussianReal_le_half`,
  `measureReal_halfSpace_pi_gaussianReal_le_exp_of_sum_sq_eq_one`,
  `measureReal_halfSpace_pi_gaussianReal_le_exp`,
  `nonneg_of_measureReal_halfSpace_pi_gaussianReal_le_half`:
  exact standard Gaussian half-space laws, median identity, sub-Gaussian tail bounds, and
  positivity of the threshold when mass is at most `1 / 2`.
* `ProbabilityTheory.integrable_sSup_inner_pi_gaussianReal`,
  `exists_isClosedHalfSpace_cover_sSup_gaussian_of_eps`,
  `exists_isClosedHalfSpace_cover_sSup_gaussian`,
  `exists_isClosedHalfSpace_cover_sSup_gaussian_of_zero_mem`,
  `exists_isClosedHalfSpace_cover_sSup_gaussian_of_symm`,
  `exists_isClosedHalfSpace_cover_sSup_of_hasLaw_gaussian_of_eps`,
  `exists_isClosedHalfSpace_cover_sSup_of_hasLaw_gaussian`:
  Talagrand's Gaussian half-space covering theorem and its origin-containing, symmetric, and
  random-vector corollaries.
* `ProbabilityTheory.exists_isClosedHalfSpace_fin_two`,
  `exists_not_isClosedHalfSpace_fin_two`,
  `exists_halfSpace_cover_unit_ball_witness`,
  `not_exists_halfSpace_cover_singleton_zero`,
  `exists_two_point_not_exists_halfSpace_cover`:
  non-vacuity witnesses and sharpness counterexamples refuting the covering theorem when either
  `0 < E` or `∀ g, 0 ≤ sSup ...` is omitted.

## References

* Jinyoung Park, Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a
  consequence on positive empirical processes*, arXiv:2204.10309 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Closed Half-Spaces in `Fin d → ℝ` and Standard Gaussian Half-Space Tails -/

section ClosedHalfSpace

/-- A subset `H ⊆ Fin d → ℝ` is a *closed half-space* if there exist a nonzero normal vector
`u : Fin d → ℝ` (`u ≠ 0`) and a threshold `b : ℝ` such that
`H = {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i}`. -/
def IsClosedHalfSpace {d : ℕ} (H : Set (Fin d → ℝ)) : Prop :=
  ∃ (u : Fin d → ℝ) (b : ℝ), u ≠ 0 ∧ H = {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i}

/-- Definitional unfolding of `IsClosedHalfSpace`. -/
theorem isClosedHalfSpace_def {d : ℕ} {H : Set (Fin d → ℝ)} :
    IsClosedHalfSpace H ↔
      ∃ (u : Fin d → ℝ) (b : ℝ), u ≠ 0 ∧ H = {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} := by
  rfl

private lemma sum_sq_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    0 < ∑ i : Fin d, u i ^ 2 := by
  by_contra hle
  have h0 : ∑ i : Fin d, u i ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0
  exact hu (funext fun i ↦ sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))

/-- Every closed half-space in `Fin d → ℝ` is nonempty. -/
theorem IsClosedHalfSpace.nonempty {d : ℕ} {H : Set (Fin d → ℝ)} (hH : IsClosedHalfSpace H) :
    H.Nonempty := by
  obtain ⟨u, b, hu, rfl⟩ := hH
  have hs : 0 < ∑ i : Fin d, u i ^ 2 := sum_sq_pos_of_ne_zero hu
  refine ⟨fun i ↦ (b / ∑ j : Fin d, u j ^ 2) * u i, ?_⟩
  rw [Set.mem_ofPred]
  have heq : (∑ i : Fin d, u i * ((b / ∑ j : Fin d, u j ^ 2) * u i)) = b := by
    rw [show (∑ i : Fin d, u i * ((b / ∑ j : Fin d, u j ^ 2) * u i)) =
        (b / ∑ j : Fin d, u j ^ 2) * ∑ i : Fin d, u i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact div_mul_cancel₀ b hs.ne'
  exact heq.ge

/-- Every closed half-space in `Fin d → ℝ` is a proper subset (`H ≠ Set.univ`). -/
theorem IsClosedHalfSpace.ne_univ {d : ℕ} {H : Set (Fin d → ℝ)} (hH : IsClosedHalfSpace H) :
    H ≠ Set.univ := by
  obtain ⟨u, b, hu, rfl⟩ := hH
  have hs : 0 < ∑ i : Fin d, u i ^ 2 := sum_sq_pos_of_ne_zero hu
  intro huniv
  have hmem : (fun i : Fin d ↦ ((b - 1) / ∑ j : Fin d, u j ^ 2) * u i) ∈
      {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} := huniv ▸ Set.mem_univ _
  rw [Set.mem_ofPred] at hmem
  have heq : (∑ i : Fin d, u i * (((b - 1) / ∑ j : Fin d, u j ^ 2) * u i)) = b - 1 := by
    rw [show (∑ i : Fin d, u i * (((b - 1) / ∑ j : Fin d, u j ^ 2) * u i)) =
        ((b - 1) / ∑ j : Fin d, u j ^ 2) * ∑ i : Fin d, u i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact div_mul_cancel₀ (b - 1) hs.ne'
  linarith

/-- The empty set is never a closed half-space. -/
@[simp]
theorem not_isClosedHalfSpace_empty {d : ℕ} : ¬ IsClosedHalfSpace (∅ : Set (Fin d → ℝ)) :=
  fun hH ↦ Set.not_nonempty_empty hH.nonempty

/-- The full space `Set.univ` is never a closed half-space. -/
@[simp]
theorem not_isClosedHalfSpace_univ {d : ℕ} : ¬ IsClosedHalfSpace (Set.univ : Set (Fin d → ℝ)) :=
  fun hH ↦ hH.ne_univ rfl

/-- In dimension `0`, no subset of `Fin 0 → ℝ` is a closed half-space. -/
@[simp]
theorem not_isClosedHalfSpace_fin_zero (H : Set (Fin 0 → ℝ)) : ¬ IsClosedHalfSpace H := by
  rintro ⟨u, _, hu, _⟩; exact hu (Subsingleton.elim u 0)

/-- Every closed half-space in `Fin d → ℝ` is topologically closed. -/
theorem IsClosedHalfSpace.isClosed {d : ℕ} {H : Set (Fin d → ℝ)} (hH : IsClosedHalfSpace H) :
    IsClosed H := by
  obtain ⟨u, b, _, rfl⟩ := hH
  exact isClosed_Ici.preimage (show Continuous fun g : Fin d → ℝ ↦ ∑ i : Fin d, u i * g i by
    fun_prop)

/-- Every closed half-space in `Fin d → ℝ` is Borel measurable. -/
theorem IsClosedHalfSpace.measurableSet {d : ℕ} {H : Set (Fin d → ℝ)} (hH : IsClosedHalfSpace H) :
    MeasurableSet H :=
  hH.isClosed.measurableSet

/-- Every closed half-space in `Fin d → ℝ` is convex over `ℝ`. -/
theorem IsClosedHalfSpace.convex {d : ℕ} {H : Set (Fin d → ℝ)} (hH : IsClosedHalfSpace H) :
    Convex ℝ H := by
  obtain ⟨u, b, _, rfl⟩ := hH
  intro x hx y hy a c ha hc hac
  rw [Set.mem_ofPred] at hx hy ⊢
  calc b = a * b + c * b := by rw [← add_mul, hac, one_mul]
    _ ≤ a * (∑ i : Fin d, u i * x i) + c * (∑ i : Fin d, u i * y i) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    _ = ∑ i : Fin d, u i * (a • x + c • y) i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.add_apply, Pi.smul_apply]; ring

/-- Every closed half-space in `Fin d → ℝ` is unbounded. -/
theorem IsClosedHalfSpace.not_isBounded {d : ℕ} {H : Set (Fin d → ℝ)} (hH : IsClosedHalfSpace H) :
    ¬ Bornology.IsBounded H := by
  obtain ⟨u, b, hu, rfl⟩ := hH
  intro hbdd
  obtain ⟨R, hHR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  have hs : 0 < ∑ i : Fin d, u i ^ 2 := sum_sq_pos_of_ne_zero hu
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hau : 0 < |u i₀| := abs_pos.mpr hi₀
  set t : ℝ := max (b / ∑ j : Fin d, u j ^ 2) ((max R 0 + 1) / |u i₀|)
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by positivity) hau) (le_max_right _ _)
  let g : Fin d → ℝ := fun i ↦ t * u i
  have hgH : g ∈ {x : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * x i} := by
    rw [Set.mem_ofPred]
    have hsum : (∑ i : Fin d, u i * g i) = t * ∑ i : Fin d, u i ^ 2 := by
      dsimp only [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; exact (div_le_iff₀ hs).mp (le_max_left _ _)
  have hgR : ‖g‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hHR hgH
  have hpi : |g i₀| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm g i₀
  have hgt : max R 0 + 1 ≤ |g i₀| := by
    simp only [g, abs_mul, abs_of_pos ht_pos]; exact (div_le_iff₀ hau).mp (le_max_right _ _)
  linarith [hpi.trans hgR, le_max_left R 0]

/-- Unit-normal characterization of closed half-spaces: `H` is a closed half-space in `Fin d → ℝ`
if and only if `H = {g | b ≤ ∑ i, u i * g i}` for some unit Euclidean vector `u`
(`∑ i, u i ^ 2 = 1`) and `b : ℝ`. -/
theorem isClosedHalfSpace_iff_exists_norm_sq_eq_one {d : ℕ} {H : Set (Fin d → ℝ)} :
    IsClosedHalfSpace H ↔
      ∃ (u : Fin d → ℝ) (b : ℝ),
        (∑ i : Fin d, u i ^ 2 = 1) ∧ H = {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} := by
  constructor
  · rintro ⟨u, b, hu, rfl⟩
    have hs2 : 0 < ∑ i : Fin d, u i ^ 2 := sum_sq_pos_of_ne_zero hu
    set s : ℝ := Real.sqrt (∑ i : Fin d, u i ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2
    have hsq : s ^ 2 = ∑ i : Fin d, u i ^ 2 := Real.sq_sqrt hs2.le
    refine ⟨fun i ↦ u i / s, b / s, ?_, ?_⟩
    · simp_rw [div_pow, ← Finset.sum_div, hsq, div_self hs2.ne']
    · ext g; rw [Set.mem_ofPred, Set.mem_ofPred]
      have hsum : (∑ i : Fin d, (u i / s) * g i) = (∑ i : Fin d, u i * g i) / s := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
      rw [hsum, div_le_div_iff_of_pos_right hs_pos]
  · rintro ⟨u, b, hu1, rfl⟩
    exact ⟨u, b, fun hu0 ↦ by rw [hu0] at hu1; norm_num at hu1, rfl⟩

end ClosedHalfSpace

section GaussianHalfSpaceTail

/-- Under the standard Gaussian product measure `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)`,
every linear functional `g ↦ ∑ i, u i * g i` has centered Gaussian law with variance
`Real.toNNReal (∑ i, u i ^ 2)`. -/
theorem hasLaw_sum_mul_pi_gaussianReal {d : ℕ} (u : Fin d → ℝ) :
    HasLaw (fun g : Fin d → ℝ ↦ ∑ i : Fin d, u i * g i)
      (gaussianReal 0 (Real.toNNReal (∑ i : Fin d, u i ^ 2)))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  suffices hfin : ∀ s : Finset (Fin d),
      HasLaw (fun g : Fin d → ℝ ↦ ∑ i ∈ s, u i * g i)
        (gaussianReal 0 (Real.toNNReal (∑ i ∈ s, u i ^ 2))) γ by
    simpa using hfin Finset.univ
  have hind : iIndepFun (fun (i : Fin d) (g : Fin d → ℝ) ↦ u i * g i) γ :=
    iIndepFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      fun i ↦ (measurable_const.mul measurable_id).aemeasurable
  have hmeas : ∀ i : Fin d, AEMeasurable (fun g : Fin d → ℝ ↦ u i * g i) γ :=
    fun i ↦ (measurable_const.mul (measurable_pi_apply i)).aemeasurable
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp [γ]
  | @insert i s his ih =>
    have hXi : HasLaw (fun g : Fin d → ℝ ↦ u i * g i)
        (gaussianReal 0 (Real.toNNReal (u i ^ 2))) γ := by
      have heval : HasLaw (fun g : Fin d → ℝ ↦ g i) (gaussianReal 0 1) γ :=
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
      have h := gaussianReal_const_mul heval (u i)
      have hv : NNReal.mk (u i ^ 2) (sq_nonneg _) * 1 = Real.toNNReal (u i ^ 2) := by
        ext; simp [sq_nonneg]
      rw [mul_zero, hv] at h; exact h
    have hind_is : IndepFun (fun g : Fin d → ℝ ↦ u i * g i)
        (fun g : Fin d → ℝ ↦ ∑ j ∈ s, u j * g j) γ := by
      have h := (hind.indepFun_finsetSum_of_notMem₀ hmeas his).symm
      have hfn : (∑ j ∈ s, fun g : Fin d → ℝ ↦ u j * g j) =
          fun g : Fin d → ℝ ↦ ∑ j ∈ s, u j * g j := funext fun g ↦ Finset.sum_apply g s _
      rw [hfn] at h; exact h
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_is hXi ih
    have hfun : (fun g : Fin d → ℝ ↦ ∑ j ∈ insert i s, u j * g j) =
        ((fun g : Fin d → ℝ ↦ u i * g i) + fun g : Fin d → ℝ ↦ ∑ j ∈ s, u j * g j) :=
      funext fun g ↦ Finset.sum_insert his
    have hvar : Real.toNNReal (u i ^ 2) + Real.toNNReal (∑ j ∈ s, u j ^ 2) =
        Real.toNNReal (∑ j ∈ insert i s, u j ^ 2) := by
      rw [Finset.sum_insert his,
        Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine ⟨(by fun_prop :
      Measurable (fun g : Fin d → ℝ ↦ ∑ j ∈ insert i s, u j * g j)).aemeasurable, ?_⟩
    rw [hfun, hmap, add_zero, hvar]

/-- If `∑ i : Fin d, u i ^ 2 = 1`, then `g ↦ ∑ i, u i * g i` has standard Gaussian law
`gaussianReal 0 1` under `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)`. -/
theorem hasLaw_sum_mul_pi_gaussianReal_of_sum_sq_eq_one {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    HasLaw (fun g : Fin d → ℝ ↦ ∑ i : Fin d, u i * g i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have h := hasLaw_sum_mul_pi_gaussianReal u
  rw [hu, Real.toNNReal_one] at h; exact h

/-- Pushforward measure form of `hasLaw_sum_mul_pi_gaussianReal_of_sum_sq_eq_one`. -/
theorem map_sum_mul_pi_gaussianReal_of_sum_sq_eq_one {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    Measure.map (fun g : Fin d → ℝ ↦ ∑ i : Fin d, u i * g i)
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      gaussianReal 0 1 :=
  (hasLaw_sum_mul_pi_gaussianReal_of_sum_sq_eq_one hu).map_eq

/-- Exact extended-real Gaussian measure of a unit-normal closed half-space: if
`∑ i : Fin d, u i ^ 2 = 1`, then `γ_d {g | b ≤ ∑ i, u i * g i} = (gaussianReal 0 1) (Set.Ici b)`. -/
theorem measure_halfSpace_pi_gaussianReal_of_sum_sq_eq_one {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) (b : ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} =
      gaussianReal 0 1 (Set.Ici b) := by
  calc (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i}
      = (Measure.map (fun g : Fin d → ℝ ↦ ∑ i : Fin d, u i * g i)
          (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) (Set.Ici b) :=
        (Measure.map_apply
          (show Measurable fun g : Fin d → ℝ ↦ ∑ i : Fin d, u i * g i by fun_prop)
          measurableSet_Ici).symm
    _ = gaussianReal 0 1 (Set.Ici b) := by rw [map_sum_mul_pi_gaussianReal_of_sum_sq_eq_one hu]

/-- Exact real-valued Gaussian measure of a unit-normal closed half-space: if
`∑ i : Fin d, u i ^ 2 = 1`, then
`γ_d.real {g | b ≤ ∑ i, u i * g i} = (gaussianReal 0 1).real (Set.Ici b)`. -/
theorem measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) (b : ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} =
      (gaussianReal 0 1).real (Set.Ici b) := by
  simp only [Measure.real, measure_halfSpace_pi_gaussianReal_of_sum_sq_eq_one hu b]

private lemma measureReal_Ici_gaussianReal_eq_cdf_neg (b : ℝ) :
    (gaussianReal 0 1).real (Set.Ici b) = cdf (gaussianReal 0 1) (-b) := by
  have hno : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hae : (Set.Ici b : Set ℝ) =ᵐ[gaussianReal 0 1] Set.Ioi b := Ioi_ae_eq_Ici.symm
  rw [measureReal_congr hae,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero b]
  simp

/-- The upper half-line `[0, ∞)` has standard Gaussian measure `1 / 2`. -/
@[simp]
theorem measureReal_Ici_gaussianReal_zero :
    (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
  rw [measureReal_Ici_gaussianReal_eq_cdf_neg, neg_zero]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Every closed upper ray `[b, ∞)` has strictly positive standard Gaussian measure. -/
theorem measureReal_Ici_gaussianReal_pos (b : ℝ) :
    0 < (gaussianReal 0 1).real (Set.Ici b) := by
  rw [measureReal_Ici_gaussianReal_eq_cdf_neg]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-b)

/-- Sub-Gaussian Chernoff upper tail bound `(gaussianReal 0 1).real (Ici b) ≤ exp (-b ^ 2 / 2)`
for `0 ≤ b`. -/
theorem measureReal_Ici_gaussianReal_le_exp {b : ℝ} (hb : 0 ≤ b) :
    (gaussianReal 0 1).real (Set.Ici b) ≤ Real.exp (-b ^ 2 / 2) := by
  have hsg : HasSubgaussianMGF (fun x : ℝ ↦ x) 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by
      simpa using (congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t).le⟩
  simpa [Set.Ici] using hsg.measure_ge_le hb

/-- Linear lower bound near the median: for `0 ≤ b`,
`(gaussianReal 0 1).real (Ici b) ≥ 1 / 2 - b`. -/
theorem half_sub_le_measureReal_Ici_gaussianReal {b : ℝ} (hb : 0 ≤ b) :
    1 / 2 - b ≤ (gaussianReal 0 1).real (Set.Ici b) := by
  have hpdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    rw [gaussianPDFReal_def]
    have h2pi : (1 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one, Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact (mul_le_mul (inv_le_one_of_one_le₀ h2pi) hexp (Real.exp_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hIco_le : (gaussianReal 0 1).real (Set.Ico 0 b) ≤ b := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ico 0 b),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico
        fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
    calc ∫ x in Set.Ico 0 b, gaussianPDFReal 0 1 x
        ≤ ∫ _x in Set.Ico (0 : ℝ) b, (1 : ℝ) :=
          setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
            (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico fun x _ ↦ hpdf_le_one x
      _ = b := by simp [Real.volume_real_Ico_of_le hb]
  have hdisj : Disjoint (Set.Ico (0 : ℝ) b) (Set.Ici b) :=
    Set.disjoint_left.mpr fun x hx hxb ↦ not_le_of_gt hx.2 hxb
  have hadd : (gaussianReal 0 1).real (Set.Ici 0) =
      (gaussianReal 0 1).real (Set.Ico 0 b) + (gaussianReal 0 1).real (Set.Ici b) := by
    rw [← Ico_union_Ici_eq_Ici hb, measureReal_union hdisj measurableSet_Ici]
  rw [measureReal_Ici_gaussianReal_zero] at hadd; linarith

/-- If `[b, ∞)` has standard Gaussian measure at most `1 / 2`, then `0 ≤ b`. -/
theorem nonneg_of_measureReal_Ici_gaussianReal_le_half {b : ℝ}
    (hle : (gaussianReal 0 1).real (Set.Ici b) ≤ 1 / 2) :
    0 ≤ b := by
  by_contra hlt; push Not at hlt
  have hstrict : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) (-b) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_pos.mpr hlt)
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
    ← measureReal_Ici_gaussianReal_eq_cdf_neg] at hstrict
  linarith

/-- Sub-Gaussian tail bound for a unit-normal half-space under `γ_d`: if `∑ i, u i ^ 2 = 1` and
`0 ≤ b`, then `γ_d.real {g | b ≤ ∑ i, u i * g i} ≤ exp (-b ^ 2 / 2)`. -/
theorem measureReal_halfSpace_pi_gaussianReal_le_exp_of_sum_sq_eq_one {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} ≤
      Real.exp (-b ^ 2 / 2) := by
  rw [measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one hu b]
  exact measureReal_Ici_gaussianReal_le_exp hb

/-- Sub-Gaussian tail bound for a general nonzero-normal half-space under `γ_d`: if `u ≠ 0` and
`0 ≤ b`, then `γ_d.real {g | b ≤ ∑ i, u i * g i} ≤ exp (-b ^ 2 / (2 * ∑ i, u i ^ 2))`. -/
theorem measureReal_halfSpace_pi_gaussianReal_le_exp {d : ℕ} {u : Fin d → ℝ}
    (hu : u ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} ≤
      Real.exp (-b ^ 2 / (2 * ∑ i : Fin d, u i ^ 2)) := by
  have hs2 : 0 < ∑ i : Fin d, u i ^ 2 := sum_sq_pos_of_ne_zero hu
  set s : ℝ := Real.sqrt (∑ i : Fin d, u i ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hs2
  have hsq : s ^ 2 = ∑ i : Fin d, u i ^ 2 := Real.sq_sqrt hs2.le
  have hunit : ∑ i : Fin d, (u i / s) ^ 2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div, hsq, div_self hs2.ne']
  have hset : {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} =
      {g : Fin d → ℝ | b / s ≤ ∑ i : Fin d, (u i / s) * g i} := by
    ext g; rw [Set.mem_ofPred, Set.mem_ofPred]
    have hsum : (∑ i : Fin d, (u i / s) * g i) = (∑ i : Fin d, u i * g i) / s := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
    rw [hsum, div_le_div_iff_of_pos_right hs]
  rw [hset]
  refine (measureReal_halfSpace_pi_gaussianReal_le_exp_of_sum_sq_eq_one hunit
    (div_nonneg hb hs.le)).trans_eq ?_
  congr 1; rw [div_pow, hsq]; field_simp [hs2.ne']

/-- If a unit-normal closed half-space `{g | b ≤ ∑ i, u i * g i}` (`∑ i, u i ^ 2 = 1`) has
standard Gaussian measure at most `1 / 2`, then `0 ≤ b`. -/
theorem nonneg_of_measureReal_halfSpace_pi_gaussianReal_le_half {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) {b : ℝ}
    (hle : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
      {g : Fin d → ℝ | b ≤ ∑ i : Fin d, u i * g i} ≤ 1 / 2) :
    0 ≤ b := by
  rw [measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one hu b] at hle
  exact nonneg_of_measureReal_Ici_gaussianReal_le_half hle

end GaussianHalfSpaceTail

/-! ### 2. Talagrand's Gaussian Half-Space Covering Theorem -/

section HalfSpaceCoverTheorem

private lemma inner_comm_image {d : ℕ} (T : Set (Fin d → ℝ)) (g : Fin d → ℝ) :
    ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) =
      ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T) :=
  Set.image_congr fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm (t i) (g i)

private lemma pi_gaussianReal_toNNReal_one (d : ℕ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal 1)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  simp

private lemma bddAbove_inner_right_image {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) (g : Fin d → ℝ) :
    BddAbove ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) := by
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨max R 0 * ∑ i : Fin d, |g i|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hTR ht
  have htR : ‖t‖ ≤ max R 0 := ht0.trans (le_max_left R 0)
  calc ∑ i : Fin d, t i * g i
      ≤ |∑ i : Fin d, t i * g i| := le_abs_self _
    _ ≤ ∑ i : Fin d, |t i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |t i| * |g i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, max R 0 * |g i| := Finset.sum_le_sum fun i _ ↦ by
        have hi : |t i| ≤ ‖t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm t i
        exact mul_le_mul_of_nonneg_right (hi.trans htR) (abs_nonneg _)
    _ = max R 0 * ∑ i : Fin d, |g i| := (Finset.mul_sum _ _ _).symm

/-- For every bounded subset `T ⊆ Fin d → ℝ` (including `T = ∅`), the canonical Gaussian supremum
`g ↦ sSup ((fun t ↦ ∑ i, t i * g i) '' T)` is integrable under the standard Gaussian product
measure. -/
theorem integrable_sSup_inner_pi_gaussianReal {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) :
    Integrable (fun g : Fin d → ℝ ↦ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · simp_rw [inner_comm_image T, ← pi_gaussianReal_toNNReal_one d]
    exact integrable_sSup_weighted_gaussian (fun _ : Fin d ↦ (1 : ℝ)) hT hbdd

private lemma exists_alpha_tsum_exp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 4 ≤ α ∧
      ∀ K : ℕ, ∑ n ∈ Finset.range K,
        Real.exp (2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2) ≤ ε / 2 := by
  set β : ℝ := max 1 (Real.log (4 / ε))
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
  set α : ℝ := max 4 (Real.sqrt (2 * β + 4))
  have hα4 : 4 ≤ α := le_max_left _ _
  have hα_sq : 2 * β + 4 ≤ α ^ 2 := by
    calc 2 * β + 4 = (Real.sqrt (2 * β + 4)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ α ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hexp_half : Real.exp (-β) ≤ 1 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two h2e
    exact (Real.exp_le_exp.mpr (neg_le_neg hβ1)).trans he1
  have hexp_eps : Real.exp (-β) ≤ ε / 4 := by
    have hlog : Real.log (4 / ε) ≤ β := le_max_right _ _
    calc Real.exp (-β)
        ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  refine ⟨α, hα4, fun K ↦ ?_⟩
  have hterm (n : ℕ) :
      Real.exp (2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2) ≤
        Real.exp (-β) * (Real.exp (-β)) ^ n := by
    have hn_pow : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self : n + 1 ≤ 2 ^ n)
    have hexp_le : 2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2 ≤ -β * (n + 1 : ℝ) := by
      have h1 : β * (2 : ℝ) ^ n ≤ (α ^ 2 / 2 - 2) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : β * (n + 1 : ℝ) ≤ β * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hn_pow hβ_pos.le
      linarith
    calc Real.exp (2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2)
        ≤ Real.exp (-β * (n + 1 : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-β + (n : ℝ) * (-β)) := by congr 1; ring
      _ = Real.exp (-β) * (Real.exp (-β)) ^ n := by
          rw [Real.exp_add, ← exp_natCast_mul]
  have hgeom : ∑ n ∈ Finset.range K, (Real.exp (-β)) ^ n ≤ 2 := by
    have hsum := hasSum_geometric_of_lt_one (Real.exp_nonneg _)
      (lt_of_le_of_lt hexp_half (by norm_num : (1 / 2 : ℝ) < 1))
    calc ∑ n ∈ Finset.range K, (Real.exp (-β)) ^ n
        ≤ ∑' n : ℕ, (Real.exp (-β)) ^ n :=
          hsum.summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
      _ = (1 - Real.exp (-β))⁻¹ := hsum.tsum_eq
      _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
  calc ∑ n ∈ Finset.range K, Real.exp (2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2)
      ≤ ∑ n ∈ Finset.range K, Real.exp (-β) * (Real.exp (-β)) ^ n :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = Real.exp (-β) * ∑ n ∈ Finset.range K, (Real.exp (-β)) ^ n :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (ε / 4) * 2 :=
        mul_le_mul hexp_eps hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = ε / 2 := by ring

private lemma card_chain_pairs_le_exp {α : Type*} {S : ℕ → Finset α} {T : Set α}
    (hS : IsAdmissibleSeq T S) (z : α) (n : ℕ) :
    let R : ℕ → Finset α := fun k ↦ match k with | 0 => {z} | m + 1 => S m
    (((R n).card * (R (n + 1)).card : ℕ) : ℝ) ≤ Real.exp (2 * (2 : ℝ) ^ n) := by
  intro R
  have hnat : (R n).card * (R (n + 1)).card ≤ 2 ^ (2 * 2 ^ n) := by
    cases n with
    | zero =>
      simp only [R, Finset.card_singleton, one_mul, hS.card_zero]
      decide
    | succ m =>
      simp only [R]
      calc (S m).card * (S (m + 1)).card
          ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ (m + 1)) := Nat.mul_le_mul (hS.card_le m) (hS.card_le (m + 1))
        _ = 2 ^ (2 ^ m + 2 ^ (m + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 * 2 ^ (m + 1)) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            rw [pow_succ]
            omega
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (((R n).card * (R (n + 1)).card : ℕ) : ℝ)
      ≤ ((2 ^ (2 * 2 ^ n) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ (2 * 2 ^ n : ℕ) := by push_cast; rfl
    _ ≤ (Real.exp 1) ^ (2 * 2 ^ n : ℕ) := pow_le_pow_left₀ zero_le_two h2e _
    _ = Real.exp (2 * (2 : ℝ) ^ n) := by
        rw [← exp_natCast_mul, mul_one]; push_cast; rfl

private lemma chain_step_sum_le {d : ℕ} {t t₀ : Fin d → ℝ} {proj : ℕ → Fin d → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ht₀ : euclideanDist d t₀ 0 ≤ C) (hproj0 : proj 0 = t₀)
    (hsum : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d t (proj n) ≤ C)
    (N : ℕ) :
    let ρ : ℕ → Fin d → ℝ := fun k ↦ match k with | 0 => 0 | m + 1 => proj m
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d (ρ (n + 1)) (ρ n) ≤
      4 * C := by
  intro ρ
  cases N with
  | zero => simp [hC]
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : (2 : ℝ) ^ ((0 : ℝ) / 2) * euclideanDist d (ρ 1) (ρ 0) ≤ C := by
      simpa [ρ, hproj0] using ht₀
    have hstep (m : ℕ) :
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * euclideanDist d (ρ (m + 2)) (ρ (m + 1)) ≤
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * euclideanDist d t (proj (m + 1)) +
            √2 * ((2 : ℝ) ^ ((m : ℝ) / 2) * euclideanDist d t (proj m)) := by
      have htri : euclideanDist d (proj (m + 1)) (proj m) ≤
          euclideanDist d t (proj (m + 1)) + euclideanDist d t (proj m) := by
        rw [euclideanDist_comm d t (proj (m + 1))]
        exact euclideanDist_triangle d (proj (m + 1)) t (proj m)
      have hpow : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) = √2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, mul_comm,
          ← Real.sqrt_eq_rpow]
      calc (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * euclideanDist d (proj (m + 1)) (proj m)
          ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) *
              (euclideanDist d t (proj (m + 1)) + euclideanDist d t (proj m)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * euclideanDist d t (proj (m + 1)) +
              √2 * ((2 : ℝ) ^ ((m : ℝ) / 2) * euclideanDist d t (proj m)) := by
            rw [mul_add, hpow]; ring
    have hs1 : ∑ m ∈ Finset.range M,
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * euclideanDist d t (proj (m + 1)) ≤ C := by
      have hnn0 : 0 ≤ (2 : ℝ) ^ ((0 : ℝ) / 2) * euclideanDist d t (proj 0) :=
        mul_nonneg (by positivity) (euclideanDist_nonneg d _ _)
      have hsplit := Finset.sum_range_succ'
        (fun k ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * euclideanDist d t (proj k)) M
      linarith [hsum (M + 1)]
    have hs2 : ∑ m ∈ Finset.range M,
        √2 * ((2 : ℝ) ^ ((m : ℝ) / 2) * euclideanDist d t (proj m)) ≤ 2 * C := by
      rw [← Finset.mul_sum]
      have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_left (hsum M) (Real.sqrt_nonneg 2)).trans
        (mul_le_mul_of_nonneg_right hsq2 hC)
    have hsum_step : ∑ m ∈ Finset.range M,
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * euclideanDist d (ρ (m + 2)) (ρ (m + 1)) ≤
        3 * C := by
      refine (Finset.sum_le_sum fun m _ ↦ hstep m).trans ?_
      rw [Finset.sum_add_distrib]
      linarith
    linarith

private lemma tendsto_inner_of_chaining_bound {d : ℕ} {t : Fin d → ℝ} {proj : ℕ → Fin d → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, (2 : ℝ) ^ ((m : ℝ) / 2) * euclideanDist d t (proj m) ≤ C)
    (g : Fin d → ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ i : Fin d, proj m i * g i) atTop (𝓝 (∑ i : Fin d, t i * g i)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set G : ℝ := ∑ i : Fin d, |g i| + 1
  have hG_pos : 0 < G := by positivity
  have hr2 : (1 / √2 : ℝ) < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
    (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : 0 < (C + 1) * G)) hr2
  refine ⟨M, fun m hm ↦ ?_⟩
  have hdist_le : euclideanDist d t (proj m) ≤ C * (1 / √2 : ℝ) ^ m := by
    have hpow : ((1 / √2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [one_div, inv_pow, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      ring_nf
    have hm_bound := hbound m
    rw [← hpow] at hm_bound
    calc euclideanDist d t (proj m)
        = ((1 / √2 : ℝ) ^ m * ((1 / √2 : ℝ) ^ m)⁻¹) * euclideanDist d t (proj m) := by
          rw [mul_inv_cancel₀ (by positivity), one_mul]
      _ = (1 / √2 : ℝ) ^ m * (((1 / √2 : ℝ) ^ m)⁻¹ * euclideanDist d t (proj m)) := by ring
      _ ≤ (1 / √2 : ℝ) ^ m * C := mul_le_mul_of_nonneg_left hm_bound (by positivity)
      _ = C * (1 / √2 : ℝ) ^ m := mul_comm _ _
  have hcoord (i : Fin d) : |proj m i - t i| ≤ euclideanDist d t (proj m) := by
    rw [euclideanDist_def, ← Real.sqrt_sq (abs_nonneg (proj m i - t i)), sq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [show (proj m i - t i) ^ 2 = (t i - proj m i) ^ 2 by ring]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (t j - proj m j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hdiff : |(∑ i : Fin d, proj m i * g i) - ∑ i : Fin d, t i * g i| ≤
      euclideanDist d t (proj m) * G := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin d, (proj m i * g i - t i * g i)|
        ≤ ∑ i : Fin d, |proj m i * g i - t i * g i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |proj m i - t i| * |g i| :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_mul, abs_mul]
      _ ≤ ∑ i : Fin d, euclideanDist d t (proj m) * |g i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
      _ = euclideanDist d t (proj m) * ∑ i : Fin d, |g i| := (Finset.mul_sum _ _ _).symm
      _ ≤ euclideanDist d t (proj m) * G :=
          mul_le_mul_of_nonneg_left (by dsimp only [G]; linarith) (euclideanDist_nonneg d _ _)
  have hpow_le : (1 / √2 : ℝ) ^ m ≤ (1 / √2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by positivity) hr2.le hm
  have hlt : (C + 1) * G * (1 / √2 : ℝ) ^ M < δ := by
    have h := (lt_div_iff₀ (by positivity : 0 < (C + 1) * G)).mp hM
    nlinarith
  rw [Real.dist_eq]
  calc |(∑ i : Fin d, proj m i * g i) - ∑ i : Fin d, t i * g i|
      ≤ (C * (1 / √2 : ℝ) ^ m) * G :=
        hdiff.trans (mul_le_mul_of_nonneg_right hdist_le hG_pos.le)
    _ = (C * G) * (1 / √2 : ℝ) ^ m := by ring
    _ ≤ ((C + 1) * G) * (1 / √2 : ℝ) ^ M :=
        mul_le_mul (by nlinarith) hpow_le (by positivity) (by positivity)
    _ < δ := hlt

private lemma chaining_halfSpace_measure_le {d : ℕ} {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    {u₀ : Fin d → ℝ} (hu₀_sq : ∑ i : Fin d, u₀ i ^ 2 = 1)
    (P : ℕ → Finset ((Fin d → ℝ) × (Fin d → ℝ)))
    (hP_ne : ∀ n, ∀ p ∈ P n, p.2 ≠ p.1) (k : ℕ) :
    let b_pad : ℕ → ℝ := fun m ↦ Real.sqrt (2 * max 0 (Real.log ((2 / ε) * (2 : ℝ) ^ (m + 1))))
    let H_pair : ℕ → ℕ → Set (Fin d → ℝ) := fun n j ↦
      if hj : j < (P n).toList.length then
        let p := (P n).toList[j]
        {g : Fin d → ℝ | α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1 ≤
          ∑ i : Fin d, (p.2 i - p.1 i) * g i}
      else {g : Fin d → ℝ | b_pad (Nat.pair n j) ≤ ∑ i : Fin d, u₀ i * g i}
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        (H_pair (Nat.unpair k).1 (Nat.unpair k).2) ≤
      (if (Nat.unpair k).2 < (P (Nat.unpair k).1).toList.length then
        Real.exp (-α ^ 2 * (2 : ℝ) ^ (Nat.unpair k).1 / 2) else 0) +
      (ε / 2) * (1 / 2 : ℝ) ^ (k + 1) := by
  intro b_pad H_pair; dsimp only [H_pair]; split_ifs with hj
  · set n := (Nat.unpair k).1; set j := (Nat.unpair k).2; set p := (P n).toList[j]
    have hne : p.2 ≠ p.1 := hP_ne n p (Finset.mem_toList.mp (List.getElem_mem hj))
    have hw_ne : (fun i : Fin d ↦ p.2 i - p.1 i) ≠ 0 :=
      fun hsub ↦ hne (funext fun i ↦ sub_eq_zero.mp (congrFun hsub i))
    have hb_nn : 0 ≤ α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1 :=
      mul_nonneg (by positivity) (euclideanDist_nonneg d p.2 p.1)
    have htail := measureReal_halfSpace_pi_gaussianReal_le_exp hw_ne hb_nn
    have hw_sq : ∑ i : Fin d, (p.2 i - p.1 i) ^ 2 = (euclideanDist d p.2 p.1) ^ 2 := by
      rw [euclideanDist_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hd_pos_p : 0 < (euclideanDist d p.2 p.1) ^ 2 := hw_sq ▸ sum_sq_pos_of_ne_zero hw_ne
    have hpow2 : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
      push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    have hexp : -(α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1) ^ 2 /
        (2 * ∑ i : Fin d, (p.2 i - p.1 i) ^ 2) = -α ^ 2 * (2 : ℝ) ^ n / 2 := by
      have hnum : -(α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1) ^ 2 =
          (-α ^ 2 * (2 : ℝ) ^ n) * (euclideanDist d p.2 p.1) ^ 2 := by
        rw [mul_pow, mul_pow, hpow2]; ring
      rw [hnum, hw_sq, mul_div_mul_right _ 2 hd_pos_p.ne']
    rw [hexp] at htail; exact htail.trans (le_add_of_nonneg_right (by positivity))
  · rw [Nat.pair_unpair k]
    have htail := measureReal_halfSpace_pi_gaussianReal_le_exp_of_sum_sq_eq_one hu₀_sq
      (Real.sqrt_nonneg (2 * max 0 (Real.log ((2 / ε) * (2 : ℝ) ^ (k + 1)))))
    have hsq : (b_pad k) ^ 2 = 2 * max 0 (Real.log ((2 / ε) * (2 : ℝ) ^ (k + 1))) :=
      Real.sq_sqrt (by positivity)
    have hpad_le : Real.exp (-(b_pad k) ^ 2 / 2) ≤ (ε / 2) * (1 / 2 : ℝ) ^ (k + 1) := by
      calc Real.exp (-(b_pad k) ^ 2 / 2)
          ≤ Real.exp (-Real.log ((2 / ε) * (2 : ℝ) ^ (k + 1))) :=
            Real.exp_le_exp.mpr
              (by linarith [le_max_right (0 : ℝ) (Real.log ((2 / ε) * 2 ^ (k + 1)))])
        _ = ((2 / ε) * (2 : ℝ) ^ (k + 1))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = (ε / 2) * (1 / 2 : ℝ) ^ (k + 1) := by rw [mul_inv, inv_div, one_div, inv_pow]
    exact (htail.trans hpad_le).trans (le_add_of_nonneg_left le_rfl)

private lemma chaining_active_sum_le {d : ℕ} {ε α : ℝ} {S : ℕ → Finset (Fin d → ℝ)}
    {T' : Set (Fin d → ℝ)} (hS : IsAdmissibleSeq T' S)
    (hα_sum : ∀ K : ℕ,
      ∑ n ∈ Finset.range K, Real.exp (2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2) ≤ ε / 2)
    (P : ℕ → Finset ((Fin d → ℝ) × (Fin d → ℝ)))
    (hP_card : ∀ n,
      (P n).card ≤ (match n with | 0 => ({0} : Finset (Fin d → ℝ)) | m + 1 => S m).card *
        (S n).card) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (if (Nat.unpair k).2 < (P (Nat.unpair k).1).toList.length then
        Real.exp (-α ^ 2 * (2 : ℝ) ^ (Nat.unpair k).1 / 2) else 0) ≤ ε / 2 := by
  let idxSet : Finset ℕ := (Finset.range K).biUnion fun n ↦
    (Finset.range (P n).toList.length).image fun j ↦ Nat.pair n j
  have hsub : ((Finset.range K).filter fun k ↦
      (Nat.unpair k).2 < (P (Nat.unpair k).1).toList.length) ⊆ idxSet := fun k hk ↦ by
    obtain ⟨hkK, hkj⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_biUnion.mpr ⟨(Nat.unpair k).1,
      Finset.mem_range.mpr ((Nat.unpair_left_le k).trans_lt (Finset.mem_range.mp hkK)),
      Finset.mem_image.mpr ⟨(Nat.unpair k).2, Finset.mem_range.mpr hkj, Nat.pair_unpair k⟩⟩
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
      (fun n ↦ (Finset.range (P n).toList.length).image fun j ↦ Nat.pair n j) := by
    intro n₁ _ n₂ _ hne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hm₁; obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hm₂
    exact (Prod.mk.inj (by simpa [Nat.unpair_pair] using congrArg Nat.unpair heq)).1.symm
  rw [← Finset.sum_filter]
  calc ∑ k ∈ (Finset.range K).filter
          (fun k ↦ (Nat.unpair k).2 < (P (Nat.unpair k).1).toList.length),
          Real.exp (-α ^ 2 * (2 : ℝ) ^ (Nat.unpair k).1 / 2)
      ≤ ∑ k ∈ idxSet, Real.exp (-α ^ 2 * (2 : ℝ) ^ (Nat.unpair k).1 / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.exp_nonneg _
    _ = ∑ n ∈ Finset.range K,
          ((P n).toList.length : ℝ) * Real.exp (-α ^ 2 * (2 : ℝ) ^ n / 2) := by
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ by
          simpa [Nat.unpair_pair] using congrArg Nat.unpair heq)]
        simp [Nat.unpair_pair]
    _ ≤ ∑ n ∈ Finset.range K, Real.exp (2 * (2 : ℝ) ^ n - α ^ 2 * (2 : ℝ) ^ n / 2) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcard_le : ((P n).toList.length : ℝ) ≤ Real.exp (2 * (2 : ℝ) ^ n) := by
          rw [Finset.length_toList]
          exact (Nat.cast_le.mpr (hP_card n)).trans (by simpa using card_chain_pairs_le_exp hS 0 n)
        exact (mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
    _ ≤ ε / 2 := hα_sum K

private lemma chaining_inner_le_of_not_mem_cover {d : ℕ} {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {S : ℕ → Finset (Fin d → ℝ)} {t₀ t g : Fin d → ℝ} {proj : ℕ → (Fin d → ℝ)}
    (hproj_mem : ∀ n, proj n ∈ S n) (hproj0 : proj 0 = t₀) (ht₀ : euclideanDist d t₀ 0 ≤ C)
    (hchain : ∀ M, ∑ n ∈ Finset.range M, (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d t (proj n) ≤ C)
    (P : ℕ → Finset ((Fin d → ℝ) × (Fin d → ℝ)))
    (hP_mem : ∀ n a b, a ∈ (match n with | 0 => ({0} : Finset (Fin d → ℝ)) | m + 1 => S m) →
      b ∈ S n → b ≠ a → (a, b) ∈ P n)
    (hout : ∀ n j (hj : j < (P n).toList.length),
      let p := (P n).toList[j]
      ∑ i : Fin d, (p.2 i - p.1 i) * g i <
        α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1) :
    ∑ i : Fin d, t i * g i ≤ 4 * α * C := by
  let ρ : ℕ → Fin d → ℝ := fun m ↦ match m with | 0 => 0 | n + 1 => proj n
  have hstep : ∀ n : ℕ, ∑ i : Fin d, (ρ (n + 1) i - ρ n i) * g i ≤
      α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d (ρ (n + 1)) (ρ n) := fun n ↦ by
    by_cases hne : ρ (n + 1) = ρ n
    · rw [hne]; simp
    · have hρn : ρ n ∈ (match n with | 0 => ({0} : Finset (Fin d → ℝ)) | m + 1 => S m) := by
        cases n with | zero => simp [ρ] | succ m => exact hproj_mem m
      obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp
        (Finset.mem_toList.mpr (hP_mem n (ρ n) (ρ (n + 1)) hρn (hproj_mem n) hne))
      have hlt := hout n j hj; simp only [hpj] at hlt; exact hlt.le
  have htele (m : ℕ) : ∑ i : Fin d, proj m i * g i ≤ 4 * α * C := by
    have htel_eq : ∑ i : Fin d, ρ (m + 1) i * g i =
        ∑ n ∈ Finset.range (m + 1), ∑ i : Fin d, (ρ (n + 1) i - ρ n i) * g i := by
      have hsub (n : ℕ) : ∑ i : Fin d, (ρ (n + 1) i - ρ n i) * g i =
          (∑ i : Fin d, ρ (n + 1) i * g i) - ∑ i : Fin d, ρ n i * g i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
      simp_rw [hsub, Finset.sum_range_sub (fun k ↦ ∑ i : Fin d, ρ k i * g i) (m + 1)]; simp [ρ]
    change ∑ i : Fin d, ρ (m + 1) i * g i ≤ 4 * α * C; rw [htel_eq]
    calc ∑ n ∈ Finset.range (m + 1), ∑ i : Fin d, (ρ (n + 1) i - ρ n i) * g i
        ≤ α * ∑ n ∈ Finset.range (m + 1),
            (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d (ρ (n + 1)) (ρ n) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ by rw [← mul_assoc]; exact hstep n
      _ ≤ α * (4 * C) := mul_le_mul_of_nonneg_left
            (chain_step_sum_le hC ht₀ hproj0 hchain (m + 1)) hα.le
      _ = 4 * α * C := by ring
  have hsingle (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 2) * euclideanDist d t (proj m) ≤ C :=
    (Finset.single_le_sum (f := fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d t (proj n))
      (fun _ _ ↦ mul_nonneg (by positivity) (euclideanDist_nonneg d _ _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hchain (m + 1))
  exact le_of_tendsto (tendsto_inner_of_chaining_bound hC hsingle g) (Eventually.of_forall htele)

/-- **Talagrand's Gaussian Half-Space Covering Theorem (arbitrary `ε > 0`)**:
for every `ε > 0`, there exists a constant `L > 0` depending only on `ε` (independent of `d` and
`T`) such that for every `d : ℕ` and every bounded `T : Set (Fin d → ℝ)` satisfying
`∀ g, 0 ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)` and
`0 < ∫ g, sSup ((fun t ↦ ∑ i, t i * g i) '' T) ∂γ_d`, the upper excursion set
`{g | L * E ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)}` is covered by a sequence
`H : ℕ → Set (Fin d → ℝ)` of closed half-spaces whose standard Gaussian measures sum to at most
`ε`. -/
theorem exists_isClosedHalfSpace_cover_sSup_gaussian_of_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      Bornology.IsBounded T →
      (∀ g : Fin d → ℝ, 0 ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)) →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ ε ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨α, hα4, hα_sum⟩ := exists_alpha_tsum_exp_le hε
  have hα_pos : 0 < α := by linarith
  set B : ℝ := 200000001; set L : ℝ := 4 * α * B + 1
  refine ⟨L, by positivity, fun d T hbdd h0 hpos ↦ ?_⟩
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  set E : ℝ := ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) ∂γ
  have hTne : T.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [E, hempty] at hpos
  have hd_pos : 0 < d := by
    by_contra hd0; obtain rfl : d = 0 := by omega
    have hzero (g : Fin 0 → ℝ) :
        sSup ((fun t : Fin 0 → ℝ ↦ ∑ i : Fin 0, t i * g i) '' T) = 0 := by
      rw [show ((fun t : Fin 0 → ℝ ↦ ∑ i : Fin 0, t i * g i) '' T) = {0} by
        ext y; simp [hTne], csSup_singleton]
    have hE0 : E = 0 := by dsimp only [E]; simp_rw [hzero]; simp
    linarith
  set T' : Set (Fin d → ℝ) := insert (0 : Fin d → ℝ) T
  have h0T' : (0 : Fin d → ℝ) ∈ T' := Set.mem_insert 0 T
  have hT'ne : T'.Nonempty := ⟨0, h0T'⟩
  have hbdd' : Bornology.IsBounded T' := by
    dsimp only [T']; rw [Set.insert_eq]; exact Bornology.isBounded_singleton.union hbdd
  have hsSup_eq (g : Fin d → ℝ) :
      sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T') =
        sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) :=
    le_antisymm (csSup_le (hT'ne.image _) fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸
      (Set.mem_insert_iff.mp ht).elim (fun h ↦ by simpa [h] using h0 g)
        (fun htT ↦ le_csSup (bddAbove_inner_right_image hbdd g) ⟨t, htT, rfl⟩))
      (csSup_le_csSup (bddAbove_inner_right_image hbdd' g) (hTne.image _)
        (Set.image_mono (Set.subset_insert 0 T)))
  have hE_eq : (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T')
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal 1))) = E := by
    rw [pi_gaussianReal_toNNReal_one d]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by
      dsimp only; rw [← inner_comm_image T' g, hsSup_eq])
  have hμ1 : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hwd_eq : weightedEuclideanDist (fun _ : Fin d ↦ (1 : ℝ)) = euclideanDist d :=
    funext fun x ↦ funext fun y ↦ weightedEuclideanDist_one x y
  have hγ_le : gammaFunctional 2 T' (euclideanDist d) ≤ 200000000 * E := by
    have h := gammaFunctional_two_le_integral_sSup_weighted hμ1 hT'ne hbdd'
    rwa [hwd_eq, hE_eq] at h
  have hfin : ennrealGamma 2 T' (fun x y ↦ ENNReal.ofReal (euclideanDist d x y)) ≠ ⊤ := by
    simpa [hwd_eq] using ennrealGamma_two_weighted_ne_top_of_isBounded hμ1 hbdd'
  obtain ⟨S, hS, hS_tsum⟩ := exists_isAdmissibleSeq_tsum_le hT'ne hfin hpos
  let proj : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun n t ↦
    ((S n).exists_min_image (euclideanDist d t) (hS.nonempty n)).choose
  have hproj_mem (n : ℕ) (t : Fin d → ℝ) : proj n t ∈ S n :=
    ((S n).exists_min_image (euclideanDist d t) (hS.nonempty n)).choose_spec.1
  have hproj_min (n : ℕ) (t s : Fin d → ℝ) (hs : s ∈ S n) :
      euclideanDist d t (proj n t) ≤ euclideanDist d t s :=
    ((S n).exists_min_image (euclideanDist d t) (hS.nonempty n)).choose_spec.2 s hs
  have hchain_sum (t : Fin d → ℝ) (ht : t ∈ T') (M : ℕ) :
      ∑ n ∈ Finset.range M, (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d t (proj n t) ≤ B * E := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ B * E)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (euclideanDist_nonneg d _ _)]
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans ((sum_le_tsum (Finset.range M)).trans
      ((hS_tsum t ht).trans (ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith))))
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (le_iInf₂ fun s hs ↦ ENNReal.ofReal_le_ofReal (hproj_min n t s hs)) _
  obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hS.card_zero
  have hproj0_eq (t : Fin d → ℝ) : proj 0 t = t₀ := by
    have hm := hproj_mem 0 t; rwa [ht₀, Finset.mem_singleton] at hm
  have ht₀_norm : euclideanDist d t₀ 0 ≤ B * E := by
    simpa [hproj0_eq 0, euclideanDist_comm d 0 t₀] using hchain_sum 0 h0T' 1
  let R : ℕ → Finset (Fin d → ℝ) := fun k ↦ match k with | 0 => {0} | m + 1 => S m
  let P : ℕ → Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
    fun n ↦ (R n ×ˢ R (n + 1)).filter fun p ↦ p.2 ≠ p.1
  let u₀ : Fin d → ℝ := fun i ↦ if i = ⟨0, hd_pos⟩ then 1 else 0
  have hu₀_sq : ∑ i : Fin d, u₀ i ^ 2 = 1 := by simp [u₀]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h] at hu₀_sq; simp at hu₀_sq
  let b_pad : ℕ → ℝ := fun k ↦ Real.sqrt (2 * max 0 (Real.log ((2 / ε) * (2 : ℝ) ^ (k + 1))))
  let H_pair : ℕ → ℕ → Set (Fin d → ℝ) := fun n j ↦
    if hj : j < (P n).toList.length then
      let p := (P n).toList[j]
      {g : Fin d → ℝ | α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1 ≤
        ∑ i : Fin d, (p.2 i - p.1 i) * g i}
    else {g : Fin d → ℝ | b_pad (Nat.pair n j) ≤ ∑ i : Fin d, u₀ i * g i}
  let H : ℕ → Set (Fin d → ℝ) := fun k ↦ H_pair (Nat.unpair k).1 (Nat.unpair k).2
  have hH_closed (k : ℕ) : IsClosedHalfSpace (H k) := by
    dsimp only [H, H_pair]; split_ifs with hj
    · have hne : ((P (Nat.unpair k).1).toList[(Nat.unpair k).2]).2 ≠
          ((P (Nat.unpair k).1).toList[(Nat.unpair k).2]).1 :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj))).2
      exact ⟨fun i ↦ ((P (Nat.unpair k).1).toList[(Nat.unpair k).2]).2 i -
        ((P (Nat.unpair k).1).toList[(Nat.unpair k).2]).1 i, _,
        fun hsub ↦ hne (funext fun i ↦ sub_eq_zero.mp (congrFun hsub i)), rfl⟩
    · exact ⟨u₀, _, hu₀_ne, rfl⟩
  have hpartial_le (K : ℕ) : ∑ k ∈ Finset.range K, γ.real (H k) ≤ ε := by
    have hact := chaining_active_sum_le hS hα_sum P
      (fun n ↦ (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])) K
    have hpad : ∑ k ∈ Finset.range K, (ε / 2) * (1 / 2 : ℝ) ^ (k + 1) ≤ ε / 2 := by
      have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      calc ∑ k ∈ Finset.range K, (ε / 2) * (1 / 2 : ℝ) ^ (k + 1)
          = (ε / 4) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
        _ ≤ (ε / 4) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left
            (hgeom.summable.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity) (by positivity)
        _ = ε / 2 := by rw [hgeom.tsum_eq]; norm_num; ring
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
      chaining_halfSpace_measure_le hε hα_pos hu₀_sq P (fun _ _ hp ↦ (Finset.mem_filter.mp hp).2) k
    rw [Finset.sum_add_distrib] at hsum_le; linarith
  have hsummable : Summable (fun k : ℕ ↦ γ.real (H k)) :=
    summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) hpartial_le
  have htsum_ennreal : (∑' k : ℕ, γ (H k)) ≤ ENNReal.ofReal ε :=
    ENNReal.tsum_le_of_sum_range_le fun K ↦ by
      have heq : ∑ k ∈ Finset.range K, γ (H k) =
          ENNReal.ofReal (∑ k ∈ Finset.range K, γ.real (H k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (measure_ne_top γ (H k))).symm
      exact heq ▸ ENNReal.ofReal_le_ofReal (hpartial_le K)
  refine ⟨H, hH_closed, fun g hg ↦ ?_, hsummable, hsummable.tsum_le_of_sum_range_le hpartial_le,
    htsum_ennreal⟩
  by_contra hg_not
  have hout : ∀ n j (hj : j < (P n).toList.length),
      let p := (P n).toList[j]
      ∑ i : Fin d, (p.2 i - p.1 i) * g i <
        α * (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanDist d p.2 p.1 := fun n j hj ↦ by
    have hnot : g ∉ H (Nat.pair n j) := fun hm ↦ hg_not (Set.mem_iUnion.mpr ⟨Nat.pair n j, hm⟩)
    simp only [H, Nat.unpair_pair, H_pair, hj, ↓reduceDIte, Set.mem_ofPred, not_le] at hnot
    exact hnot
  have hsSup_le : sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) ≤ 4 * α * B * E :=
    csSup_le (hTne.image _) fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ by
      have h := chaining_inner_le_of_not_mem_cover hα_pos (by positivity : 0 ≤ B * E)
        (fun n ↦ hproj_mem n t) (hproj0_eq t) ht₀_norm (hchain_sum t (Set.mem_insert_of_mem 0 ht))
        P (fun n a b ha hb hne ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩) hout
      linarith
  have hLE_le : L * E ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) := hg
  dsimp only [L] at hLE_le; linarith

private lemma ofReal_one_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]

/-- **Talagrand's Gaussian Half-Space Covering Theorem (`ε = 1 / 2`)**:
there exists an absolute constant `L > 0` such that for every `d : ℕ` and every bounded
`T : Set (Fin d → ℝ)` satisfying `∀ g, 0 ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)` and `0 < E`,
there exists a sequence `H : ℕ → Set (Fin d → ℝ)` of closed half-spaces covering
`{g | L * E ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)}` with `∑' k, γ_d.real (H k) ≤ 1 / 2` and
`∑' k, γ_d (H k) ≤ 1 / 2`. -/
theorem exists_isClosedHalfSpace_cover_sSup_gaussian :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      Bornology.IsBounded T →
      (∀ g : Fin d → ℝ, 0 ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)) →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ 1 / 2 ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 := by
  obtain ⟨L, hL, hcov⟩ := exists_isClosedHalfSpace_cover_sSup_gaussian_of_eps
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨L, hL, fun d T hbdd h0 hpos ↦ ?_⟩
  obtain ⟨H, hH, hsub, hsum, hreal, henn⟩ := hcov d T hbdd h0 hpos
  exact ⟨H, hH, hsub, hsum, hreal, ofReal_one_half ▸ henn⟩

/-- Origin-containing corollary of Talagrand's Gaussian half-space covering theorem: when
`(0 : Fin d → ℝ) ∈ T`, pointwise nonnegativity of `sSup ((fun t ↦ ∑ i, t i * g i) '' T)` holds
automatically. -/
theorem exists_isClosedHalfSpace_cover_sSup_gaussian_of_zero_mem :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      (0 : Fin d → ℝ) ∈ T →
      Bornology.IsBounded T →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ 1 / 2 ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 := by
  obtain ⟨L, hL, hcov⟩ := exists_isClosedHalfSpace_cover_sSup_gaussian
  refine ⟨L, hL, fun d T h0T hbdd hpos ↦ hcov d T hbdd (fun g ↦ ?_) hpos⟩
  simpa using le_csSup (bddAbove_inner_right_image hbdd g) ⟨0, h0T, rfl⟩

/-- Symmetric-set corollary of Talagrand's Gaussian half-space covering theorem: when
`∀ t ∈ T, -t ∈ T` and `0 < E`, pointwise nonnegativity of `sSup ((fun t ↦ ∑ i, t i * g i) '' T)`
holds automatically. -/
theorem exists_isClosedHalfSpace_cover_sSup_gaussian_of_symm :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      Bornology.IsBounded T →
      (∀ t ∈ T, -t ∈ T) →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ 1 / 2 ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 := by
  obtain ⟨L, hL, hcov⟩ := exists_isClosedHalfSpace_cover_sSup_gaussian
  refine ⟨L, hL, fun d T hbdd hsym hpos ↦ ?_⟩
  have hTne : T.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hpos
  obtain ⟨t₀, ht₀⟩ := hTne
  refine hcov d T hbdd (fun g ↦ ?_) hpos
  have hpos_val := le_csSup (bddAbove_inner_right_image hbdd g) ⟨t₀, ht₀, rfl⟩
  have hneg_val : -(∑ i : Fin d, t₀ i * g i) ≤
      sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T) := by
    rw [show -(∑ i : Fin d, t₀ i * g i) = ∑ i : Fin d, (-t₀) i * g i by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    exact le_csSup (bddAbove_inner_right_image hbdd g) ⟨-t₀, hsym t₀ ht₀, rfl⟩
  linarith

/-- Random-vector form of Talagrand's Gaussian half-space covering theorem (arbitrary `ε > 0`)
on any measurable space `(Ω, P)` for `g : Ω → (Fin d → ℝ)` with standard Gaussian product law. -/
theorem exists_isClosedHalfSpace_cover_sSup_of_hasLaw_gaussian_of_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ L > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
      {g : Ω → Fin d → ℝ},
      HasLaw g (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P →
      ∀ T : Set (Fin d → ℝ),
        Bornology.IsBounded T →
        (∀ x : Fin d → ℝ, 0 ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)) →
        0 < (∫ ω : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T) ∂P) →
        ∃ H : ℕ → Set (Fin d → ℝ),
          (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
          {ω : Ω |
            L * (∫ ω' : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω' i) '' T) ∂P) ≤
              sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T)} ⊆
            ⋃ k : ℕ, g ⁻¹' H k ∧
          Summable (fun k : ℕ ↦ P.real (g ⁻¹' H k)) ∧
          (∑' k : ℕ, P.real (g ⁻¹' H k)) ≤ ε ∧
          (∑' k : ℕ, P (g ⁻¹' H k)) ≤ ENNReal.ofReal ε := by
  obtain ⟨L, hL, hcov⟩ := exists_isClosedHalfSpace_cover_sSup_gaussian_of_eps hε
  refine ⟨L, hL, fun {Ω} _ {P d g} hg T hbdd h0 hpos ↦ ?_⟩
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hint_γ := integrable_sSup_inner_pi_gaussianReal hbdd
  have haesm : AEStronglyMeasurable
      (fun x : Fin d → ℝ ↦ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T))
      (Measure.map g P) := by rw [hg.map_eq]; exact hint_γ.aestronglyMeasurable
  have hint_map :
      (∫ ω : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T) ∂P) =
        ∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T) ∂γ := by
    have h := (integral_map hg.aemeasurable haesm).symm; rw [hg.map_eq] at h; exact h
  rw [hint_map] at hpos ⊢
  obtain ⟨H, hH, hsub, hsum, hreal, henn⟩ := hcov d T hbdd h0 hpos
  have hpre_meas (k : ℕ) : P (g ⁻¹' H k) = γ (H k) := by
    rw [← hg.map_eq, Measure.map_apply₀ hg.aemeasurable (hH k).measurableSet.nullMeasurableSet]
  have hpre_real (k : ℕ) : P.real (g ⁻¹' H k) = γ.real (H k) := by
    simp only [Measure.real, hpre_meas k]
  refine ⟨H, hH, fun ω hω ↦ ?_, by simpa [hpre_real] using hsum,
    by simpa [hpre_real] using hreal, by simpa [hpre_meas] using henn⟩
  obtain ⟨k, hgk⟩ := Set.mem_iUnion.mp (hsub hω)
  exact Set.mem_iUnion.mpr ⟨k, hgk⟩

/-- Random-vector form of Talagrand's Gaussian half-space covering theorem (`ε = 1 / 2`). -/
theorem exists_isClosedHalfSpace_cover_sSup_of_hasLaw_gaussian :
    ∃ L > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
      {g : Ω → Fin d → ℝ},
      HasLaw g (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P →
      ∀ T : Set (Fin d → ℝ),
        Bornology.IsBounded T →
        (∀ x : Fin d → ℝ, 0 ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)) →
        0 < (∫ ω : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T) ∂P) →
        ∃ H : ℕ → Set (Fin d → ℝ),
          (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
          {ω : Ω |
            L * (∫ ω' : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω' i) '' T) ∂P) ≤
              sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T)} ⊆
            ⋃ k : ℕ, g ⁻¹' H k ∧
          Summable (fun k : ℕ ↦ P.real (g ⁻¹' H k)) ∧
          (∑' k : ℕ, P.real (g ⁻¹' H k)) ≤ 1 / 2 ∧
          (∑' k : ℕ, P (g ⁻¹' H k)) ≤ 1 / 2 := by
  obtain ⟨L, hL, hcov⟩ := exists_isClosedHalfSpace_cover_sSup_of_hasLaw_gaussian_of_eps
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨L, hL, fun hg T hbdd h0 hpos ↦ ?_⟩
  obtain ⟨H, hH, hsub, hsum, hreal, henn⟩ := hcov hg T hbdd h0 hpos
  exact ⟨H, hH, hsub, hsum, hreal, ofReal_one_half ▸ henn⟩

end HalfSpaceCoverTheorem

/-! ### 3. Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

section NonVacuityAndSharpness

/-- Positive `[Nontrivial]` witness for `IsClosedHalfSpace` on `Fin 2 → ℝ`: the right coordinate
half-plane `{g : Fin 2 → ℝ | 0 ≤ g 0}` is a closed half-space. -/
theorem exists_isClosedHalfSpace_fin_two :
    ∃ H : Set (Fin 2 → ℝ), IsClosedHalfSpace H :=
  ⟨{g : Fin 2 → ℝ | 0 ≤ ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i * g i}, ![1, 0], 0,
    fun h ↦ by have h0 : (![1, 0] : Fin 2 → ℝ) 0 = 0 := congrFun h 0; norm_num at h0, rfl⟩

/-- Negative `[Nontrivial]` witness for `IsClosedHalfSpace` on `Fin 2 → ℝ`: the closed unit ball
`Metric.closedBall 0 1` is nonempty, closed, and convex, yet not a closed half-space. -/
theorem exists_not_isClosedHalfSpace_fin_two :
    ∃ H : Set (Fin 2 → ℝ), H.Nonempty ∧ IsClosed H ∧ ¬ IsClosedHalfSpace H :=
  ⟨Metric.closedBall (0 : Fin 2 → ℝ) 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    Metric.isClosed_closedBall, fun hH ↦ hH.not_isBounded Metric.isBounded_closedBall⟩

private lemma integral_abs_coord_pi_gaussianReal_pos {d : ℕ} (i : Fin d) :
    0 < ∫ g : Fin d → ℝ, |g i| ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
  have heq : ∫ g : Fin d → ℝ, |g i| ∂γ = ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
    have h := integral_map (μ := γ) hmp.measurable.aemeasurable continuous_abs.aestronglyMeasurable
    rw [hmp.map_eq] at h; exact h.symm
  rw [heq]
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have hind_le (x : ℝ) : (Set.Ici (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ≤ |x| := by
    by_cases hx : x ∈ Set.Ici (1 : ℝ)
    · rw [Set.indicator_of_mem hx]
      exact (Set.mem_Ici.mp hx).trans (le_abs_self x)
    · rw [Set.indicator_of_notMem hx]
      exact abs_nonneg x
  have hint_ind : Integrable ((Set.Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hle := integral_mono hint_ind hint_abs hind_le
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at hle
  exact (measureReal_Ici_gaussianReal_pos 1).trans_le hle

/-- Active non-vacuity witness on `Metric.closedBall (0 : Fin 2 → ℝ) 1` simultaneously verifying
all hypotheses of Talagrand's Gaussian half-space covering theorem (`0 ∈ T`,
`Bornology.IsBounded T`, pointwise nonnegativity, and `0 < E`). -/
theorem exists_halfSpace_cover_unit_ball_witness :
    let T : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) 1
    (0 : Fin 2 → ℝ) ∈ T ∧
      Bornology.IsBounded T ∧
      (∀ g : Fin 2 → ℝ, 0 ≤ sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T)) ∧
      0 < ∫ g : Fin 2 → ℝ, sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  intro T
  have h0T : (0 : Fin 2 → ℝ) ∈ T := Metric.mem_closedBall_self zero_le_one
  have hbdd : Bornology.IsBounded T := Metric.isBounded_closedBall
  have h0g (g : Fin 2 → ℝ) :
      0 ≤ sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T) := by
    simpa using le_csSup (bddAbove_inner_right_image hbdd g) ⟨0, h0T, rfl⟩
  have he1 : (![1, 0] : Fin 2 → ℝ) ∈ T := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp
  have he2 : (![-1, 0] : Fin 2 → ℝ) ∈ T := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp
  have habs_le (g : Fin 2 → ℝ) :
      |g 0| ≤ sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T) := by
    rcases le_total 0 (g 0) with hg0 | hg0
    · rw [abs_of_nonneg hg0,
        show g 0 = ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i * g i by rw [Fin.sum_univ_two]; simp]
      exact le_csSup (bddAbove_inner_right_image hbdd g) ⟨![1, 0], he1, rfl⟩
    · rw [abs_of_nonpos hg0,
        show -g 0 = ∑ i : Fin 2, (![-1, 0] : Fin 2 → ℝ) i * g i by rw [Fin.sum_univ_two]; simp]
      exact le_csSup (bddAbove_inner_right_image hbdd g) ⟨![-1, 0], he2, rfl⟩
  set γ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hint_abs : Integrable (fun g : Fin 2 → ℝ ↦ |g 0|) γ₂ := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    exact (hmp.integrable_comp
      (((memLp_id_gaussianReal 1).integrable le_rfl).abs).aestronglyMeasurable).mpr
      (((memLp_id_gaussianReal 1).integrable le_rfl).abs)
  exact ⟨h0T, hbdd, h0g, (integral_abs_coord_pi_gaussianReal_pos 0).trans_le
    (integral_mono hint_abs (integrable_sSup_inner_pi_gaussianReal hbdd) habs_le)⟩

/-- **Sharpness 1 (`0 < E` is necessary)**: for `d = 1` and `T = {0}`, one has `0 ∈ T`,
`Bornology.IsBounded T`, and `∀ g, 0 ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)`, yet `E = 0` and for
every `L > 0` no countable family `H : ℕ → Set (Fin 1 → ℝ)` with `∑' k, γ₁ (H k) ≤ 1 / 2` covers
`{g | L * E ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)} = Set.univ`. -/
theorem not_exists_halfSpace_cover_singleton_zero :
    let T : Set (Fin 1 → ℝ) := {0}
    let γ₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    (0 : Fin 1 → ℝ) ∈ T ∧
      Bornology.IsBounded T ∧
      (∀ g : Fin 1 → ℝ, 0 ≤ sSup ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * g i) '' T)) ∧
      (∫ g : Fin 1 → ℝ, sSup ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * g i) '' T) ∂γ₁) = 0 ∧
      ∀ L > (0 : ℝ), ¬ ∃ H : ℕ → Set (Fin 1 → ℝ),
        {g : Fin 1 → ℝ |
          L * (∫ x : Fin 1 → ℝ, sSup ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * x i) '' T) ∂γ₁) ≤
            sSup ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        (∑' k : ℕ, γ₁ (H k)) ≤ 1 / 2 := by
  intro T γ₁
  have hsSup (g : Fin 1 → ℝ) :
      sSup ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * g i) '' T) = 0 := by
    have himg : ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * g i) '' T) = {0} := by ext y; simp [T]
    rw [himg, csSup_singleton]
  have hE0 :
      (∫ g : Fin 1 → ℝ, sSup ((fun t : Fin 1 → ℝ ↦ ∑ i : Fin 1, t i * g i) '' T) ∂γ₁) = 0 := by
    simp_rw [hsSup]; simp
  refine ⟨Set.mem_singleton 0, Bornology.isBounded_singleton, fun g ↦ by rw [hsSup g], hE0,
    fun L _ ⟨H, hcov, hsum⟩ ↦ ?_⟩
  have huniv : Set.univ ⊆ ⋃ k : ℕ, H k :=
    fun g _ ↦ hcov (by rw [Set.mem_ofPred, hE0, hsSup g, mul_zero])
  have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 := by
    calc (1 : ℝ≥0∞) = γ₁ Set.univ := measure_univ.symm
      _ ≤ γ₁ (⋃ k : ℕ, H k) := measure_mono huniv
      _ ≤ ∑' k : ℕ, γ₁ (H k) := measure_iUnion_le H
      _ ≤ 1 / 2 := hsum
  norm_num at h1

private lemma two_point_sSup_eq {R : ℝ} (g : Fin 2 → ℝ) :
    sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) ''
        ({![R, 1], ![R, -1]} : Set (Fin 2 → ℝ))) =
      R * g 0 + |g 1| := by
  have himg : ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) ''
      ({![R, 1], ![R, -1]} : Set (Fin 2 → ℝ))) =
      {R * g 0 + g 1, R * g 0 - g 1} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.sum_univ_two]
    constructor
    · rintro ⟨t, rfl | rfl, rfl⟩
      · left; simp
      · right; simp [sub_eq_add_neg]
    · rintro (rfl | rfl)
      · exact ⟨![R, 1], Or.inl rfl, by simp⟩
      · exact ⟨![R, -1], Or.inr rfl, by simp [sub_eq_add_neg]⟩
  rw [himg, sSup_pair]
  change max (R * g 0 + g 1) (R * g 0 - g 1) = R * g 0 + |g 1|
  rcases le_total 0 (g 1) with hg1 | hg1
  · rw [abs_of_nonneg hg1, max_eq_left (by linarith)]
  · rw [abs_of_nonpos hg1, max_eq_right (by linarith)]; ring

private lemma two_point_integral_eq (R : ℝ) :
    (∫ g : Fin 2 → ℝ, sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) ''
        ({![R, 1], ![R, -1]} : Set (Fin 2 → ℝ)))
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) =
      ∫ g : Fin 2 → ℝ, |g 1| ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  set γ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  simp_rw [two_point_sSup_eq]
  have hmp0 := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
  have hint0 : Integrable (fun g : Fin 2 → ℝ ↦ g 0) γ₂ :=
    (hmp0.integrable_comp ((memLp_id_gaussianReal 1).integrable le_rfl).aestronglyMeasurable).mpr
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hmean0 : ∫ g : Fin 2 → ℝ, g 0 ∂γ₂ = 0 := by
    have h := integral_map (μ := γ₂) hmp0.measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hmp0.map_eq] at h; simpa using h.symm
  have hmp1 := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1
  have hint1 : Integrable (fun g : Fin 2 → ℝ ↦ |g 1|) γ₂ :=
    (hmp1.integrable_comp
      (((memLp_id_gaussianReal 1).integrable le_rfl).abs).aestronglyMeasurable).mpr
      (((memLp_id_gaussianReal 1).integrable le_rfl).abs)
  rw [integral_add (hint0.const_mul R) hint1, integral_const_mul, hmean0, mul_zero, zero_add]

/-- **Sharpness 2 (`∀ g, 0 ≤ sSup ...` is necessary)**: for every `L > 0`, there exists a finite
2-element set `T ⊆ Fin 2 → ℝ` (`T = {![R, 1], ![R, -1]}`) such that `Bornology.IsBounded T`,
`Integrable (fun g ↦ sSup ((fun t ↦ ∑ i, t i * g i) '' T)) γ₂`, and `0 < E`, yet no sequence
`H : ℕ → Set (Fin 2 → ℝ)` of closed half-spaces with `∑' k, γ₂ (H k) ≤ 1 / 2` covers
`{g | L * E ≤ sSup ((fun t ↦ ∑ i, t i * g i) '' T)}`. -/
theorem exists_two_point_not_exists_halfSpace_cover {L : ℝ} (hL : 0 < L) :
    let γ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    ∃ T : Finset (Fin 2 → ℝ),
      T.card = 2 ∧
      Bornology.IsBounded (T : Set (Fin 2 → ℝ)) ∧
      Integrable
        (fun g : Fin 2 → ℝ ↦ sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' (T : Set _)))
        γ₂ ∧
      0 < (∫ g : Fin 2 → ℝ,
        sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' (T : Set _)) ∂γ₂) ∧
      ¬ ∃ H : ℕ → Set (Fin 2 → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin 2 → ℝ |
          L * (∫ x : Fin 2 → ℝ,
            sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * x i) '' (T : Set _)) ∂γ₂) ≤
            sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' (T : Set _))} ⊆
          ⋃ k : ℕ, H k ∧
        (∑' k : ℕ, γ₂ (H k)) ≤ 1 / 2 := by
  classical
  intro γ₂
  set E : ℝ := ∫ g : Fin 2 → ℝ, |g 1| ∂γ₂
  have hE_pos : 0 < E := integral_abs_coord_pi_gaussianReal_pos 1
  set c : ℝ := L * E
  have hc_pos : 0 < c := mul_pos hL hE_pos
  set δ : ℝ := (gaussianReal 0 1).real (Set.Ici (c + 2))
  have hδ_pos : 0 < δ := measureReal_Ici_gaussianReal_pos (c + 2)
  set R : ℝ := max 1 ((c + 1) / δ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hcR_lt_δ : c / R < δ := by
    have hc1 : c + 1 ≤ R * δ := (div_le_iff₀ hδ_pos).mp (le_max_right _ _)
    exact (div_lt_iff₀ hR_pos).mpr (by linarith [mul_comm R δ])
  let T : Finset (Fin 2 → ℝ) := {![R, 1], ![R, -1]}
  have hne_pts : (![R, 1] : Fin 2 → ℝ) ≠ ![R, -1] := fun h ↦ by
    have h1 := congrFun h 1; norm_num at h1
  have hT_coe : (T : Set (Fin 2 → ℝ)) = {![R, 1], ![R, -1]} := by simp [T]
  have hbdd : Bornology.IsBounded (T : Set (Fin 2 → ℝ)) := T.finite_toSet.isBounded
  have hE_T : (∫ g : Fin 2 → ℝ,
      sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' (T : Set _)) ∂γ₂) = E := by
    rw [hT_coe]; exact two_point_integral_eq R
  refine ⟨T, Finset.card_pair hne_pts, hbdd, integrable_sSup_inner_pi_gaussianReal hbdd,
    hE_T ▸ hE_pos, ?_⟩
  rintro ⟨H, hH, hcov, hsum⟩
  have hunit (k : ℕ) := isClosedHalfSpace_iff_exists_norm_sq_eq_one.mp (hH k)
  let u : ℕ → Fin 2 → ℝ := fun k ↦ (hunit k).choose
  let b : ℕ → ℝ := fun k ↦ (hunit k).choose_spec.choose
  have hu_sq (k : ℕ) : ∑ i : Fin 2, (u k i) ^ 2 = 1 := (hunit k).choose_spec.choose_spec.1
  have hH_eq (k : ℕ) : H k = {g : Fin 2 → ℝ | b k ≤ ∑ i : Fin 2, u k i * g i} :=
    (hunit k).choose_spec.choose_spec.2
  have hu_abs_le (k : ℕ) (i : Fin 2) : |u k i| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, ← hu_sq k]
    exact Finset.single_le_sum (f := fun j : Fin 2 ↦ (u k j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  let p₀ : Fin 2 → ℝ := ![c / R, 0]
  let pPos : Fin 2 → ℝ := ![-1 / R, c + 1]
  let pNeg : Fin 2 → ℝ := ![-1 / R, -(c + 1)]
  have hp₀0 : p₀ 0 = c / R := rfl
  have hp₀1 : p₀ 1 = 0 := rfl
  have hpPos0 : pPos 0 = -1 / R := rfl
  have hpPos1 : pPos 1 = c + 1 := rfl
  have hpNeg0 : pNeg 0 = -1 / R := rfl
  have hpNeg1 : pNeg 1 = -(c + 1) := rfl
  have hp₀_mem : p₀ ∈ ⋃ k : ℕ, H k := by
    apply hcov; rw [Set.mem_ofPred, hE_T, hT_coe, two_point_sSup_eq, hp₀0, hp₀1]
    simp [c, mul_div_cancel₀ _ hR_pos.ne']
  have hpPos_mem : pPos ∈ ⋃ k : ℕ, H k := by
    apply hcov; rw [Set.mem_ofPred, hE_T, hT_coe, two_point_sSup_eq, hpPos0, hpPos1]
    have habs : |c + 1| = c + 1 := abs_of_pos (by linarith)
    have hmul : R * (-1 / R) = -1 := by field_simp [hR_pos.ne']
    rw [hmul, habs]; dsimp only [c]; linarith
  have hpNeg_mem : pNeg ∈ ⋃ k : ℕ, H k := by
    apply hcov; rw [Set.mem_ofPred, hE_T, hT_coe, two_point_sSup_eq, hpNeg0, hpNeg1]
    have habs : |-(c + 1)| = c + 1 := by rw [abs_neg, abs_of_pos (by linarith)]
    have hmul : R * (-1 / R) = -1 := by field_simp [hR_pos.ne']
    rw [hmul, habs]; dsimp only [c]; linarith
  obtain ⟨a, ha_p₀⟩ := Set.mem_iUnion.mp hp₀_mem
  have hγa_le : γ₂.real (H a) ≤ 1 / 2 := by
    have hsing : ∑ i ∈ ({a} : Finset ℕ), γ₂ (H i) = γ₂ (H a) := Finset.sum_singleton _ _
    have ha_enn : γ₂ (H a) ≤ 1 / 2 :=
      (hsing ▸ sum_le_tsum ({a} : Finset ℕ)).trans hsum
    have h := ENNReal.toReal_mono (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤) ha_enn
    simpa [Measure.real] using h
  have hba_nn : 0 ≤ b a :=
    nonneg_of_measureReal_halfSpace_pi_gaussianReal_le_half (hu_sq a) (hH_eq a ▸ hγa_le)
  have hp₀_ineq : b a ≤ u a 0 * (c / R) := by
    rw [hH_eq a, Set.mem_ofPred, Fin.sum_univ_two, hp₀0, hp₀1, mul_zero, add_zero] at ha_p₀
    exact ha_p₀
  have hba_le : b a ≤ c / R :=
    hp₀_ineq.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hu_abs_le a 0))
      (by positivity)).trans_eq (one_mul _))
  have hγa_ge : 1 / 2 - c / R ≤ γ₂.real (H a) := by
    rw [hH_eq a, measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one (hu_sq a) (b a)]
    exact (sub_le_sub_left hba_le (1 / 2)).trans (half_sub_le_measureReal_Ici_gaussianReal hba_nn)
  have hnot_both : ¬ (pPos ∈ H a ∧ pNeg ∈ H a) := by
    rintro ⟨hplus, hminus⟩
    rw [hH_eq a, Set.mem_ofPred, Fin.sum_univ_two, hpPos0, hpPos1] at hplus
    rw [hH_eq a, Set.mem_ofPred, Fin.sum_univ_two, hpNeg0, hpNeg1] at hminus
    have hsum2 : 2 * b a ≤ 2 * (-(u a 0 / R)) :=
      calc 2 * b a = b a + b a := two_mul _
        _ ≤ (u a 0 * (-1 / R) + u a 1 * (c + 1)) +
              (u a 0 * (-1 / R) + u a 1 * -(c + 1)) := add_le_add hplus hminus
        _ = 2 * (-(u a 0 / R)) := by ring
    have hba_neg : b a ≤ -(u a 0 / R) := by linarith
    have hu0_nonneg : 0 ≤ u a 0 := by
      have hcR_pos : 0 < c / R := div_pos hc_pos hR_pos
      nlinarith [hba_nn, hp₀_ineq]
    have hu0_nonpos : u a 0 ≤ 0 := by
      have hR_inv : 0 < 1 / R := div_pos one_pos hR_pos
      have heq : -(u a 0 / R) = -u a 0 * (1 / R) := by ring
      nlinarith [hba_nn, hba_neg, heq]
    have hu0_zero : u a 0 = 0 := le_antisymm hu0_nonpos hu0_nonneg
    have hba_zero : b a = 0 := le_antisymm (by simpa [hu0_zero] using hba_neg) hba_nn
    rw [hu0_zero, hba_zero] at hplus hminus
    have hu1_zero : u a 1 = 0 := by nlinarith [hc_pos]
    have hsq_a := hu_sq a
    rw [Fin.sum_univ_two, hu0_zero, hu1_zero] at hsq_a; norm_num at hsq_a
  have hex_other : ∃ q : Fin 2 → ℝ, q ∈ ⋃ k : ℕ, H k ∧ q ∉ H a ∧ |q 0| ≤ 1 ∧ |q 1| = c + 1 := by
    by_cases hp : pPos ∈ H a
    · refine ⟨pNeg, hpNeg_mem, fun hm ↦ hnot_both ⟨hp, hm⟩, ?_, ?_⟩
      · rw [hpNeg0, neg_div, abs_neg, abs_div, abs_one, abs_of_pos hR_pos]
        exact div_le_one_of_le₀ hR1 hR_pos.le
      · rw [hpNeg1, abs_neg]; exact abs_of_pos (by linarith)
    · refine ⟨pPos, hpPos_mem, hp, ?_, ?_⟩
      · rw [hpPos0, neg_div, abs_neg, abs_div, abs_one, abs_of_pos hR_pos]
        exact div_le_one_of_le₀ hR1 hR_pos.le
      · rw [hpPos1]; exact abs_of_pos (by linarith)
  obtain ⟨q, hq_mem, hq_not_a, hq0, hq1⟩ := hex_other
  obtain ⟨k, hk_q⟩ := Set.mem_iUnion.mp hq_mem
  have hka : k ≠ a := fun heq ↦ hq_not_a (heq ▸ hk_q)
  have hbk_le : b k ≤ c + 2 := by
    rw [hH_eq k, Set.mem_ofPred, Fin.sum_univ_two] at hk_q
    calc b k ≤ u k 0 * q 0 + u k 1 * q 1 := hk_q
      _ ≤ |u k 0 * q 0| + |u k 1 * q 1| := (le_abs_self _).trans (abs_add_le _ _)
      _ = |u k 0| * |q 0| + |u k 1| * |q 1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * (c + 1) := (add_le_add
          (mul_le_mul (hu_abs_le k 0) hq0 (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right (hu_abs_le k 1) (abs_nonneg _))).trans_eq (by rw [hq1])
      _ = c + 2 := by ring
  have hγk_ge : δ ≤ γ₂.real (H k) := by
    rw [hH_eq k, measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one (hu_sq k) (b k)]
    exact measureReal_mono (Set.Ici_subset_Ici.mpr hbk_le)
  have hpair_le : γ₂.real (H a) + γ₂.real (H k) ≤ 1 / 2 := by
    have hpair : ∑ i ∈ ({a, k} : Finset ℕ), γ₂ (H i) = γ₂ (H a) + γ₂ (H k) :=
      Finset.sum_pair hka.symm
    have henn : γ₂ (H a) + γ₂ (H k) ≤ 1 / 2 := by
      rw [← hpair]
      exact (sum_le_tsum ({a, k} : Finset ℕ)).trans hsum
    have h := ENNReal.toReal_mono (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤) henn
    rw [ENNReal.toReal_add (measure_ne_top γ₂ (H a)) (measure_ne_top γ₂ (H k)),
      show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num] at h
    exact h
  linarith

end NonVacuityAndSharpness

end ProbabilityTheory
