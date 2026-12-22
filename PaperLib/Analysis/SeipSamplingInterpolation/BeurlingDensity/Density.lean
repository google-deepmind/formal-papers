module

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Planar Beurling Densities and Invariance Laws

Lower and upper planar Beurling densities `D⁻(Λ)` and `D⁺(Λ)` defined via minimum and maximum
closed-disk point counts, their guarded `Filter.atTop` comparison criteria, monotonicity, and
invariance/covariance under translations, dilations, rotations, finite perturbations, and bounded
displacements.

## Main declarations

- `Complex.minDiskCount`, `Complex.maxDiskCount`, `Complex.lowerBeurlingDensity`,
  `Complex.upperBeurlingDensity`: planar closed-disk counting functions and lower/upper Beurling
  densities.
- `Complex.HasBoundedDiskCounts.exists_ratio_bound_on_Ici_one`,
  `Complex.HasBoundedDiskCounts.le_lowerBeurlingDensity_of_eventually_le`,
  `Complex.HasBoundedDiskCounts.upperBeurlingDensity_le_of_eventually_le`: guarded `Filter.atTop`
  bounds and shifted-quadratic comparison laws.
- `Complex.lowerBeurlingDensity_mono`, `Complex.upperBeurlingDensity_mono`,
  `Complex.lowerBeurlingDensity_image_add_right`, `Complex.lowerBeurlingDensity_image_mul_left`,
  `Complex.lowerBeurlingDensity_union_finite`, `Complex.lowerBeurlingDensity_diff_finite`,
  `Complex.lowerBeurlingDensity_eq_of_bounded_displacement`,
  `Complex.upperBeurlingDensity_eq_of_bounded_displacement`: monotonicity, affine/rotation,
  finite-perturbation, and bounded-displacement laws.

## References

* Trevor Camper, Mishko Mitkovski, *A Semi-Classical Szegő-type Limit Theorem for Toeplitz
  Operators*, arXiv:2411.19298 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-- Minimum closed-disk point count `n⁻(Λ, r) = inf_{z ∈ ℂ} #(Λ ∩ closedBall z r)`. -/
noncomputable def minDiskCount (Λ : Set ℂ) (r : ℝ) : ℕ :=
  sInf ((fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ)

/-- Maximum closed-disk point count `n⁺(Λ, r) = sup_{z ∈ ℂ} #(Λ ∩ closedBall z r)`. -/
noncomputable def maxDiskCount (Λ : Set ℂ) (r : ℝ) : ℕ :=
  sSup ((fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ)

/-- Definitional equation for `Complex.minDiskCount`. -/
lemma minDiskCount_def (Λ : Set ℂ) (r : ℝ) :
    minDiskCount Λ r = sInf ((fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ) := rfl

/-- Definitional equation for `Complex.maxDiskCount`. -/
lemma maxDiskCount_def (Λ : Set ℂ) (r : ℝ) :
    maxDiskCount Λ r = sSup ((fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ) := rfl

/-- Lower planar Beurling density `D⁻(Λ) = liminf_{r → ∞} n⁻(Λ, r) / (π r²)`. -/
noncomputable def lowerBeurlingDensity (Λ : Set ℂ) : ℝ :=
  liminf (fun r : ℝ ↦ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) atTop

/-- Upper planar Beurling density `D⁺(Λ) = limsup_{r → ∞} n⁺(Λ, r) / (π r²)`. -/
noncomputable def upperBeurlingDensity (Λ : Set ℂ) : ℝ :=
  limsup (fun r : ℝ ↦ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) atTop

/-- Definitional equation for `Complex.lowerBeurlingDensity`. -/
lemma lowerBeurlingDensity_def (Λ : Set ℂ) :
    lowerBeurlingDensity Λ =
      liminf (fun r : ℝ ↦ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) atTop := rfl

/-- Definitional equation for `Complex.upperBeurlingDensity`. -/
lemma upperBeurlingDensity_def (Λ : Set ℂ) :
    upperBeurlingDensity Λ =
      limsup (fun r : ℝ ↦ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) atTop := rfl

/-- The minimum closed-disk count bounds `(Λ ∩ closedBall z r).ncard` from below for all `z`. -/
lemma minDiskCount_le_ncard (Λ : Set ℂ) (r : ℝ) (z : ℂ) :
    minDiskCount Λ r ≤ (Λ ∩ closedBall z r).ncard := Nat.sInf_le ⟨z, mem_univ z, rfl⟩

/-- Characterization of `k ≤ minDiskCount Λ r` via uniform closed-disk lower bounds. -/
lemma le_minDiskCount_iff {Λ : Set ℂ} {r : ℝ} {k : ℕ} :
    k ≤ minDiskCount Λ r ↔ ∀ z : ℂ, k ≤ (Λ ∩ closedBall z r).ncard := by
  rw [minDiskCount_def, le_csInf_iff (OrderBot.bddBelow _) (univ_nonempty.image _)]; simp

private lemma bddAbove_diskCount_image {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {r : ℝ}
    (hr : 0 < r) : BddAbove ((fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ) :=
  let ⟨K, hK⟩ := hΛ.forall_radius hr; ⟨K, by rintro _ ⟨z, -, rfl⟩; exact (hK z).2⟩

/-- Under `HasBoundedDiskCounts Λ`, `(Λ ∩ closedBall z r).ncard ≤ maxDiskCount Λ r` for `r > 0`. -/
lemma ncard_le_maxDiskCount {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {r : ℝ} (hr : 0 < r)
    (z : ℂ) : (Λ ∩ closedBall z r).ncard ≤ maxDiskCount Λ r :=
  le_csSup (bddAbove_diskCount_image hΛ hr) ⟨z, mem_univ z, rfl⟩

/-- Characterization of `maxDiskCount Λ r ≤ k` via uniform closed-disk upper bounds. -/
lemma maxDiskCount_le_iff {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {r : ℝ} (hr : 0 < r)
    {k : ℕ} : maxDiskCount Λ r ≤ k ↔ ∀ z : ℂ, (Λ ∩ closedBall z r).ncard ≤ k := by
  rw [maxDiskCount_def, csSup_le_iff (bddAbove_diskCount_image hΛ hr) (univ_nonempty.image _)]
  simp

/-- Ordering `minDiskCount Λ r ≤ maxDiskCount Λ r` under `HasBoundedDiskCounts Λ` for `r > 0`. -/
lemma minDiskCount_le_maxDiskCount {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {r : ℝ}
    (hr : 0 < r) : minDiskCount Λ r ≤ maxDiskCount Λ r :=
  (minDiskCount_le_ncard Λ r 0).trans (ncard_le_maxDiskCount hΛ hr 0)

/-- Monotonicity of `minDiskCount` with respect to set inclusion. -/
lemma minDiskCount_mono_set {Λ Γ : Set ℂ} (hsub : Λ ⊆ Γ) (hΓ : HasBoundedDiskCounts Γ)
    (r : ℝ) : minDiskCount Λ r ≤ minDiskCount Γ r :=
  le_minDiskCount_iff.mpr fun z ↦ (minDiskCount_le_ncard Λ r z).trans
    (Set.ncard_le_ncard (inter_subset_inter_left _ hsub) (hΓ.finite_inter_closedBall z r))

/-- Monotonicity of `maxDiskCount` with respect to set inclusion for `r > 0`. -/
lemma maxDiskCount_mono_set {Λ Γ : Set ℂ} (hsub : Λ ⊆ Γ) (hΓ : HasBoundedDiskCounts Γ)
    {r : ℝ} (hr : 0 < r) : maxDiskCount Λ r ≤ maxDiskCount Γ r :=
  (maxDiskCount_le_iff (hΓ.subset hsub) hr).mpr fun z ↦
    (Set.ncard_le_ncard (inter_subset_inter_left _ hsub)
      (hΓ.finite_inter_closedBall z r)).trans (ncard_le_maxDiskCount hΓ hr z)

/-- Uniform upper bound on `[1, ∞)` for the lower and upper Beurling counting ratios under
`HasBoundedDiskCounts Λ`. -/
theorem HasBoundedDiskCounts.exists_ratio_bound_on_Ici_one {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      0 ≤ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) ∧
      (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) ≤ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) ∧
      (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) ≤ C := by
  obtain ⟨K, hK⟩ := hΛ.forall_radius zero_lt_one
  obtain ⟨S, _, hunion, hsep⟩ := exists_disjoint_iUnion_of_ncard_closedBall_le zero_lt_one hK
  have hUD : ∀ j : Fin K, IsUniformlyDiscreteWith 1 (S j) :=
    fun j ↦ ⟨zero_lt_one, fun x hx y hy hxy ↦ (hsep j hx hy hxy).le⟩
  refine ⟨9 * (K : ℝ) / Real.pi, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hpi_r2 : 0 < Real.pi * r ^ 2 := by positivity
  refine ⟨by positivity, div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (minDiskCount_le_maxDiskCount hΛ hr_pos)) hpi_r2.le, ?_⟩
  have hall : ∀ z : ℂ, (Λ ∩ closedBall z r).ncard ≤ ⌊9 * (K : ℝ) * r ^ 2⌋₊ := fun z ↦ by
    refine Nat.le_floor ((hunion ▸ (ncard_iUnion_inter_closedBall_le hUD z hr_pos.le).2).trans ?_)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm] using
      (Finset.sum_le_sum fun _ (_ : _ ∈ Finset.univ (α := Fin K)) ↦
        (by nlinarith : (2 * r / 1 + 1) ^ 2 ≤ 9 * r ^ 2))
  exact (div_le_iff₀ hpi_r2).mpr (((Nat.cast_le.mpr ((maxDiskCount_le_iff hΛ hr_pos).mpr
    hall)).trans (Nat.floor_le (by positivity))).trans_eq (by field_simp [Real.pi_pos.ne']))

private lemma nonneg_nat_div_pi_sq (f : ℝ → ℕ) (r : ℝ) :
    (0 : ℝ) ≤ (f r : ℝ) / (Real.pi * r ^ 2) :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg Real.pi_pos.le (sq_nonneg r))

/-- Upper boundedness along `atTop` of `r ↦ minDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isBoundedUnder_le_minDiskCount_ratio {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) :
    IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  let ⟨C, _, hC⟩ := hΛ.exists_ratio_bound_on_Ici_one
  isBoundedUnder_of_eventually_le (a := C)
    ((eventually_ge_atTop 1).mono fun r hr ↦ (hC r hr).2.1.trans (hC r hr).2.2)

/-- Lower boundedness along `atTop` of `r ↦ minDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio (Λ : Set ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (fun r : ℝ ↦ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (nonneg_nat_div_pi_sq (minDiskCount Λ)))

/-- Coboundedness from above along `atTop` of `r ↦ minDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isCoboundedUnder_ge_minDiskCount_ratio {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun r : ℝ ↦ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  hΛ.isBoundedUnder_le_minDiskCount_ratio.isCobounded_flip

/-- Coboundedness from below along `atTop` of `r ↦ minDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isCoboundedUnder_le_minDiskCount_ratio (Λ : Set ℂ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ).isCobounded_flip

/-- Upper boundedness along `atTop` of `r ↦ maxDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isBoundedUnder_le_maxDiskCount_ratio {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) :
    IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  let ⟨C, _, hC⟩ := hΛ.exists_ratio_bound_on_Ici_one
  isBoundedUnder_of_eventually_le (a := C) ((eventually_ge_atTop 1).mono fun r hr ↦ (hC r hr).2.2)

/-- Lower boundedness along `atTop` of `r ↦ maxDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isBoundedUnder_ge_maxDiskCount_ratio (Λ : Set ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (fun r : ℝ ↦ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (nonneg_nat_div_pi_sq (maxDiskCount Λ)))

/-- Coboundedness from below along `atTop` of `r ↦ maxDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isCoboundedUnder_le_maxDiskCount_ratio (Λ : Set ℂ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  (HasBoundedDiskCounts.isBoundedUnder_ge_maxDiskCount_ratio Λ).isCobounded_flip

/-- Coboundedness from above along `atTop` of `r ↦ maxDiskCount Λ r / (π r²)`. -/
lemma HasBoundedDiskCounts.isCoboundedUnder_ge_maxDiskCount_ratio {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun r : ℝ ↦ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :=
  hΛ.isBoundedUnder_le_maxDiskCount_ratio.isCobounded_flip

/-- Eventual lower bound criterion for `lowerBeurlingDensity` under `HasBoundedDiskCounts`. -/
theorem le_lowerBeurlingDensity_of_eventually {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {c : ℝ}
    (h : ∀ᶠ r in atTop, c ≤ (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :
    c ≤ lowerBeurlingDensity Λ :=
  le_liminf_of_le hΛ.isCoboundedUnder_ge_minDiskCount_ratio h

/-- Eventual upper bound criterion for `lowerBeurlingDensity` under `HasBoundedDiskCounts`. -/
theorem lowerBeurlingDensity_le_of_eventually {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {c : ℝ}
    (h : ∀ᶠ r in atTop, (minDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) ≤ c) :
    lowerBeurlingDensity Λ ≤ c :=
  (liminf_le_iff hΛ.isCoboundedUnder_ge_minDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ)).mpr fun _ hy ↦
    (h.mono fun _ hr ↦ hr.trans_lt hy).frequently

/-- Eventual upper bound criterion for `upperBeurlingDensity` under `HasBoundedDiskCounts`. -/
theorem upperBeurlingDensity_le_of_eventually {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {c : ℝ}
    (h : ∀ᶠ r in atTop, (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) ≤ c) :
    upperBeurlingDensity Λ ≤ c :=
  (limsup_le_iff (HasBoundedDiskCounts.isCoboundedUnder_le_maxDiskCount_ratio Λ)
    hΛ.isBoundedUnder_le_maxDiskCount_ratio).mpr fun _ hy ↦ h.mono fun _ hr ↦ hr.trans_lt hy

/-- Eventual lower bound criterion for `upperBeurlingDensity` under `HasBoundedDiskCounts`. -/
theorem le_upperBeurlingDensity_of_eventually {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) {c : ℝ}
    (h : ∀ᶠ r in atTop, c ≤ (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2)) :
    c ≤ upperBeurlingDensity Λ :=
  le_limsup_of_frequently_le h.frequently hΛ.isBoundedUnder_le_maxDiskCount_ratio

/-- Centered closed-disk comparison for `lowerBeurlingDensity`: under `HasBoundedDiskCounts Λ`,
the centered ratio `#(Λ ∩ closedBall 0 r) / (π r²)` is bounded and cobounded at `atTop`, and its
`liminf` dominates `lowerBeurlingDensity Λ`. -/
theorem lowerBeurlingDensity_le_liminf_closedBall_zero {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) :
    IsBoundedUnder (· ≤ ·) atTop
        (fun r ↦ ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) / (Real.pi * r ^ 2)) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun r ↦ ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) / (Real.pi * r ^ 2)) ∧
      IsBoundedUnder (· ≥ ·) atTop
        (fun r ↦ ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) / (Real.pi * r ^ 2)) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun r ↦ ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) / (Real.pi * r ^ 2)) ∧
      lowerBeurlingDensity Λ ≤ liminf
        (fun r ↦ ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) / (Real.pi * r ^ 2)) atTop := by
  obtain ⟨C, _, hC⟩ := hΛ.exists_ratio_bound_on_Ici_one
  have hb_le : IsBoundedUnder (· ≤ ·) atTop
      (fun r : ℝ ↦ ((Λ ∩ closedBall (0 : ℂ) r).ncard : ℝ) / (Real.pi * r ^ 2)) :=
    isBoundedUnder_of_eventually_le (a := C) ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ncard_le_maxDiskCount hΛ (zero_lt_one.trans_le hr) 0))
        (by positivity)).trans (hC r hr).2.2)
  have hb_ge := isBoundedUnder_of_eventually_ge (f := atTop)
    (Eventually.of_forall (nonneg_nat_div_pi_sq fun r ↦ (Λ ∩ closedBall (0 : ℂ) r).ncard))
  refine ⟨hb_le, hb_ge.isCobounded_flip, hb_ge, hb_le.isCobounded_flip, liminf_le_liminf
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (minDiskCount_le_ncard Λ r 0)) (by positivity))
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ) hb_le.isCobounded_flip⟩

/-- Lower planar Beurling density is non-negative for sets with bounded closed-disk counts. -/
theorem lowerBeurlingDensity_nonneg {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) :
    0 ≤ lowerBeurlingDensity Λ :=
  le_lowerBeurlingDensity_of_eventually hΛ
    (Eventually.of_forall (nonneg_nat_div_pi_sq (minDiskCount Λ)))

/-- `lowerBeurlingDensity Λ ≤ upperBeurlingDensity Λ` under `HasBoundedDiskCounts Λ`. -/
theorem lowerBeurlingDensity_le_upperBeurlingDensity {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) :
    lowerBeurlingDensity Λ ≤ upperBeurlingDensity Λ :=
  (liminf_le_limsup hΛ.isBoundedUnder_le_minDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ)).trans
    (limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (minDiskCount_le_maxDiskCount hΛ hr))
        (by positivity))
      (HasBoundedDiskCounts.isCoboundedUnder_le_minDiskCount_ratio Λ)
      hΛ.isBoundedUnder_le_maxDiskCount_ratio)

/-- Monotonicity of `lowerBeurlingDensity` under set inclusion. -/
theorem lowerBeurlingDensity_mono {Λ Γ : Set ℂ} (hsub : Λ ⊆ Γ) (hΓ : HasBoundedDiskCounts Γ) :
    lowerBeurlingDensity Λ ≤ lowerBeurlingDensity Γ :=
  liminf_le_liminf ((eventually_gt_atTop (0 : ℝ)).mono fun r _ ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (minDiskCount_mono_set hsub hΓ r)) (by positivity))
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ)
    hΓ.isCoboundedUnder_ge_minDiskCount_ratio

/-- Monotonicity of `upperBeurlingDensity` under set inclusion. -/
theorem upperBeurlingDensity_mono {Λ Γ : Set ℂ} (hsub : Λ ⊆ Γ) (hΓ : HasBoundedDiskCounts Γ) :
    upperBeurlingDensity Λ ≤ upperBeurlingDensity Γ :=
  limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxDiskCount_mono_set hsub hΓ hr)) (by positivity))
    (HasBoundedDiskCounts.isCoboundedUnder_le_maxDiskCount_ratio Λ)
    hΓ.isBoundedUnder_le_maxDiskCount_ratio

private lemma image_add_right_inter_closedBall (Λ : Set ℂ) (w z : ℂ) (r : ℝ) :
    ((· + w) '' Λ) ∩ closedBall z r = (· + w) '' (Λ ∩ closedBall (z - w) r) := by
  ext u; simp only [mem_inter_iff, mem_image, mem_closedBall, dist_eq_norm]
  exact ⟨fun ⟨⟨x, hx, hu⟩, hd⟩ ↦ ⟨x, ⟨hx,
      (congrArg norm (by ring : x - (z - w) = x + w - z)).trans_le (hu.symm ▸ hd)⟩, hu⟩,
    fun ⟨x, ⟨hx, hd⟩, hu⟩ ↦ ⟨⟨x, hx, hu⟩,
      hu ▸ (congrArg norm (by ring : x + w - z = x - (z - w))).trans_le hd⟩⟩

private lemma image_mul_left_inter_closedBall (Λ : Set ℂ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) (r : ℝ) :
    ((a * ·) '' Λ) ∩ closedBall z r = (a * ·) '' (Λ ∩ closedBall (a⁻¹ * z) (r / ‖a‖)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hn (x : ℂ) : ‖x - a⁻¹ * z‖ * ‖a‖ = ‖a * x - z‖ := by
    rw [← norm_mul]
    exact congrArg norm (by calc (x - a⁻¹ * z) * a = a * x - a * (a⁻¹ * z) := by ring
      _ = a * x - z := by rw [mul_inv_cancel_left₀ ha])
  ext u; simp only [mem_inter_iff, mem_image, mem_closedBall, dist_eq_norm]
  exact ⟨fun ⟨⟨x, hx, hu⟩, hd⟩ ↦
      ⟨x, ⟨hx, (le_div_iff₀ ha_pos).mpr ((hn x).trans_le (hu.symm ▸ hd))⟩, hu⟩,
    fun ⟨x, ⟨hx, hd⟩, hu⟩ ↦ ⟨⟨x, hx, hu⟩, hu ▸ (hn x).symm.trans_le ((le_div_iff₀ ha_pos).mp hd)⟩⟩

/-- Closed-disk counts are preserved under right planar translations. -/
theorem HasBoundedDiskCounts.image_add_right {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) (w : ℂ) :
    HasBoundedDiskCounts ((· + w) '' Λ) := by
  obtain ⟨r, hr, K, hK⟩ := hΛ
  refine ⟨r, hr, K, fun z ↦ ?_⟩
  rw [image_add_right_inter_closedBall]
  exact ⟨(hK (z - w)).1.image _,
    (Set.ncard_image_of_injective _ (add_left_injective w)).trans_le (hK (z - w)).2⟩

/-- Closed-disk counts are preserved under left planar translations. -/
theorem HasBoundedDiskCounts.image_add_left {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) (w : ℂ) :
    HasBoundedDiskCounts ((w + ·) '' Λ) := by simpa [add_comm] using hΛ.image_add_right w

/-- Closed-disk counts are preserved under nonzero complex dilations. -/
theorem HasBoundedDiskCounts.image_mul_left {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    {a : ℂ} (ha : a ≠ 0) : HasBoundedDiskCounts ((a * ·) '' Λ) := by
  obtain ⟨r, hr, K, hK⟩ := hΛ
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨‖a‖ * r, mul_pos ha_pos hr, K, fun z ↦ ?_⟩
  rw [image_mul_left_inter_closedBall Λ ha z (‖a‖ * r), mul_div_cancel_left₀ r ha_pos.ne']
  exact ⟨(hK (a⁻¹ * z)).1.image _,
    (Set.ncard_image_of_injective _ (mul_right_injective₀ ha)).trans_le (hK (a⁻¹ * z)).2⟩

private lemma diskCount_image_add_right_set (Λ : Set ℂ) (w : ℂ) (r : ℝ) :
    ((fun z : ℂ ↦ (((· + w) '' Λ) ∩ closedBall z r).ncard) '' univ) =
      ((fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ) := by
  ext n; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z - w, by rw [image_add_right_inter_closedBall,
      Set.ncard_image_of_injective _ (add_left_injective w)] at hz; exact hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z + w, by rw [image_add_right_inter_closedBall, add_sub_cancel_right,
      Set.ncard_image_of_injective _ (add_left_injective w), hz]⟩⟩

/-- Translation invariance of `lowerBeurlingDensity` on the right. -/
theorem lowerBeurlingDensity_image_add_right (Λ : Set ℂ) (w : ℂ) :
    lowerBeurlingDensity ((· + w) '' Λ) = lowerBeurlingDensity Λ := by
  simp only [lowerBeurlingDensity_def, minDiskCount_def, diskCount_image_add_right_set]

/-- Translation invariance of `lowerBeurlingDensity` on the left. -/
lemma lowerBeurlingDensity_image_add_left (Λ : Set ℂ) (w : ℂ) :
    lowerBeurlingDensity ((w + ·) '' Λ) = lowerBeurlingDensity Λ := by
  simpa only [add_comm] using lowerBeurlingDensity_image_add_right Λ w

/-- Translation invariance of `upperBeurlingDensity` on the right. -/
theorem upperBeurlingDensity_image_add_right (Λ : Set ℂ) (w : ℂ) :
    upperBeurlingDensity ((· + w) '' Λ) = upperBeurlingDensity Λ := by
  simp only [upperBeurlingDensity_def, maxDiskCount_def, diskCount_image_add_right_set]

/-- Translation invariance of `upperBeurlingDensity` on the left. -/
lemma upperBeurlingDensity_image_add_left (Λ : Set ℂ) (w : ℂ) :
    upperBeurlingDensity ((w + ·) '' Λ) = upperBeurlingDensity Λ := by
  simpa only [add_comm] using upperBeurlingDensity_image_add_right Λ w

private lemma diskCount_image_mul_left_set (Λ : Set ℂ) {a : ℂ} (ha : a ≠ 0) (r : ℝ) :
    ((fun z : ℂ ↦ (((a * ·) '' Λ) ∩ closedBall z r).ncard) '' univ) =
      ((fun z : ℂ ↦ (Λ ∩ closedBall z (r / ‖a‖)).ncard) '' univ) := by
  ext n; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨a⁻¹ * z, by rw [image_mul_left_inter_closedBall Λ ha,
      Set.ncard_image_of_injective _ (mul_right_injective₀ ha)] at hz; exact hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨a * z, by rw [image_mul_left_inter_closedBall Λ ha, inv_mul_cancel_left₀ ha,
      Set.ncard_image_of_injective _ (mul_right_injective₀ ha), hz]⟩⟩

/-- Dilation covariance of `lowerBeurlingDensity`: `D⁻(a · Λ) = ‖a‖⁻² D⁻(Λ)` for `a ≠ 0`. -/
theorem lowerBeurlingDensity_image_mul_left {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    {a : ℂ} (ha : a ≠ 0) :
    lowerBeurlingDensity ((a * ·) '' Λ) = ‖a‖⁻¹ ^ 2 * lowerBeurlingDensity Λ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : ℝ → ℝ := fun s ↦ (minDiskCount Λ s : ℝ) / (Real.pi * s ^ 2)
  have heq : ∀ᶠ r : ℝ in atTop,
      (minDiskCount ((a * ·) '' Λ) r : ℝ) / (Real.pi * r ^ 2) = ‖a‖⁻¹ ^ 2 * u (r / ‖a‖) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      simp only [minDiskCount_def, diskCount_image_mul_left_set Λ ha r, u]
      field_simp [Real.pi_pos.ne', hr.ne', ha_pos.ne']
  rw [lowerBeurlingDensity_def, liminf_congr heq,
    show liminf (fun r : ℝ ↦ ‖a‖⁻¹ ^ 2 * u (r / ‖a‖)) atTop =
      liminf (fun s : ℝ ↦ ‖a‖⁻¹ ^ 2 * u s) atTop by
      change liminf ((fun s : ℝ ↦ ‖a‖⁻¹ ^ 2 * u s) ∘ (· / ‖a‖)) atTop = _
      rw [liminf_comp, map_div_atTop_eq ‖a‖ ha_pos], lowerBeurlingDensity_def]
  exact (Monotone.map_limsInf_of_continuousAt (F := map u atTop)
    (f := fun x : ℝ ↦ ‖a‖⁻¹ ^ 2 * x) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity))
    (continuous_const_mul _).continuousAt hΛ.isCoboundedUnder_ge_minDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ)).symm

/-- Dilation covariance of `upperBeurlingDensity`: `D⁺(a · Λ) = ‖a‖⁻² D⁺(Λ)` for `a ≠ 0`. -/
theorem upperBeurlingDensity_image_mul_left {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    {a : ℂ} (ha : a ≠ 0) :
    upperBeurlingDensity ((a * ·) '' Λ) = ‖a‖⁻¹ ^ 2 * upperBeurlingDensity Λ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : ℝ → ℝ := fun s ↦ (maxDiskCount Λ s : ℝ) / (Real.pi * s ^ 2)
  have heq : ∀ᶠ r : ℝ in atTop,
      (maxDiskCount ((a * ·) '' Λ) r : ℝ) / (Real.pi * r ^ 2) = ‖a‖⁻¹ ^ 2 * u (r / ‖a‖) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      simp only [maxDiskCount_def, diskCount_image_mul_left_set Λ ha r, u]
      field_simp [Real.pi_pos.ne', hr.ne', ha_pos.ne']
  rw [upperBeurlingDensity_def, limsup_congr heq,
    show limsup (fun r : ℝ ↦ ‖a‖⁻¹ ^ 2 * u (r / ‖a‖)) atTop =
      limsup (fun s : ℝ ↦ ‖a‖⁻¹ ^ 2 * u s) atTop by
      change limsup ((fun s : ℝ ↦ ‖a‖⁻¹ ^ 2 * u s) ∘ (· / ‖a‖)) atTop = _
      rw [limsup_comp, map_div_atTop_eq ‖a‖ ha_pos], upperBeurlingDensity_def]
  exact (Monotone.map_limsSup_of_continuousAt (F := map u atTop)
    (f := fun x : ℝ ↦ ‖a‖⁻¹ ^ 2 * x) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity))
    (continuous_const_mul _).continuousAt hΛ.isBoundedUnder_le_maxDiskCount_ratio
    (HasBoundedDiskCounts.isCoboundedUnder_le_maxDiskCount_ratio Λ)).symm

/-- Rotation invariance of `lowerBeurlingDensity` when `‖u‖ = 1`. -/
theorem lowerBeurlingDensity_image_rotation {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    {u : ℂ} (hu : ‖u‖ = 1) : lowerBeurlingDensity ((u * ·) '' Λ) = lowerBeurlingDensity Λ := by
  rw [lowerBeurlingDensity_image_mul_left hΛ (norm_ne_zero_iff.mp (by simp [hu])), hu, inv_one,
    one_pow, one_mul]

/-- Rotation invariance of `upperBeurlingDensity` when `‖u‖ = 1`. -/
theorem upperBeurlingDensity_image_rotation {Λ : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    {u : ℂ} (hu : ‖u‖ = 1) : upperBeurlingDensity ((u * ·) '' Λ) = upperBeurlingDensity Λ := by
  rw [upperBeurlingDensity_image_mul_left hΛ (norm_ne_zero_iff.mp (by simp [hu])), hu, inv_one,
    one_pow, one_mul]

private lemma tendsto_const_div_pi_sq (C : ℝ) :
    Tendsto (fun r : ℝ ↦ C / (Real.pi * r ^ 2)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop
    (Filter.Tendsto.const_mul_atTop Real.pi_pos (tendsto_pow_atTop (by norm_num)))

private lemma liminf_limsup_eq_of_abs_sub_tendsto_zero {u v : ℝ → ℝ}
    (hu_le : IsBoundedUnder (· ≤ ·) atTop u) (hu_ge : IsBoundedUnder (· ≥ ·) atTop u)
    (hv_le : IsBoundedUnder (· ≤ ·) atTop v) (hv_ge : IsBoundedUnder (· ≥ ·) atTop v)
    {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 0)) (hdiff : ∀ᶠ r in atTop, |u r - v r| ≤ w r) :
    liminf u atTop = liminf v atTop ∧ limsup u atTop = limsup v atTop := by
  have h1 : ∀ᶠ r in atTop, u r ≤ w r + v r := hdiff.mono fun _ hr ↦ by linarith [(abs_le.mp hr).2]
  have h2 : ∀ᶠ r in atTop, v r ≤ w r + u r := hdiff.mono fun _ hr ↦ by linarith [(abs_le.mp hr).1]
  have inf_step {f g : ℝ → ℝ} (hg_le : IsBoundedUnder (· ≤ ·) atTop g)
      (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) (hg_ge : IsBoundedUnder (· ≥ ·) atTop g)
      (hle : ∀ᶠ r in atTop, f r ≤ w r + g r) : liminf f atTop ≤ liminf g atTop :=
    (liminf_le_liminf hle hf_ge (isBoundedUnder_le_add hw.isBoundedUnder_le hg_le).isCobounded_flip
      |>.trans (liminf_add_le hw.isBoundedUnder_ge hw.isBoundedUnder_le hg_ge
        hg_le.isCobounded_flip)).trans_eq (by rw [hw.limsup_eq, zero_add])
  have sup_step {f g : ℝ → ℝ} (hg_le : IsBoundedUnder (· ≤ ·) atTop g)
      (hf_ge : IsBoundedUnder (· ≥ ·) atTop f) (hg_ge : IsBoundedUnder (· ≥ ·) atTop g)
      (hle : ∀ᶠ r in atTop, f r ≤ w r + g r) : limsup f atTop ≤ limsup g atTop :=
    (limsup_le_limsup hle hf_ge.isCobounded_flip (isBoundedUnder_le_add hw.isBoundedUnder_le hg_le)
      |>.trans (limsup_add_le hw.isBoundedUnder_ge hw.isBoundedUnder_le hg_ge.isCobounded_flip
        hg_le)).trans_eq (by rw [hw.limsup_eq, zero_add])
  exact ⟨le_antisymm (inf_step hv_le hu_ge hv_ge h1) (inf_step hu_le hv_ge hu_ge h2),
    le_antisymm (sup_step hv_le hu_ge hv_ge h1) (sup_step hu_le hv_ge hu_ge h2)⟩

/-- Every finite set in `ℂ` has `upperBeurlingDensity` equal to `0`. -/
theorem _root_.Set.Finite.upperBeurlingDensity_eq_zero {F : Set ℂ} (hF : F.Finite) :
    upperBeurlingDensity F = 0 := by
  have hFB := hF.hasBoundedDiskCounts
  refine le_antisymm ((limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ((maxDiskCount_le_iff hFB hr).mpr fun _ ↦
      Set.ncard_inter_le_ncard_left F _ hF)) (by positivity))
    (HasBoundedDiskCounts.isCoboundedUnder_le_maxDiskCount_ratio F)
    (tendsto_const_div_pi_sq F.ncard).isBoundedUnder_le).trans_eq
    (tendsto_const_div_pi_sq F.ncard).limsup_eq)
    ((lowerBeurlingDensity_nonneg hFB).trans (lowerBeurlingDensity_le_upperBeurlingDensity hFB))

/-- Every finite set in `ℂ` has `lowerBeurlingDensity` equal to `0`. -/
theorem _root_.Set.Finite.lowerBeurlingDensity_eq_zero {F : Set ℂ} (hF : F.Finite) :
    lowerBeurlingDensity F = 0 :=
  le_antisymm ((lowerBeurlingDensity_le_upperBeurlingDensity hF.hasBoundedDiskCounts).trans_eq
    hF.upperBeurlingDensity_eq_zero) (lowerBeurlingDensity_nonneg hF.hasBoundedDiskCounts)

/-- The empty subset of `ℂ` has `lowerBeurlingDensity` equal to `0`. -/
@[simp] lemma lowerBeurlingDensity_empty : lowerBeurlingDensity (∅ : Set ℂ) = 0 :=
  finite_empty.lowerBeurlingDensity_eq_zero

/-- The empty subset of `ℂ` has `upperBeurlingDensity` equal to `0`. -/
@[simp] lemma upperBeurlingDensity_empty : upperBeurlingDensity (∅ : Set ℂ) = 0 :=
  finite_empty.upperBeurlingDensity_eq_zero

private lemma diskCount_union_finite_le {Λ F : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    (hF : F.Finite) {r : ℝ} (hr : 0 < r) :
    minDiskCount (Λ ∪ F) r ≤ minDiskCount Λ r + F.ncard ∧
      maxDiskCount (Λ ∪ F) r ≤ maxDiskCount Λ r + F.ncard := by
  constructor
  · obtain ⟨z₀, -, hz₀⟩ := Nat.sInf_mem (s := (fun z : ℂ ↦ (Λ ∩ closedBall z r).ncard) '' univ)
      (univ_nonempty.image _)
    refine (minDiskCount_le_ncard (Λ ∪ F) r z₀).trans ?_
    rw [union_inter_distrib_right, minDiskCount_def, ← hz₀]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_inter_le_ncard_left F _ hF) _)
  · rw [maxDiskCount_le_iff (hΛ.union hF.hasBoundedDiskCounts) hr]
    intro z; rw [union_inter_distrib_right]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (ncard_le_maxDiskCount hΛ hr z) (Set.ncard_inter_le_ncard_left F _ hF))

private lemma abs_sub_div_le_of_nat_bounds {a b k : ℕ} {d : ℝ} (hd : 0 < d)
    (h1 : b ≤ a) (h2 : a ≤ b + k) : |(a : ℝ) / d - (b : ℝ) / d| ≤ (k : ℝ) / d := by
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h1)) hd.le)]
  exact div_le_div_of_nonneg_right (by have : (a : ℝ) ≤ b + k := mod_cast h2; linarith)
    hd.le

/-- Finite union invariance of `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_union_finite {Λ F : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    (hF : F.Finite) : lowerBeurlingDensity (Λ ∪ F) = lowerBeurlingDensity Λ := by
  have hU := hΛ.union hF.hasBoundedDiskCounts
  refine (liminf_limsup_eq_of_abs_sub_tendsto_zero hU.isBoundedUnder_le_minDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio _)
    hΛ.isBoundedUnder_le_minDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio _)
    (tendsto_const_div_pi_sq F.ncard) ?_).1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using abs_sub_div_le_of_nat_bounds
    (by positivity) (minDiskCount_mono_set subset_union_left hU r)
    (diskCount_union_finite_le hΛ hF hr).1

/-- Finite union invariance of `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_union_finite {Λ F : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    (hF : F.Finite) : upperBeurlingDensity (Λ ∪ F) = upperBeurlingDensity Λ := by
  have hU := hΛ.union hF.hasBoundedDiskCounts
  refine (liminf_limsup_eq_of_abs_sub_tendsto_zero hU.isBoundedUnder_le_maxDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_maxDiskCount_ratio _)
    hΛ.isBoundedUnder_le_maxDiskCount_ratio
    (HasBoundedDiskCounts.isBoundedUnder_ge_maxDiskCount_ratio _)
    (tendsto_const_div_pi_sq F.ncard) ?_).2
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using abs_sub_div_le_of_nat_bounds
    (by positivity) (maxDiskCount_mono_set subset_union_left hU hr)
    (diskCount_union_finite_le hΛ hF hr).2

/-- Finite set-difference invariance of `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_diff_finite {Λ F : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    (hF : F.Finite) : lowerBeurlingDensity (Λ \ F) = lowerBeurlingDensity Λ :=
  le_antisymm (lowerBeurlingDensity_mono sdiff_subset hΛ)
    ((lowerBeurlingDensity_mono (subset_sdiff_union Λ F)
      ((hΛ.subset sdiff_subset).union hF.hasBoundedDiskCounts)).trans_eq
      (lowerBeurlingDensity_union_finite (hΛ.subset sdiff_subset) hF))

/-- Finite set-difference invariance of `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_diff_finite {Λ F : Set ℂ} (hΛ : HasBoundedDiskCounts Λ)
    (hF : F.Finite) : upperBeurlingDensity (Λ \ F) = upperBeurlingDensity Λ :=
  le_antisymm (upperBeurlingDensity_mono sdiff_subset hΛ)
    ((upperBeurlingDensity_mono (subset_sdiff_union Λ F)
      ((hΛ.subset sdiff_subset).union hF.hasBoundedDiskCounts)).trans_eq
      (upperBeurlingDensity_union_finite (hΛ.subset sdiff_subset) hF))

private lemma tendsto_shift_sq_div_sq (c : ℝ) :
    Tendsto (fun r : ℝ ↦ (r + c) ^ 2 / r ^ 2) atTop (𝓝 1) := by
  have heq : ∀ᶠ r : ℝ in atTop, (r + c) ^ 2 / r ^ 2 = (1 + c / r) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; field_simp
  rw [tendsto_congr' heq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_nhds.div_atTop tendsto_id)).pow 2

/-- Lower Beurling density comparison from an eventually shifted quadratic lower bound on
`minDiskCount`. -/
theorem HasBoundedDiskCounts.le_lowerBeurlingDensity_of_eventually_le {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) {c a : ℝ}
    (h : ∀ᶠ r in atTop, c * (Real.pi * (r + a) ^ 2) ≤ (minDiskCount Λ r : ℝ)) :
    c ≤ lowerBeurlingDensity Λ := by
  have hlim : Tendsto (fun r : ℝ ↦ c * ((r + a) ^ 2 / r ^ 2)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_shift_sq_div_sq a)
  rw [lowerBeurlingDensity_def, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_ hlim.isBoundedUnder_ge hΛ.isCoboundedUnder_ge_minDiskCount_ratio
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with r hr hle
  rw [le_div_iff₀ (by positivity)]
  calc c * ((r + a) ^ 2 / r ^ 2) * (Real.pi * r ^ 2) = c * (Real.pi * (r + a) ^ 2) := by
        field_simp [hr.ne']
    _ ≤ (minDiskCount Λ r : ℝ) := hle

/-- Upper Beurling density comparison from an eventually shifted quadratic upper bound on
`maxDiskCount`. -/
theorem HasBoundedDiskCounts.upperBeurlingDensity_le_of_eventually_le {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) {c a : ℝ}
    (h : ∀ᶠ r in atTop, (maxDiskCount Λ r : ℝ) ≤ c * (Real.pi * (r + a) ^ 2)) :
    upperBeurlingDensity Λ ≤ c := by
  have hlim : Tendsto (fun r : ℝ ↦ c * ((r + a) ^ 2 / r ^ 2)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_shift_sq_div_sq a)
  refine le_of_forall_pos_le_add fun ε hε ↦ upperBeurlingDensity_le_of_eventually hΛ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h,
    hlim.eventually (ge_mem_nhds (lt_add_of_pos_right c hε))] with r hr hle hlt
  rw [div_le_iff₀ (by positivity)]
  calc (maxDiskCount Λ r : ℝ) ≤ c * (Real.pi * (r + a) ^ 2) := hle
    _ = c * ((r + a) ^ 2 / r ^ 2) * (Real.pi * r ^ 2) := by field_simp [hr.ne']
    _ ≤ (c + ε) * (Real.pi * r ^ 2) := by gcongr

private lemma ncard_inter_closedBall_le_of_equiv {Λ Λ' : Set ℂ} (e : Λ ≃ Λ') {L r₁ r₂ : ℝ}
    (z : ℂ) (hdisp : ∀ x : Λ, ‖(e x : ℂ) - (x : ℂ)‖ ≤ L) (hr : r₁ + L ≤ r₂)
    (hfin : (Λ' ∩ closedBall z r₂).Finite) :
    (Λ ∩ closedBall z r₁).ncard ≤ (Λ' ∩ closedBall z r₂).ncard := by
  classical
  let f : ℂ → ℂ := fun w ↦ if hw : w ∈ Λ then (e ⟨w, hw⟩ : ℂ) else w
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ hfin
  · intro w ⟨hwΛ, hwB⟩
    rw [show f w = (e ⟨w, hwΛ⟩ : ℂ) from dite_eq_left hwΛ]
    refine ⟨(e ⟨w, hwΛ⟩).property, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hwB ⊢
    calc ‖(e ⟨w, hwΛ⟩ : ℂ) - z‖ = ‖((e ⟨w, hwΛ⟩ : ℂ) - w) + (w - z)‖ := by ring_nf
      _ ≤ ‖(e ⟨w, hwΛ⟩ : ℂ) - w‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ r₂ := by linarith [hdisp ⟨w, hwΛ⟩]
  · intro w₁ ⟨hw₁, _⟩ w₂ ⟨hw₂, _⟩ hfeq
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((dite_eq_left hw₁).symm.trans (hfeq.trans (dite_eq_left hw₂)))))

private lemma lowerBeurlingDensity_le_of_displacement {Λ Λ' : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) (hΛ' : HasBoundedDiskCounts Λ') (e : Λ ≃ Λ') {L : ℝ}
    (hL0 : 0 ≤ L) (hdisp : ∀ x : Λ, ‖(e x : ℂ) - (x : ℂ)‖ ≤ L) :
    lowerBeurlingDensity Λ ≤ lowerBeurlingDensity Λ' := by
  let u : ℝ → ℝ := fun s ↦ (minDiskCount Λ s : ℝ) / (Real.pi * s ^ 2)
  let φ : ℝ → ℝ := fun r ↦ (r - L) ^ 2 / r ^ 2
  have hφ : Tendsto φ atTop (𝓝 1) := by simpa [φ, sub_eq_add_neg] using tendsto_shift_sq_div_sq (-L)
  have hu_cob : IsCoboundedUnder (· ≥ ·) atTop (fun r ↦ u (r - L)) := by
    change IsCobounded (· ≥ ·) (map (u ∘ (· - L)) atTop)
    rw [← Filter.map_map, map_sub_atTop_eq]; exact hΛ.isCoboundedUnder_ge_minDiskCount_ratio
  have hle : ∀ᶠ r in atTop, φ r * u (r - L) ≤ (minDiskCount Λ' r : ℝ) / (Real.pi * r ^ 2) :=
    (eventually_gt_atTop L).mono fun r hr ↦ by
      rw [show φ r * u (r - L) = (minDiskCount Λ (r - L) : ℝ) / (Real.pi * r ^ 2) by
        have := hL0.trans_lt hr; have := sub_pos.mpr hr; dsimp only [φ, u]; field_simp]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_minDiskCount_iff.mpr fun z ↦
        (minDiskCount_le_ncard Λ (r - L) z).trans (ncard_inter_closedBall_le_of_equiv e z hdisp
          (sub_add_cancel r L).le (hΛ'.finite_inter_closedBall z r)))) (by positivity)
  refine (?_ : lowerBeurlingDensity Λ ≤ liminf (fun r ↦ φ r * u (r - L)) atTop).trans
    (liminf_le_liminf hle (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ mul_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _)) (nonneg_nat_div_pi_sq (minDiskCount Λ) _)))
      hΛ'.isCoboundedUnder_ge_minDiskCount_ratio)
  rw [← show liminf (fun r ↦ u (r - L)) atTop = lowerBeurlingDensity Λ by
    change liminf (u ∘ (· - L)) atTop = _; rw [liminf_comp, map_sub_atTop_eq]; rfl,
    ← one_mul (liminf _ atTop), ← hφ.liminf_eq]
  exact le_liminf_mul (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    hφ.isBoundedUnder_le (Eventually.of_forall fun _ ↦ nonneg_nat_div_pi_sq _ _) hu_cob

private lemma upperBeurlingDensity_le_of_displacement {Λ Λ' : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) (hΛ' : HasBoundedDiskCounts Λ') (e : Λ ≃ Λ') {L : ℝ}
    (hL0 : 0 ≤ L) (hdisp : ∀ x : Λ, ‖(e x : ℂ) - (x : ℂ)‖ ≤ L) :
    upperBeurlingDensity Λ' ≤ upperBeurlingDensity Λ := by
  have hsymm : ∀ y : Λ', ‖(e.symm y : ℂ) - (y : ℂ)‖ ≤ L := fun y ↦ by
    simpa [norm_sub_rev] using hdisp (e.symm y)
  let v : ℝ → ℝ := fun s ↦ (maxDiskCount Λ s : ℝ) / (Real.pi * s ^ 2)
  let ψ : ℝ → ℝ := fun r ↦ (r + L) ^ 2 / r ^ 2
  have hψ : Tendsto ψ atTop (𝓝 1) := tendsto_shift_sq_div_sq L
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop (fun r ↦ v (r + L)) := by
    change IsBounded (· ≤ ·) (map (v ∘ (· + L)) atTop)
    rw [← Filter.map_map, map_add_atTop_eq]; exact hΛ.isBoundedUnder_le_maxDiskCount_ratio
  have hle : ∀ᶠ r in atTop, (maxDiskCount Λ' r : ℝ) / (Real.pi * r ^ 2) ≤ ψ r * v (r + L) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      have hrL : 0 < r + L := by linarith
      rw [show ψ r * v (r + L) = (maxDiskCount Λ (r + L) : ℝ) / (Real.pi * r ^ 2) by
        dsimp only [ψ, v]; field_simp [Real.pi_pos.ne', hr.ne', hrL.ne']]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((maxDiskCount_le_iff hΛ' hr).mpr fun z ↦
        (ncard_inter_closedBall_le_of_equiv e.symm z hsymm le_rfl
          (hΛ.finite_inter_closedBall z (r + L))).trans (ncard_le_maxDiskCount hΛ hrL z)))
        (by positivity)
  have hψ_nn : ∃ᶠ r : ℝ in atTop, 0 ≤ ψ r :=
    Frequently.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv_nn : ∀ᶠ r : ℝ in atTop, 0 ≤ v (r + L) :=
    Eventually.of_forall fun _ ↦ nonneg_nat_div_pi_sq (maxDiskCount Λ) _
  refine (limsup_le_limsup hle (HasBoundedDiskCounts.isCoboundedUnder_le_maxDiskCount_ratio Λ')
    (isBoundedUnder_le_mul_of_nonneg hψ_nn hψ.isBoundedUnder_le hv_nn hv_bdd)).trans ?_
  rw [← show limsup (fun r ↦ v (r + L)) atTop = upperBeurlingDensity Λ by
    change limsup (v ∘ (· + L)) atTop = _; rw [limsup_comp, map_add_atTop_eq]; rfl,
    ← one_mul (limsup (fun r ↦ v (r + L)) atTop), ← hψ.limsup_eq]
  exact limsup_mul_le hψ_nn hψ.isBoundedUnder_le hv_nn hv_bdd

/-- Bounded-displacement invariance of `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_eq_of_bounded_displacement {Λ Λ' : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) (hΛ' : HasBoundedDiskCounts Λ') (e : Λ ≃ Λ') {L : ℝ}
    (hL : 0 ≤ L) (hdisp : ∀ x : Λ, ‖(e x : ℂ) - (x : ℂ)‖ ≤ L) :
    lowerBeurlingDensity Λ' = lowerBeurlingDensity Λ :=
  le_antisymm (lowerBeurlingDensity_le_of_displacement hΛ' hΛ e.symm hL fun y ↦ by
    simpa [norm_sub_rev] using hdisp (e.symm y))
    (lowerBeurlingDensity_le_of_displacement hΛ hΛ' e hL hdisp)

/-- Bounded-displacement invariance of `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_eq_of_bounded_displacement {Λ Λ' : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) (hΛ' : HasBoundedDiskCounts Λ') (e : Λ ≃ Λ') {L : ℝ}
    (hL : 0 ≤ L) (hdisp : ∀ x : Λ, ‖(e x : ℂ) - (x : ℂ)‖ ≤ L) :
    upperBeurlingDensity Λ' = upperBeurlingDensity Λ :=
  le_antisymm (upperBeurlingDensity_le_of_displacement hΛ hΛ' e hL hdisp)
    (upperBeurlingDensity_le_of_displacement hΛ' hΛ e.symm hL fun y ↦ by
      simpa [norm_sub_rev] using hdisp (e.symm y))

end Complex
