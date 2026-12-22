/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regular Zero-Level Sets, Normal Collinearity, and Half-Space Projections

This module develops general differential-topological and Hilbert-space infrastructure for
superlevel sets $\{y \mid 0 \le h(y)\}$ whose zero-level locus is regular (nonvanishing Fréchet
derivative or gradient), together with the explicit minimum-norm element of a closed affine
half-space in any real inner product space (including real Hilbert spaces).

## Main declarations

### 1. Regular superlevel topology
* `Set.mem_interior_superlevel_of_pos`: a point where a locally continuous scalar function is
  strictly positive lies in the interior of its nonnegative superlevel set.
* `Set.apply_eq_zero_of_mem_frontier_superlevel`: a locally continuous scalar function vanishes at
  every boundary point of its nonnegative superlevel set.
* `Set.fderiv_eq_zero_of_mem_interior_superlevel_of_eq_zero`: by Fermat's theorem, the Fréchet
  derivative vanishes at any interior point of the nonnegative superlevel set where the function
  equals zero.
* `Set.mem_frontier_superlevel_of_fderiv_ne_zero`: a regular zero (`h x = 0`, `L ≠ 0`) lies on the
  frontier of `{y | 0 ≤ h y}`.
* `Set.interior_superlevel_eq_pos`, `Set.frontier_superlevel_eq_zero`: when `h` is continuous on an
  open set `X` containing `{y | 0 ≤ h y}` (or its closure) and every zero of `h` is regular, the
  interior and frontier of `{y | 0 ≤ h y}` coincide with `{y | 0 < h y}` and `{y | h y = 0}`,
  respectively.

### 2. Half-space domination and normal collinearity
* `ContinuousLinearMap.exists_nonneg_eq_smul_of_pos_imp_nonneg`,
  `ContinuousLinearMap.exists_pos_eq_smul_of_pos_imp_nonneg`: for continuous linear functionals
  `L₁ L₂ : E →L[ℝ] ℝ` with `L₁ ≠ 0`, half-space domination (`∀ v, 0 < L₁ v → 0 ≤ L₂ v`) forces
  `L₂ = c • L₁` for some `c ≥ 0` (and `c > 0` if `L₂ ≠ 0`).
* `HasFDerivAt.exists_nonneg_fderiv_eq_smul_of_eventually_superlevel_subset`,
  `HasFDerivAt.exists_pos_fderiv_eq_smul_of_eventually_superlevel_eq`: local superlevel inclusion
  (or equality) near a regular zero forces nonnegative (or strictly positive) collinearity of
  Fréchet derivatives.
* `InnerProductSpace.exists_pos_gradient_eq_smul_of_superlevel_eq`: real Hilbert-space
  specialization giving `gradient h₂ x = c • gradient h₁ x` with `0 < c` at boundary points of
  equal superlevel sets.

### 3. Supporting normals and interior critical points on compact superlevel sets
* `InnerProductSpace.exists_mem_frontier_gradient_eq_neg_smul_of_isCompact`,
  `InnerProductSpace.exists_mem_frontier_gradient_eq_smul_of_isCompact`: on any real Hilbert space,
  if `C = {x | 0 ≤ h x}` is compact and nonempty and `h` has nonvanishing gradient at every point
  of `frontier C`, then every nonzero direction `v` is negatively (and positively) proportional to
  `gradient h y` at some boundary point `y ∈ frontier C`.
* `InnerProductSpace.exists_mem_interior_gradient_eq_zero_of_isCompact`: if `C = {x | 0 ≤ h x}` is
  compact, `h` is continuous on `C`, strictly positive at some point of `C`, vanishes on
  `frontier C`, and is differentiable on `interior C`, then `h` admits an interior critical point
  `y ∈ interior C` with `fderiv ℝ h y = 0` and `gradient h y = 0`.

### 4. Minimum-norm element of an affine half-space
* `InnerProductSpace.minNormHalfSpace`, `InnerProductSpace.minNormHalfSpace_def`,
  `InnerProductSpace.minNormHalfSpace_of_nonneg`, `InnerProductSpace.minNormHalfSpace_of_neg`:
  explicit minimum-norm element of `{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}` in a real inner product space `H`.
* `InnerProductSpace.minNormHalfSpace_mem`, `InnerProductSpace.norm_minNormHalfSpace`,
  `InnerProductSpace.norm_minNormHalfSpace_of_neg`, `InnerProductSpace.norm_minNormHalfSpace_le`,
  `InnerProductSpace.eq_minNormHalfSpace_of_norm_le`,
  `InnerProductSpace.isMinOn_norm_minNormHalfSpace`,
  `InnerProductSpace.isMinOn_norm_sq_minNormHalfSpace`: feasibility, exact norm formula,
  optimality, and uniqueness of `InnerProductSpace.minNormHalfSpace`.

### 5. Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`
* `InnerProductSpace.normal_collinearity_witness_fin2`: positive normal-collinearity witness
  comparing `1 - ‖x‖ ^ 2` and `1 - ‖x‖ ^ 4` at `(1, 0)`.
* `InnerProductSpace.compact_superlevel_empty_interior_sharpness_fin2`: sharpness witness
  `h(x) = -‖x‖ ^ 2` showing that strict positivity `∃ x₀ ∈ C, 0 < h x₀` is necessary in
  `InnerProductSpace.exists_mem_interior_gradient_eq_zero_of_isCompact`.
* `InnerProductSpace.minNormHalfSpace_witness_fin2`: concrete half-space projection evaluation and
  minimality witness on `EuclideanSpace ℝ (Fin 2)`.

## References

* Mohammed Alyaseen, Nikolay Atanasov, Jorge Cortés, *Continuity and Boundedness of Minimum-Norm
  CBF-Safe Controllers*, arXiv:2306.07398 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Superlevel topology and regular zeros -/

namespace Set

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {h : X → ℝ} {x : X}

/-- If `h` is continuous at `x` and `0 < h x`, then `x` lies in the interior of the nonnegative
superlevel set `{y | 0 ≤ h y}`. -/
theorem mem_interior_superlevel_of_pos (hcont : ContinuousAt h x) (hpos : 0 < h x) :
    x ∈ interior {y | 0 ≤ h y} := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with y hy
  exact le_of_lt hy

/-- If `h` is continuous at `x` and `x` lies on the frontier of `{y | 0 ≤ h y}`, then
`h x = 0`. -/
theorem apply_eq_zero_of_mem_frontier_superlevel (hcont : ContinuousAt h x)
    (hx : x ∈ frontier {y | 0 ≤ h y}) : h x = 0 := by
  rcases lt_trichotomy (h x) 0 with hneg | hzero | hpos
  · exfalso
    have hev : ∀ᶠ y in 𝓝 x, h y < 0 := hcont.eventually (Iio_mem_nhds hneg)
    have hmem : {y | 0 ≤ h y}ᶜ ∈ 𝓝 x := by
      filter_upwards [hev] with y hy
      exact not_le.mpr hy
    have hnotcl : x ∉ closure {y | 0 ≤ h y} := by
      rw [mem_closure_iff_nhds]
      intro hcl
      obtain ⟨y, hy1, hy2⟩ := hcl {y | 0 ≤ h y}ᶜ hmem
      exact hy1 hy2
    exact hnotcl hx.1
  · exact hzero
  · exfalso
    exact hx.2 (mem_interior_superlevel_of_pos hcont hpos)

end TopologicalSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {x : E}

/-- If `x` lies in the interior of `{y | 0 ≤ h y}` and `h x = 0`, then `h` attains a local minimum
at `x`, and hence `fderiv ℝ h x = 0` by Fermat's theorem. -/
theorem fderiv_eq_zero_of_mem_interior_superlevel_of_eq_zero
    (hx : x ∈ interior {y | 0 ≤ h y}) (hzero : h x = 0) :
    fderiv ℝ h x = 0 := by
  have hmin : IsLocalMin h x := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa [hzero] using hy
  exact hmin.fderiv_eq_zero

/-- If `h` has nonzero Fréchet derivative `L` at a zero `x` (`h x = 0`), then `x` lies on the
frontier of `{y | 0 ≤ h y}`. -/
theorem mem_frontier_superlevel_of_fderiv_ne_zero {L : E →L[ℝ] ℝ}
    (hderiv : HasFDerivAt h L x) (hzero : h x = 0) (hL : L ≠ 0) :
    x ∈ frontier {y | 0 ≤ h y} := by
  refine ⟨subset_closure (show 0 ≤ h x from hzero.ge), ?_⟩
  intro hxint
  have hfderiv : fderiv ℝ h x = 0 :=
    fderiv_eq_zero_of_mem_interior_superlevel_of_eq_zero hxint hzero
  exact hL (hderiv.fderiv.symm.trans hfderiv)

/-- When `h` is continuous on an open set `X` containing `{y | 0 ≤ h y}` and every zero of `h` is a
regular point (`DifferentiableAt ℝ h y ∧ fderiv ℝ h y ≠ 0`), the interior of `{y | 0 ≤ h y}` equals
the strict superlevel set `{y | 0 < h y}`. -/
theorem interior_superlevel_eq_pos {X : Set E} (hX : IsOpen X)
    (hsub : {y | 0 ≤ h y} ⊆ X) (hcont : ContinuousOn h X)
    (hreg : ∀ y ∈ {y | 0 ≤ h y}, h y = 0 → DifferentiableAt ℝ h y ∧ fderiv ℝ h y ≠ 0) :
    interior {y | 0 ≤ h y} = {y | 0 < h y} := by
  ext y
  constructor
  · intro hy
    have hge : 0 ≤ h y := interior_subset hy
    rcases eq_or_lt_of_le hge with hzero | hpos
    · exfalso
      exact (hreg y hge hzero.symm).2
        (fderiv_eq_zero_of_mem_interior_superlevel_of_eq_zero hy hzero.symm)
    · exact hpos
  · intro hy
    have hypos : 0 < h y := hy
    have hyX : y ∈ X := hsub (show y ∈ {z | 0 ≤ h z} from hypos.le)
    exact mem_interior_superlevel_of_pos (hcont.continuousAt (hX.mem_nhds hyX)) hypos

/-- When `h` is continuous on an open set `X` containing `closure {y | 0 ≤ h y}` and every zero of
`h` is a regular point (`DifferentiableAt ℝ h y ∧ fderiv ℝ h y ≠ 0`), the frontier of
`{y | 0 ≤ h y}` equals the zero-level set `{y | h y = 0}`. -/
theorem frontier_superlevel_eq_zero {X : Set E} (hX : IsOpen X)
    (hsub : closure {y | 0 ≤ h y} ⊆ X) (hcont : ContinuousOn h X)
    (hreg : ∀ y ∈ {y | 0 ≤ h y}, h y = 0 → DifferentiableAt ℝ h y ∧ fderiv ℝ h y ≠ 0) :
    frontier {y | 0 ≤ h y} = {y | h y = 0} := by
  ext y
  constructor
  · intro hy
    have hyX : y ∈ X := hsub hy.1
    exact apply_eq_zero_of_mem_frontier_superlevel (hcont.continuousAt (hX.mem_nhds hyX)) hy
  · intro hy
    have hyzero : h y = 0 := hy
    have hge : 0 ≤ h y := hyzero.ge
    obtain ⟨hdiff, hne⟩ := hreg y hge hyzero
    exact mem_frontier_superlevel_of_fderiv_ne_zero hdiff.hasFDerivAt hyzero hne

end NormedSpace

end Set

/-! ### 2. Half-space domination and normal collinearity -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If continuous linear functionals `L₁ L₂ : E →L[ℝ] ℝ` satisfy `L₁ ≠ 0` and `L₂` is nonnegative
on the open half-space `{v | 0 < L₁ v}`, then `L₂ = c • L₁` for some `c ≥ 0`. -/
theorem exists_nonneg_eq_smul_of_pos_imp_nonneg {L₁ L₂ : E →L[ℝ] ℝ}
    (hL₁ : L₁ ≠ 0) (hdom : ∀ v : E, 0 < L₁ v → 0 ≤ L₂ v) :
    ∃ c : ℝ, 0 ≤ c ∧ L₂ = c • L₁ := by
  have hex : ∃ v₀ : E, L₁ v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hL₁ (ContinuousLinearMap.ext h)
  obtain ⟨v₀, hv₀⟩ := hex
  have hpos : ∃ w : E, L₁ w = 1 := by
    refine ⟨(L₁ v₀)⁻¹ • v₀, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  obtain ⟨w, hw⟩ := hpos
  have hc_nonneg : 0 ≤ L₂ w := hdom w (by rw [hw]; exact zero_lt_one)
  refine ⟨L₂ w, hc_nonneg, ?_⟩
  have hker : ∀ u : E, L₁ u = 0 → L₂ u = 0 := by
    intro u hu
    have hle : ∀ t : ℝ, 0 ≤ L₂ w + t * L₂ u := by
      intro t
      have h1 : 0 < L₁ (w + t • u) := by
        rw [map_add, map_smul, smul_eq_mul, hw, hu, mul_zero, add_zero]
        exact zero_lt_one
      have h2 := hdom (w + t • u) h1
      simpa [map_add, map_smul, smul_eq_mul] using h2
    by_contra hne
    have hcontra := hle (-(L₂ w + 1) / L₂ u)
    have hmul : (-(L₂ w + 1) / L₂ u) * L₂ u = -(L₂ w + 1) := div_mul_cancel₀ _ hne
    rw [hmul] at hcontra
    linarith
  ext v
  have hvker : L₁ (v - L₁ v • w) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hw, mul_one, sub_self]
  have h2 := hker (v - L₁ v • w) hvker
  rw [map_sub, map_smul, smul_eq_mul] at h2
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Strict positivity refinement of `exists_nonneg_eq_smul_of_pos_imp_nonneg`: if in addition
`L₂ ≠ 0`, then the proportionality scalar `c` is strictly positive. -/
theorem exists_pos_eq_smul_of_pos_imp_nonneg {L₁ L₂ : E →L[ℝ] ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hdom : ∀ v : E, 0 < L₁ v → 0 ≤ L₂ v) :
    ∃ c : ℝ, 0 < c ∧ L₂ = c • L₁ := by
  obtain ⟨c, hc, hEq⟩ := exists_nonneg_eq_smul_of_pos_imp_nonneg hL₁ hdom
  refine ⟨c, lt_of_le_of_ne hc ?_, hEq⟩
  intro hcz
  rw [← hcz, zero_smul] at hEq
  exact hL₂ hEq

end ContinuousLinearMap

namespace HasFDerivAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma pos_fderiv_imp_nonneg_fderiv_of_eventually_superlevel_subset
    {h₁ h₂ : E → ℝ} {L₁ L₂ : E →L[ℝ] ℝ} {x : E}
    (hd₁ : HasFDerivAt h₁ L₁ x) (hd₂ : HasFDerivAt h₂ L₂ x)
    (h₁0 : h₁ x = 0) (h₂0 : h₂ x = 0)
    (hsub : ∀ᶠ y in 𝓝 x, 0 ≤ h₁ y → 0 ≤ h₂ y) :
    ∀ v : E, 0 < L₁ v → 0 ≤ L₂ v := by
  intro v hv
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa [γ, one_smul] using hsmul.const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (γ 0)) := hγ.continuousAt.tendsto
    rw [hγ0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hd₁γ : HasDerivAt (h₁ ∘ γ) (L₁ v) 0 := by
    have hd₁' : HasFDerivAt h₁ L₁ (γ 0) := by rwa [hγ0]
    exact hd₁'.comp_hasDerivAt 0 hγ
  have hd₂γ : HasDerivAt (h₂ ∘ γ) (L₂ v) 0 := by
    have hd₂' : HasFDerivAt h₂ L₂ (γ 0) := by rwa [hγ0]
    exact hd₂'.comp_hasDerivAt 0 hγ
  have hslope₁ : Tendsto (fun t : ℝ ↦ (h₁ (γ t) - h₁ (γ 0)) / t) (𝓝[>] 0) (𝓝 (L₁ v)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd₁γ).mono_left (nhdsGT_le_nhdsNE 0)
    have hfun : slope (h₁ ∘ γ) 0 = fun t : ℝ ↦ (h₁ (γ t) - h₁ (γ 0)) / t := by
      ext t
      simp [slope_def_field]
    rwa [hfun] at h
  have hslope₂ : Tendsto (fun t : ℝ ↦ (h₂ (γ t) - h₂ (γ 0)) / t) (𝓝[>] 0) (𝓝 (L₂ v)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd₂γ).mono_left (nhdsGT_le_nhdsNE 0)
    have hfun : slope (h₂ ∘ γ) 0 = fun t : ℝ ↦ (h₂ (γ t) - h₂ (γ 0)) / t := by
      ext t
      simp [slope_def_field]
    rwa [hfun] at h
  have hpos_slope₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (h₁ (γ t) - h₁ (γ 0)) / t :=
    hslope₁.eventually (Ioi_mem_nhds hv)
  have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (h₂ (γ t) - h₂ (γ 0)) / t := by
    filter_upwards [self_mem_nhdsWithin, hpos_slope₁, hγ_tend.eventually hsub] with t ht h1 hsubt
    have htpos : (0 : ℝ) < t := ht
    have hh1 : 0 < h₁ (γ t) := by
      have hmul : 0 < (h₁ (γ t) - h₁ (γ 0)) / t * t := mul_pos h1 htpos
      rw [div_mul_cancel₀ _ htpos.ne', hγ0, h₁0, sub_zero] at hmul
      exact hmul
    have hh2 : 0 ≤ h₂ (γ t) := hsubt hh1.le
    rw [hγ0, h₂0, sub_zero]
    exact div_nonneg hh2 htpos.le
  exact ge_of_tendsto hslope₂ hev_nonneg

/-- If `h₁` and `h₂` vanish at `x` with Fréchet derivatives `L₁ ≠ 0` and `L₂`, and locally near `x`
the superlevel set of `h₁` is contained in that of `h₂`, then `L₂ = c • L₁` for some `c ≥ 0`. -/
theorem exists_nonneg_fderiv_eq_smul_of_eventually_superlevel_subset
    {h₁ h₂ : E → ℝ} {L₁ L₂ : E →L[ℝ] ℝ} {x : E}
    (hd₁ : HasFDerivAt h₁ L₁ x) (hd₂ : HasFDerivAt h₂ L₂ x)
    (h₁0 : h₁ x = 0) (h₂0 : h₂ x = 0) (hL₁ : L₁ ≠ 0)
    (hsub : ∀ᶠ y in 𝓝 x, 0 ≤ h₁ y → 0 ≤ h₂ y) :
    ∃ c : ℝ, 0 ≤ c ∧ L₂ = c • L₁ :=
  ContinuousLinearMap.exists_nonneg_eq_smul_of_pos_imp_nonneg hL₁
    (pos_fderiv_imp_nonneg_fderiv_of_eventually_superlevel_subset hd₁ hd₂ h₁0 h₂0 hsub)

/-- If `h₁` and `h₂` vanish at `x` with nonzero Fréchet derivatives `L₁` and `L₂` and their
nonnegative superlevel sets agree locally near `x`, then `L₂ = c • L₁` for some `c > 0`. -/
theorem exists_pos_fderiv_eq_smul_of_eventually_superlevel_eq
    {h₁ h₂ : E → ℝ} {L₁ L₂ : E →L[ℝ] ℝ} {x : E}
    (hd₁ : HasFDerivAt h₁ L₁ x) (hd₂ : HasFDerivAt h₂ L₂ x)
    (h₁0 : h₁ x = 0) (h₂0 : h₂ x = 0) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (heq : ∀ᶠ y in 𝓝 x, 0 ≤ h₁ y ↔ 0 ≤ h₂ y) :
    ∃ c : ℝ, 0 < c ∧ L₂ = c • L₁ :=
  ContinuousLinearMap.exists_pos_eq_smul_of_pos_imp_nonneg hL₁ hL₂
    (pos_fderiv_imp_nonneg_fderiv_of_eventually_superlevel_subset hd₁ hd₂ h₁0 h₂0
      (heq.mono fun _ hy ↦ hy.mp))

end HasFDerivAt

namespace InnerProductSpace

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a real Hilbert space, if two functions `h₁` and `h₂` define the same nonnegative superlevel
set and both are differentiable with nonzero gradients at a boundary point `x`, then their gradients
at `x` are strictly positively collinear: `gradient h₂ x = c • gradient h₁ x` for some `c > 0`. -/
theorem exists_pos_gradient_eq_smul_of_superlevel_eq {h₁ h₂ : E → ℝ} {x : E}
    (hset : {y | 0 ≤ h₁ y} = {y | 0 ≤ h₂ y})
    (hx : x ∈ frontier {y | 0 ≤ h₁ y})
    (hd₁ : DifferentiableAt ℝ h₁ x) (hd₂ : DifferentiableAt ℝ h₂ x)
    (hg₁ : gradient h₁ x ≠ 0) (hg₂ : gradient h₂ x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ gradient h₂ x = c • gradient h₁ x := by
  have hx₂ : x ∈ frontier {y | 0 ≤ h₂ y} := hset ▸ hx
  have h₁0 : h₁ x = 0 := apply_eq_zero_of_mem_frontier_superlevel hd₁.continuousAt hx
  have h₂0 : h₂ x = 0 := apply_eq_zero_of_mem_frontier_superlevel hd₂.continuousAt hx₂
  have hL₁ : fderiv ℝ h₁ x ≠ 0 := by
    intro h
    apply hg₁
    rw [gradient, h, map_zero]
  have hL₂ : fderiv ℝ h₂ x ≠ 0 := by
    intro h
    apply hg₂
    rw [gradient, h, map_zero]
  have hev : ∀ᶠ y in 𝓝 x, 0 ≤ h₁ y ↔ 0 ≤ h₂ y := by
    refine Eventually.of_forall fun y ↦ ?_
    exact Set.ext_iff.mp hset y
  obtain ⟨c, hc, hEq⟩ := HasFDerivAt.exists_pos_fderiv_eq_smul_of_eventually_superlevel_eq
    hd₁.hasFDerivAt hd₂.hasFDerivAt h₁0 h₂0 hL₁ hL₂ hev
  refine ⟨c, hc, ?_⟩
  rw [gradient, gradient, hEq, map_smul]

end HilbertSpace

/-! ### 3. Supporting normals and interior critical points on compact superlevel sets -/

section CompactSuperlevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Supporting normal existence (negative direction)**: if `C = {x | 0 ≤ h x}` is compact and
nonempty in a real Hilbert space `E` and `h` is differentiable with nonvanishing gradient at every
point of `frontier C`, then for every nonzero `v : E` there exist `y ∈ frontier C` and `c > 0` such
that `gradient h y = (-c) • v`. -/
theorem exists_mem_frontier_gradient_eq_neg_smul_of_isCompact {h : E → ℝ}
    (hcomp : IsCompact {x : E | 0 ≤ h x}) (hne : {x : E | 0 ≤ h x}.Nonempty)
    (hreg : ∀ y ∈ frontier {x : E | 0 ≤ h x}, DifferentiableAt ℝ h y ∧ gradient h y ≠ 0)
    {v : E} (hv : v ≠ 0) :
    ∃ y ∈ frontier {x : E | 0 ≤ h x}, ∃ c : ℝ, 0 < c ∧ gradient h y = (-c) • v := by
  let C : Set E := {x : E | 0 ≤ h x}
  have hcont_lin : ContinuousOn (fun z : E ↦ ⟪v, z⟫_ℝ) C :=
    (innerSL ℝ v).continuous.continuousOn
  obtain ⟨y, hyC, hymax⟩ := hcomp.exists_isMaxOn hne hcont_lin
  have hy_not_int : y ∉ interior C := by
    intro hyint
    have hnhds : C ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hyint
    have htend : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝[>] 0) (𝓝 y) := by
      have hc : ContinuousAt (fun t : ℝ ↦ y + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ y + t • v ∈ C := by
      filter_upwards [self_mem_nhdsWithin, htend.eventually hnhds] with t ht hyt
      exact ⟨ht, hyt⟩
    obtain ⟨t, htpos, hytC⟩ := hev.exists
    have hle : ⟪v, y + t • v⟫_ℝ ≤ ⟪v, y⟫_ℝ := hymax hytC
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hvsq : 0 < t * ‖v‖ ^ 2 := mul_pos htpos (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith
  have hy_fr : y ∈ frontier C := ⟨subset_closure hyC, hy_not_int⟩
  obtain ⟨hdiff, hgne⟩ := hreg y hy_fr
  have hy0 : h y = 0 := apply_eq_zero_of_mem_frontier_superlevel hdiff.continuousAt hy_fr
  let h₂ : E → ℝ := fun z ↦ ⟪v, y - z⟫_ℝ
  have h₂0 : h₂ y = 0 := by simp [h₂]
  have hd₂ : HasFDerivAt h₂ (-(innerSL ℝ v)) y := by
    have h1 : HasFDerivAt (fun z : E ↦ y - z) (-(ContinuousLinearMap.id ℝ E)) y := by
      simpa [sub_eq_add_neg] using (hasFDerivAt_id y).neg.const_add y
    have h2 : HasFDerivAt (fun z : E ↦ innerSL ℝ v (y - z))
        ((innerSL ℝ v).comp (-(ContinuousLinearMap.id ℝ E))) y :=
      (innerSL ℝ v).hasFDerivAt.comp y h1
    have hcomp_eq : (innerSL ℝ v).comp (-(ContinuousLinearMap.id ℝ E)) = -(innerSL ℝ v) := by
      ext z
      simp
    simpa [h₂, innerSL_apply_apply, hcomp_eq] using h2
  have hL₁ : fderiv ℝ h y ≠ 0 := by
    intro h0
    apply hgne
    rw [gradient, h0, map_zero]
  have hL₂ : -(innerSL ℝ v) ≠ 0 := by
    intro h0
    have hval : (-(innerSL ℝ v)) v = (0 : E →L[ℝ] ℝ) v := congrArg (fun L ↦ L v) h0
    simp [innerSL_apply_apply, hv] at hval
  have hsub : ∀ᶠ z in 𝓝 y, 0 ≤ h z → 0 ≤ h₂ z := by
    refine Eventually.of_forall fun z hz ↦ ?_
    have hle : ⟪v, z⟫_ℝ ≤ ⟪v, y⟫_ℝ := hymax hz
    change 0 ≤ ⟪v, y - z⟫_ℝ
    rw [inner_sub_right]
    linarith
  obtain ⟨a, ha_nonneg, hEq⟩ :=
    HasFDerivAt.exists_nonneg_fderiv_eq_smul_of_eventually_superlevel_subset
      hdiff.hasFDerivAt hd₂ hy0 h₂0 hL₁ hsub
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg fun haz ↦ by
    rw [← haz, zero_smul] at hEq
    exact hL₂ hEq
  have hgrad_eq : -v = a • gradient h y := by
    have hdual : (toDual ℝ E) (-v) = (toDual ℝ E) (a • gradient h y) := by
      rw [map_smul, toDual_gradient]
      ext z
      have hEval := ContinuousLinearMap.ext_iff.mp hEq z
      simpa [toDual_apply_apply, innerSL_apply_apply, inner_neg_left] using hEval
    exact (toDual ℝ E).injective hdual
  refine ⟨y, hy_fr, a⁻¹, inv_pos.mpr ha_pos, ?_⟩
  calc
    gradient h y = a⁻¹ • (a • gradient h y) := by
      rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
    _ = a⁻¹ • (-v) := by rw [← hgrad_eq]
    _ = (-a⁻¹) • v := by rw [smul_neg, neg_smul]

/-- **Supporting normal existence (positive direction)**: under the hypotheses of
`exists_mem_frontier_gradient_eq_neg_smul_of_isCompact`, for every nonzero `v : E` there exist
`y ∈ frontier {x | 0 ≤ h x}` and `c > 0` such that `gradient h y = c • v`. -/
theorem exists_mem_frontier_gradient_eq_smul_of_isCompact {h : E → ℝ}
    (hcomp : IsCompact {x : E | 0 ≤ h x}) (hne : {x : E | 0 ≤ h x}.Nonempty)
    (hreg : ∀ y ∈ frontier {x : E | 0 ≤ h x}, DifferentiableAt ℝ h y ∧ gradient h y ≠ 0)
    {v : E} (hv : v ≠ 0) :
    ∃ y ∈ frontier {x : E | 0 ≤ h x}, ∃ c : ℝ, 0 < c ∧ gradient h y = c • v := by
  obtain ⟨y, hy, c, hc, hEq⟩ :=
    exists_mem_frontier_gradient_eq_neg_smul_of_isCompact hcomp hne hreg (neg_ne_zero.mpr hv)
  refine ⟨y, hy, c, hc, ?_⟩
  simpa [neg_smul, smul_neg] using hEq

/-- **Interior critical point on a compact superlevel set**: if `C = {x | 0 ≤ h x}` is compact in a
real Hilbert space `E`, `h` is continuous on `C`, strictly positive at some point of `C`, vanishes
on `frontier C`, and is differentiable on `interior C`, then there exists `y ∈ interior C` such that
`fderiv ℝ h y = 0` and `gradient h y = 0`. -/
theorem exists_mem_interior_gradient_eq_zero_of_isCompact {h : E → ℝ}
    (hcomp : IsCompact {x : E | 0 ≤ h x})
    (hcont : ContinuousOn h {x : E | 0 ≤ h x})
    (hpos : ∃ x₀ ∈ {x : E | 0 ≤ h x}, 0 < h x₀)
    (hfr : ∀ x ∈ frontier {x : E | 0 ≤ h x}, h x = 0)
    (hdiff : ∀ x ∈ interior {x : E | 0 ≤ h x}, DifferentiableAt ℝ h x) :
    ∃ y ∈ interior {x : E | 0 ≤ h x}, fderiv ℝ h y = 0 ∧ gradient h y = 0 := by
  let C : Set E := {x : E | 0 ≤ h x}
  obtain ⟨x₀, hx₀C, hx₀pos⟩ := hpos
  obtain ⟨y, hyC, hymax⟩ := hcomp.exists_isMaxOn ⟨x₀, hx₀C⟩ hcont
  have hy_pos : 0 < h y := lt_of_lt_of_le hx₀pos (hymax hx₀C)
  have hy_not_fr : y ∉ frontier C := by
    intro hyfr
    linarith [hfr y hyfr]
  have hy_int : y ∈ interior C := by
    by_contra hnotint
    exact hy_not_fr ⟨subset_closure hyC, hnotint⟩
  have hlocmax : IsLocalMax h y := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [mem_interior_iff_mem_nhds.mp hy_int] with z hz
    exact hymax hz
  have hfderiv : fderiv ℝ h y = 0 :=
    hlocmax.hasFDerivAt_eq_zero (hdiff y hy_int).hasFDerivAt
  have hgrad : gradient h y = 0 := by
    rw [gradient, hfderiv, map_zero]
  exact ⟨y, hy_int, hfderiv, hgrad⟩

end CompactSuperlevel

/-! ### 4. Minimum-norm element of an affine half-space -/

section MinNormHalfSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The minimum-norm element of the closed affine half-space `{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}` in a real
inner product space `H`: `0` when `0 ≤ b`, and `(-(b / ‖a‖ ^ 2)) • a` when `b < 0` (which evaluates
to `0` by division-by-zero totalization if `a = 0`). -/
def minNormHalfSpace (a : H) (b : ℝ) : H :=
  if 0 ≤ b then 0 else (-(b / ‖a‖ ^ 2)) • a

/-- Definitional unfolding of `minNormHalfSpace`. -/
theorem minNormHalfSpace_def (a : H) (b : ℝ) :
    minNormHalfSpace a b = if 0 ≤ b then 0 else (-(b / ‖a‖ ^ 2)) • a := by
  rfl

/-- When `0 ≤ b`, the origin already lies in the half-space, so `minNormHalfSpace a b = 0`. -/
@[simp, grind =]
theorem minNormHalfSpace_of_nonneg (a : H) {b : ℝ} (hb : 0 ≤ b) :
    minNormHalfSpace a b = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd hb h

/-- When `b < 0`, `minNormHalfSpace a b = (-(b / ‖a‖ ^ 2)) • a`. -/
@[simp, grind =]
theorem minNormHalfSpace_of_neg (a : H) {b : ℝ} (hb : b < 0) :
    minNormHalfSpace a b = (-(b / ‖a‖ ^ 2)) • a := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb)

/-- Whenever the half-space `{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}` is nonempty (equivalently `0 ≤ b ∨ a ≠ 0`),
`minNormHalfSpace a b` belongs to it. -/
theorem minNormHalfSpace_mem {a : H} {b : ℝ} (h : 0 ≤ b ∨ a ≠ 0) :
    0 ≤ b + ⟪a, minNormHalfSpace a b⟫_ℝ := by
  by_cases hb : 0 ≤ b
  · simp [hb]
  · have ha : a ≠ 0 := h.resolve_left hb
    have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    rw [minNormHalfSpace_of_neg a (not_le.mp hb), real_inner_smul_right,
      real_inner_self_eq_norm_sq, neg_mul, div_mul_cancel₀ _ hna, add_neg_cancel]

/-- Exact norm formula for `minNormHalfSpace a b`. -/
theorem norm_minNormHalfSpace (a : H) (b : ℝ) :
    ‖minNormHalfSpace a b‖ = by
      classical
      exact if 0 ≤ b then 0 else if a = 0 then 0 else -b / ‖a‖ := by
  classical
  by_cases hb : 0 ≤ b
  · simp [hb]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, minNormHalfSpace_of_neg a (not_le.mp hb)]
    by_cases ha : a = 0
    · simp [ha]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, norm_smul, Real.norm_eq_abs]
      have hbneg : b < 0 := not_le.mp hb
      have hnpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hpos : 0 ≤ -(b / ‖a‖ ^ 2) := by
        rw [neg_div']
        exact div_nonneg (neg_nonneg.mpr hbneg.le) (sq_nonneg ‖a‖)
      rw [abs_of_nonneg hpos, neg_div', sq, div_mul_eq_div_div, div_mul_cancel₀ _ hnpos.ne']

/-- When `b < 0` and `a ≠ 0`, `‖minNormHalfSpace a b‖ = -b / ‖a‖`. -/
theorem norm_minNormHalfSpace_of_neg {a : H} {b : ℝ} (hb : b < 0) (ha : a ≠ 0) :
    ‖minNormHalfSpace a b‖ = -b / ‖a‖ := by
  classical
  rw [norm_minNormHalfSpace]
  simp [not_le.mpr hb, ha]

/-- **Norm optimality**: every vector `u` in the half-space `{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}` satisfies
`‖minNormHalfSpace a b‖ ≤ ‖u‖`. -/
theorem norm_minNormHalfSpace_le {a u : H} {b : ℝ} (hu : 0 ≤ b + ⟪a, u⟫_ℝ) :
    ‖minNormHalfSpace a b‖ ≤ ‖u‖ := by
  by_cases hb : 0 ≤ b
  · rw [minNormHalfSpace_of_nonneg a hb, norm_zero]
    exact norm_nonneg u
  · have hbneg : b < 0 := not_le.mp hb
    have hcs : -b ≤ ‖a‖ * ‖u‖ := by
      have h1 : -b ≤ ⟪a, u⟫_ℝ := by linarith
      have h2 : ⟪a, u⟫_ℝ ≤ ‖a‖ * ‖u‖ := real_inner_le_norm a u
      exact h1.trans h2
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, norm_zero, zero_mul] at hcs
      linarith
    rw [norm_minNormHalfSpace_of_neg hbneg ha]
    exact (div_le_iff₀' (norm_pos_iff.mpr ha)).mpr hcs

/-- **Uniqueness of the minimum-norm element**: if `u` lies in the half-space
`{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}` and `‖u‖ ≤ ‖minNormHalfSpace a b‖`, then `u = minNormHalfSpace a b`. -/
theorem eq_minNormHalfSpace_of_norm_le {a u : H} {b : ℝ}
    (hu : 0 ≤ b + ⟪a, u⟫_ℝ) (hle : ‖u‖ ≤ ‖minNormHalfSpace a b‖) :
    u = minNormHalfSpace a b := by
  by_cases hb : 0 ≤ b
  · rw [minNormHalfSpace_of_nonneg a hb] at hle ⊢
    rw [norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  · have hbneg : b < 0 := not_le.mp hb
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, inner_zero_left, add_zero] at hu
      linarith
    set uStar : H := minNormHalfSpace a b
    have hnorm_star : ‖uStar‖ = -b / ‖a‖ := norm_minNormHalfSpace_of_neg hbneg ha
    have hnorm_sq_star : ‖uStar‖ ^ 2 = (-b) ^ 2 / ‖a‖ ^ 2 := by
      rw [hnorm_star, div_pow]
    have hinner_ge : (-b) ^ 2 / ‖a‖ ^ 2 ≤ ⟪u, uStar⟫_ℝ := by
      have hstar_eq : uStar = (-b / ‖a‖ ^ 2) • a := by
        rw [show uStar = minNormHalfSpace a b from rfl, minNormHalfSpace_of_neg a hbneg, neg_div']
      rw [hstar_eq, real_inner_smul_right, real_inner_comm]
      have hcoeff : 0 ≤ -b / ‖a‖ ^ 2 := div_nonneg (neg_nonneg.mpr hbneg.le) (sq_nonneg ‖a‖)
      have h1 : -b ≤ ⟪a, u⟫_ℝ := by linarith
      calc
        (-b) ^ 2 / ‖a‖ ^ 2 = (-b / ‖a‖ ^ 2) * (-b) := by ring
        _ ≤ (-b / ‖a‖ ^ 2) * ⟪a, u⟫_ℝ := mul_le_mul_of_nonneg_left h1 hcoeff
    have hnorm_sq_le : ‖u‖ ^ 2 ≤ ‖uStar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u) hle 2
    have hdiff_sq : ‖u - uStar‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      linarith [hnorm_sq_star, hinner_ge, hnorm_sq_le]
    have hdiff_zero : ‖u - uStar‖ = 0 := by
      nlinarith [norm_nonneg (u - uStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

/-- `minNormHalfSpace a b` minimizes `norm` on the affine half-space
`{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}`. -/
theorem isMinOn_norm_minNormHalfSpace (a : H) (b : ℝ) :
    IsMinOn norm {u : H | 0 ≤ b + ⟪a, u⟫_ℝ} (minNormHalfSpace a b) :=
  fun _ hu ↦ norm_minNormHalfSpace_le hu

/-- `minNormHalfSpace a b` minimizes `fun u ↦ ‖u‖ ^ 2` on the affine half-space
`{u : H | 0 ≤ b + ⟪a, u⟫_ℝ}`. -/
theorem isMinOn_norm_sq_minNormHalfSpace (a : H) (b : ℝ) :
    IsMinOn (fun u : H ↦ ‖u‖ ^ 2) {u : H | 0 ≤ b + ⟪a, u⟫_ℝ} (minNormHalfSpace a b) :=
  fun _ hu ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_minNormHalfSpace_le hu) 2

end MinNormHalfSpace

/-! ### 5. Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma hasFDerivAt_norm_sq_euclidean (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, z⟫_ℝ)
      ((fderivInnerCLM ℝ (x, x)).comp ((ContinuousLinearMap.id ℝ _).prod
        (ContinuousLinearMap.id ℝ _))) x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, z⟫_ℝ) := by
    ext z
    exact (real_inner_self_eq_norm_sq z).symm
  have hlin : ((fderivInnerCLM ℝ (x, x)).comp ((ContinuousLinearMap.id ℝ _).prod
      (ContinuousLinearMap.id ℝ _))) = (2 : ℝ) • innerSL ℝ x := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, FunLike.coe_smul,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v x]
    ring
  rw [hfn, ← hlin]
  exact h1

/-- **Positive normal-collinearity witness on `EuclideanSpace ℝ (Fin 2)`**: the functions
`h₁(x) = 1 - ‖x‖ ^ 2` and `h₂(x) = 1 - ‖x‖ ^ 4` share the closed unit disk as their nonnegative
superlevel set, and at `e₀ = (1, 0)` their gradients satisfy `gradient h₂ e₀ = 2 • gradient h₁ e₀`
with `gradient h₁ e₀ = (-2 : ℝ) • e₀ ≠ 0`. -/
theorem normal_collinearity_witness_fin2 :
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 - ‖z‖ ^ 2
    let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 - ‖z‖ ^ 4
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    {z | 0 ≤ h₁ z} = {z | 0 ≤ h₂ z} ∧
      e₀ ∈ frontier {z | 0 ≤ h₁ z} ∧
      gradient h₁ e₀ = (-2 : ℝ) • e₀ ∧
      gradient h₂ e₀ = (2 : ℝ) • gradient h₁ e₀ := by
  intro h₁ h₂ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hset : {z | 0 ≤ h₁ z} = {z | 0 ≤ h₂ z} := by
    ext z
    simp only [mem_ofPred_eq, h₁, h₂, sub_nonneg]
    constructor
    · intro hz
      have hsq : ‖z‖ ^ 2 ≤ 1 := hz
      have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      nlinarith
    · intro hz
      have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      nlinarith
  have hd₁ : HasFDerivAt h₁ ((-2 : ℝ) • innerSL ℝ e₀) e₀ := by
    have h := (hasFDerivAt_norm_sq_euclidean e₀).neg.const_add (1 : ℝ)
    have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) + (-fun z ↦ ‖z‖ ^ 2) x) = h₁ := by
      ext z
      simp [h₁, sub_eq_add_neg]
    have hlin : -((2 : ℝ) • innerSL ℝ e₀) = (-2 : ℝ) • innerSL ℝ e₀ := by
      ext v
      simp
    rwa [hfn, hlin] at h
  have hd₂ : HasFDerivAt h₂ ((-4 : ℝ) • innerSL ℝ e₀) e₀ := by
    have hpow := (hasFDerivAt_norm_sq_euclidean e₀).pow 2
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2) ^ 2) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 4) := by
      ext z
      ring
    have hpow_lin : (((2 : ℕ) • (‖e₀‖ ^ 2) ^ (2 - 1)) • ((2 : ℝ) • innerSL ℝ e₀)) =
        (4 : ℝ) • innerSL ℝ e₀ := by
      ext v
      simp [he₀_norm]
      ring
    rw [hfn, hpow_lin] at hpow
    have h := hpow.neg.const_add (1 : ℝ)
    have hfn₂ : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) + (-fun z ↦ ‖z‖ ^ 4) x) = h₂ := by
      ext z
      simp [h₂, sub_eq_add_neg]
    have hlin₂ : -((4 : ℝ) • innerSL ℝ e₀) = (-4 : ℝ) • innerSL ℝ e₀ := by
      ext v
      simp
    rwa [hfn₂, hlin₂] at h
  have hg₁ : gradient h₁ e₀ = (-2 : ℝ) • e₀ := by
    have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 2))) ((-2 : ℝ) • e₀) =
        (-2 : ℝ) • innerSL ℝ e₀ := by
      ext v
      simp [toDual_apply_apply, innerSL_apply_apply]
    have hgrad : HasGradientAt h₁ ((-2 : ℝ) • e₀) e₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, hdual]
      exact hd₁
    exact hgrad.gradient
  have hg₂ : gradient h₂ e₀ = (-4 : ℝ) • e₀ := by
    have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 2))) ((-4 : ℝ) • e₀) =
        (-4 : ℝ) • innerSL ℝ e₀ := by
      ext v
      simp [toDual_apply_apply, innerSL_apply_apply]
    have hgrad : HasGradientAt h₂ ((-4 : ℝ) • e₀) e₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, hdual]
      exact hd₂
    exact hgrad.gradient
  have hL₁_ne : (-2 : ℝ) • innerSL ℝ e₀ ≠ 0 := by
    intro h0
    have hval : ((-2 : ℝ) • innerSL ℝ e₀) e₀ = (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) e₀ :=
      congrArg (fun L ↦ L e₀) h0
    simp [innerSL_apply_apply, he₀_norm] at hval
  have hfr : e₀ ∈ frontier {z | 0 ≤ h₁ z} :=
    mem_frontier_superlevel_of_fderiv_ne_zero hd₁ (by simp [h₁, he₀_norm]) hL₁_ne
  refine ⟨hset, hfr, hg₁, ?_⟩
  rw [hg₁, hg₂, smul_smul]
  norm_num

/-- **Sharpness witness for `exists_mem_interior_gradient_eq_zero_of_isCompact`**: on
`EuclideanSpace ℝ (Fin 2)`, the function `h(z) = -‖z‖ ^ 2` has compact nonempty superlevel set
`{z | 0 ≤ h z} = {0}` with empty interior, showing that the strict-positivity hypothesis
`∃ x₀ ∈ C, 0 < h x₀` cannot be dropped. -/
theorem compact_superlevel_empty_interior_sharpness_fin2 :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(‖z‖ ^ 2)
    {z | 0 ≤ h z} = {0} ∧
      IsCompact {z | 0 ≤ h z} ∧
      {z | 0 ≤ h z}.Nonempty ∧
      interior {z | 0 ≤ h z} = ∅ := by
  intro h
  have hset : {z | 0 ≤ h z} = {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff, h, Left.nonneg_neg_iff]
    constructor
    · intro hz
      have hsq : ‖z‖ ^ 2 = 0 := le_antisymm hz (sq_nonneg ‖z‖)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hz
      simp [hz]
  have hint : interior {z | 0 ≤ h z} = ∅ := by
    rw [hset]
    ext z
    simp only [mem_empty_iff_false, iff_false]
    intro hz
    have hz0 : z = 0 := mem_singleton_iff.mp (interior_subset hz)
    rw [hz0] at hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hε, hball⟩ := hz
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hmem : (ε / 2) • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        he₀_norm, mul_one]
      linarith
    have hzero : (ε / 2) • e₀ = 0 := mem_singleton_iff.mp (hball hmem)
    have hnorm0 : ‖(ε / 2) • e₀‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one] at hnorm0
    linarith
  exact ⟨hset, hset ▸ isCompact_singleton, hset ▸ singleton_nonempty 0, hint⟩

/-- **Concrete half-space projection witness on `EuclideanSpace ℝ (Fin 2)`**: for
`a = (3, 4)` (norm `5`) and `b = -10`, `minNormHalfSpace a b = (2 / 5) • a` has norm `2`, lies in
`{u | 0 ≤ -10 + ⟪a, u⟫_ℝ}`, and attains the unique minimum norm on this half-space. -/
theorem minNormHalfSpace_witness_fin2 :
    let a : EuclideanSpace ℝ (Fin 2) :=
      (3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + (4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    minNormHalfSpace a (-10) = ((2 / 5 : ℝ) • a) ∧
      ‖minNormHalfSpace a (-10)‖ = 2 ∧
      0 ≤ (-10 : ℝ) + ⟪a, minNormHalfSpace a (-10)⟫_ℝ ∧
      IsMinOn norm {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ (-10 : ℝ) + ⟪a, u⟫_ℝ}
        (minNormHalfSpace a (-10)) := by
  intro a
  have ha_sq : ‖a‖ ^ 2 = 25 := by
    rw [← real_inner_self_eq_norm_sq]
    have h00 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp
    have h11 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp
    have h01 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp
    have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact h01
    simp only [a, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    norm_num
  have ha_norm : ‖a‖ = 5 := by
    nlinarith [norm_nonneg a]
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha_norm
    norm_num at ha_norm
  have heq : minNormHalfSpace a (-10) = (2 / 5 : ℝ) • a := by
    rw [minNormHalfSpace_of_neg a (by norm_num), ha_sq]
    congr 1
    norm_num
  have hnorm : ‖minNormHalfSpace a (-10)‖ = 2 := by
    rw [norm_minNormHalfSpace_of_neg (by norm_num) ha_ne, ha_norm]
    norm_num
  exact ⟨heq, hnorm, minNormHalfSpace_mem (Or.inr ha_ne), isMinOn_norm_minNormHalfSpace a (-10)⟩

end Witnesses

end InnerProductSpace

end
