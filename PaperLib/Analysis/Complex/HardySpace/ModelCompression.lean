/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Hardy Model Subspaces and Uniqueness of Compressed Shifts

Develops inner Hardy functions `HardyModel.IsInnerHardy` inside `TauCeti.HardySpace`, their
bijection with `TauCeti.IsInnerMultiplier`, `HardyModel.hardyInnerMul`, general Hardy model
submodules `HardyModel.hardyModelSubmodule`, compressed forward shifts `HardyModel.compressedShift`,
the $H^\infty$ functional calculus `HardyModel.compressedToeplitz` via radial Taylor series
convergence, and the Sz.-Nagy--Foias uniqueness theorem for compressed shifts on
backward-shift-invariant closed subspaces.

## Main declarations

- `HardyModel.IsInnerHardy`, `HardyModel.isInnerHardy_def`, `HardyModel.isInnerHardy_iff`,
  `HardyModel.IsInnerHardy.norm_eq_one`, `HardyModel.IsInnerHardy.ne_zero`,
  `HardyModel.IsInnerHardy.smul_circle`, `HardyModel.isInnerHardy_hardyBasis`,
  `HardyModel.not_isInnerHardy_zero`, `HardyModel.not_isInnerHardy_two_smul`.
- `HardyModel.isInnerHardy_toeplitz_hardyBasis_zero`,
  `HardyModel.IsInnerHardy.exists_isInnerMultiplier`, `HardyModel.IsInnerHardy.innerMultiplier`,
  `HardyModel.ae_eq_of_mem_hardyMultiplierAlgebra_toeplitz_hardyBasis_zero`,
  `HardyModel.hardyInnerMul`, `HardyModel.coe_hardyInnerMul_ae`,
  `HardyModel.range_hardyInnerMul_eq`, `HardyModel.hardyModelSubmodule`,
  `HardyModel.mem_hardyModelSubmodule_iff`, `HardyModel.hardyModelSubmodule_zero_eq_top`,
  `HardyModel.hardyModelSubmodule_one_eq_bot`,
  `HardyModel.hardyBackwardShift_mem_hardyModelSubmodule`.
- `HardyModel.compressedShift`, `HardyModel.compressedShift_def`,
  `HardyModel.coe_compressedShift_apply`, `HardyModel.norm_compressedShift_le`,
  `HardyModel.starProjection_hardyShift_comp_starProjection`, `HardyModel.compressedShift_pow`,
  `HardyModel.compressedToeplitz`, `HardyModel.compressedToeplitz_def`,
  `HardyModel.compressedToeplitz_one`, `HardyModel.compressedToeplitz_mul`,
  `HardyModel.radialTaylorSlice`, `HardyModel.norm_radialTaylorSlice_le`,
  `HardyModel.tendsto_eLpNorm_radialTaylorSlice_sub`,
  `HardyModel.tendsto_toeplitz_radialTaylorSlice`, `HardyModel.tendsto_tsum_compressedShift_pow`,
  `HardyModel.compressedToeplitz_intertwine_of_compressedShift_intertwine`.
- `HardyModel.eq_circle_smul_of_range_eq`,
  `HardyModel.eq_of_equiv_intertwining_compressedShift`,
  `HardyModel.hardyModelSubmodule_eq_of_equiv_intertwining_compressedShift`,
  `HardyModel.exists_nontrivial_hardyModelSubmodule_intertwining`,
  `HardyModel.not_exists_equiv_intertwining_compressedShift_top_fourierLp_one`,
  `HardyModel.hardyModelSubmodule_blaschke_zero_ne_half`,
  `HardyModel.not_exists_equiv_intertwining_compressedShift_blaschke_zero_half`,
  `HardyModel.exists_equiv_intertwining_compressedShift_ne_of_not_backwardShift_invariant`.

## Formalization Notes

None.

## References

* A. Aguilera, C. Cabrelli, D. Carbajal, V. Paternostro, *Frames by orbits of two operators that
  commute*, arXiv:2206.11660 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology TauCeti
open scoped ENNReal InnerProductSpace NNReal

namespace HardyModel

/-! ### Private circle and multiplier helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma commute_toeplitz_of_mem {a b : LinfT}
    (ha : a ∈ hardyMultiplierAlgebra) (hb : b ∈ hardyMultiplierAlgebra) :
    Commute (toeplitz a) (toeplitz b) :=
  (toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)).trans
    ((congrArg toeplitz (mul_comm a b)).trans
      (toeplitz_comp_of_analytic b a ((mem_hardyMultiplierAlgebra_iff a).mp ha)).symm)

/-! ### Section 1: Inner Hardy Functions and General Model Submodules -/

section InnerHardyAndModel

/-- A Hardy function $\varphi \in H^2(\mathbb{T})$ is *inner* if its boundary representative has
modulus $1$ almost everywhere on $\mathbb{T}$. -/
def IsInnerHardy (φ : HardySpace) : Prop :=
  ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
    ‖(φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = 1

theorem isInnerHardy_def (φ : HardySpace) :
    IsInnerHardy φ =
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ‖(φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = 1) := (rfl)

@[simp, grind =]
theorem isInnerHardy_iff {φ : HardySpace} :
    IsInnerHardy φ ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ‖(φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = 1 := Iff.rfl

/-- Every inner Hardy function has unit norm in `TauCeti.HardySpace`. -/
theorem IsInnerHardy.norm_eq_one {φ : HardySpace} (hφ : IsInnerHardy φ) : ‖φ‖ = 1 := by
  have hsq : ‖(φ : L2T)‖ ^ 2 = 1 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    calc ∫ t : UnitAddCircle, ‖(φ : L2T) t‖ ^ 2 ∂μT
        = ∫ _ : UnitAddCircle, (1 : ℝ) ∂μT :=
          integral_congr_ae (hφ.mono fun t ht ↦ by dsimp only; rw [ht, one_pow])
      _ = 1 := by simp
  have h0 : 0 ≤ ‖(φ : L2T)‖ := norm_nonneg _
  rw [← Submodule.norm_coe]
  nlinarith

/-- Every inner Hardy function is nonzero. -/
theorem IsInnerHardy.ne_zero {φ : HardySpace} (hφ : IsInnerHardy φ) : φ ≠ 0 := fun h ↦ by
  have h1 := hφ.norm_eq_one; rw [h, norm_zero] at h1; exact zero_ne_one h1

/-- Scaling an inner Hardy function by $u \in S^1$ preserves innerness. -/
theorem IsInnerHardy.smul_circle (u : Circle) {φ : HardySpace} (hφ : IsInnerHardy φ) :
    IsInnerHardy ((u : ℂ) • φ) := by
  rw [isInnerHardy_iff] at hφ ⊢
  filter_upwards [Lp.coeFn_smul (u : ℂ) (φ : L2T), hφ] with t ht h1
  rw [SetLike.val_smul, ht, Pi.smul_apply, norm_smul, Circle.norm_coe, one_mul, h1]

/-- Every nonnegative Hardy basis vector $e_n$ is an inner Hardy function. -/
theorem isInnerHardy_hardyBasis (n : ℕ) : IsInnerHardy (hardyBasis n) := by
  rw [isInnerHardy_iff, coe_hardyBasis, AddCircle.coe_fourierBasis]
  exact ae_norm_fourierLp_eq_one 2 (n : ℤ)

/-- Negative witness: `0` is not an inner Hardy function. -/
theorem not_isInnerHardy_zero : ¬ IsInnerHardy (0 : HardySpace) := fun h ↦ h.ne_zero rfl

/-- Negative witness: doubling an inner Hardy function breaks unimodularity. -/
theorem not_isInnerHardy_two_smul {φ : HardySpace} (hφ : IsInnerHardy φ) :
    ¬ IsInnerHardy ((2 : ℂ) • φ) := fun h2 ↦ by
  have hnorm := h2.norm_eq_one
  rw [norm_smul, hφ.norm_eq_one, mul_one] at hnorm; norm_num at hnorm

/-- The image of $e_0$ under an inner Toeplitz operator is an inner Hardy function. -/
theorem isInnerHardy_toeplitz_hardyBasis_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    IsInnerHardy (toeplitz θ (hardyBasis 0)) := by
  rw [isInnerHardy_iff]
  filter_upwards [coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra,
    hθ.ae_norm_eq_one] with t ht h1
  rwa [ht]

/-- Boundary agreement between an analytic multiplier $\theta \in H^\infty(\mathbb{T})$ and
$\varphi = T_\theta e_0 \in H^2(\mathbb{T})$. -/
theorem ae_eq_of_mem_hardyMultiplierAlgebra_toeplitz_hardyBasis_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {φ : HardySpace} (hφ : toeplitz θ (hardyBasis 0) = φ) :
    (θ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  hφ ▸ (coe_toeplitz_hardyBasis_zero_ae hθ).symm

/-- Every inner Hardy function $\varphi \in H^2(\mathbb{T})$ is realized as $T_\theta e_0$ for a
unique inner multiplier $\theta \in L^\infty(\mathbb{T})$. -/
theorem IsInnerHardy.exists_isInnerMultiplier {φ : HardySpace} (hφ : IsInnerHardy φ) :
    ∃! θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ ∧ toeplitz θ (hardyBasis 0) = φ := by
  let φ₂ : L2T := φ
  have hmem : MemLp (φ₂ : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hφ.mono fun _ ht ↦ ht.le)
  let θ : LinfT := hmem.toLp (φ₂ : UnitAddCircle → ℂ)
  have hθ_alg : θ ∈ hardyMultiplierAlgebra := (mem_hardyMultiplierAlgebra_iff θ).mpr fun n hn ↦ by
    rw [AddCircle.fourierCoeff_congr_ae hmem.coeFn_toLp]; exact HardySpace.fourierCoeff_eq_zero φ hn
  have hθ_in : IsInnerMultiplier θ := isInnerMultiplier_iff.mpr ⟨hθ_alg, by
    filter_upwards [hmem.coeFn_toLp, hφ] with t ht h1; rwa [ht]⟩
  have hθ_eq : toeplitz θ (hardyBasis 0) = φ := Subtype.ext <| Lp.ext <| by
    filter_upwards [coe_toeplitz_hardyBasis_zero_ae hθ_alg, hmem.coeFn_toLp] with t ht1 ht2
    exact ht1.trans ht2
  refine ⟨θ, ⟨hθ_in, hθ_eq⟩, fun θ' ⟨hθ'_in, hθ'_eq⟩ ↦ Lp.ext ?_⟩
  exact (ae_eq_of_mem_hardyMultiplierAlgebra_toeplitz_hardyBasis_zero
    hθ'_in.mem_hardyMultiplierAlgebra hθ'_eq).trans hmem.coeFn_toLp.symm

/-- The canonical $L^\infty(\mathbb{T})$ inner multiplier associated to an inner Hardy function
$\varphi \in H^2(\mathbb{T})$. -/
def IsInnerHardy.innerMultiplier {φ : HardySpace} (hφ : IsInnerHardy φ) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  hφ.exists_isInnerMultiplier.choose

theorem IsInnerHardy.isInnerMultiplier_innerMultiplier {φ : HardySpace} (hφ : IsInnerHardy φ) :
    IsInnerMultiplier hφ.innerMultiplier := hφ.exists_isInnerMultiplier.choose_spec.1.1

@[simp]
theorem IsInnerHardy.toeplitz_innerMultiplier_hardyBasis_zero {φ : HardySpace}
    (hφ : IsInnerHardy φ) : toeplitz hφ.innerMultiplier (hardyBasis 0) = φ :=
  hφ.exists_isInnerMultiplier.choose_spec.1.2

theorem IsInnerHardy.coe_innerMultiplier_ae {φ : HardySpace} (hφ : IsInnerHardy φ) :
    (hφ.innerMultiplier : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  ae_eq_of_mem_hardyMultiplierAlgebra_toeplitz_hardyBasis_zero
    hφ.isInnerMultiplier_innerMultiplier.mem_hardyMultiplierAlgebra
    hφ.toeplitz_innerMultiplier_hardyBasis_zero

theorem IsInnerHardy.innerMultiplier_eq_of_toeplitz {φ : HardySpace} (hφ : IsInnerHardy φ)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hθφ : toeplitz θ (hardyBasis 0) = φ) : θ = hφ.innerMultiplier :=
  hφ.exists_isInnerMultiplier.choose_spec.2 θ ⟨hθ, hθφ⟩

/-- Multiplication by an inner Hardy function $\varphi \in H^2(\mathbb{T})$ on `TauCeti.HardySpace`
(the Toeplitz operator of its unique inner multiplier when `IsInnerHardy φ`, and `0` otherwise). -/
def hardyInnerMul (φ : HardySpace) : HardySpace →L[ℂ] HardySpace :=
  @dite _ (IsInnerHardy φ) (Classical.propDecidable _)
    (fun h ↦ toeplitz h.innerMultiplier) (fun _ ↦ 0)

theorem hardyInnerMul_def (φ : HardySpace) :
    hardyInnerMul φ = @dite _ (IsInnerHardy φ) (Classical.propDecidable _)
      (fun h ↦ toeplitz h.innerMultiplier) (fun _ ↦ 0) := (rfl)

theorem hardyInnerMul_of_isInnerHardy {φ : HardySpace} (hφ : IsInnerHardy φ) :
    hardyInnerMul φ = toeplitz hφ.innerMultiplier := by
  rw [hardyInnerMul_def]
  split_ifs
  rfl

theorem hardyInnerMul_of_not_isInnerHardy {φ : HardySpace} (hφ : ¬ IsInnerHardy φ) :
    hardyInnerMul φ = 0 := by
  rw [hardyInnerMul_def]
  split_ifs
  rfl

@[simp]
theorem hardyInnerMul_zero : hardyInnerMul 0 = 0 :=
  hardyInnerMul_of_not_isInnerHardy not_isInnerHardy_zero

/-- Any inner multiplier $\theta$ with $T_\theta e_0 = \varphi$ realizes `hardyInnerMul φ`. -/
theorem hardyInnerMul_eq_toeplitz {φ : HardySpace}
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hφ : toeplitz θ (hardyBasis 0) = φ) : hardyInnerMul φ = toeplitz θ := by
  have hinner : IsInnerHardy φ := hφ ▸ isInnerHardy_toeplitz_hardyBasis_zero hθ
  rw [hardyInnerMul_of_isInnerHardy hinner, hinner.innerMultiplier_eq_of_toeplitz hθ hφ]

/-- Pointwise almost-everywhere product formula for `HardyModel.hardyInnerMul`. -/
theorem coe_hardyInnerMul_ae {φ : HardySpace} (hφ : IsInnerHardy φ) (f : HardySpace) :
    ∀ᵐ z ∂AddCircle.haarAddCircle (T := 1),
      ((hardyInnerMul φ f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z =
        (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z *
          (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z := by
  rw [hardyInnerMul_of_isInnerHardy hφ,
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
      hφ.isInnerMultiplier_innerMultiplier.mem_hardyMultiplierAlgebra]
  filter_upwards [Lp.multiplicationOperator_ae hφ.innerMultiplier (f : L2T),
    hφ.coe_innerMultiplier_ae] with z hz hcoe
  rw [hz, hcoe, smul_eq_mul]

/-- Multiplication by an inner Hardy function is a linear isometry of `TauCeti.HardySpace`. -/
theorem isometry_hardyInnerMul {φ : HardySpace} (hφ : IsInnerHardy φ) :
    Isometry (hardyInnerMul φ) := by
  rw [hardyInnerMul_of_isInnerHardy hφ]
  exact isometry_toeplitz_of_isInnerMultiplier hφ.isInnerMultiplier_innerMultiplier

/-- On the $n$-th Hardy basis vector $e_n$, `hardyInnerMul φ` acts as $S^n \varphi$. -/
theorem hardyInnerMul_hardyBasis {φ : HardySpace} (hφ : IsInnerHardy φ) (n : ℕ) :
    hardyInnerMul φ (hardyBasis n) = (hardyShift ^ n) φ := by
  rw [hardyInnerMul_of_isInnerHardy hφ, ← add_zero n, ← toeplitz_fourierLp_natCast_hardyBasis n 0]
  have hcomm := commute_toeplitz_of_mem
    hφ.isInnerMultiplier_innerMultiplier.mem_hardyMultiplierAlgebra
    ((fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n))
  have hcomp := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (hardyBasis 0)) hcomm.eq
  simp only [mul_apply_eq_comp] at hcomp
  rw [hφ.toeplitz_innerMultiplier_hardyBasis_zero] at hcomp
  rw [hcomp, hardyShift_pow, add_zero]

/-- Range characterization of `hardyInnerMul φ`: $\mathrm{ran}(M_\varphi)$ is the closed
forward-shift-invariant subspace generated by $\varphi$. -/
theorem range_hardyInnerMul_eq {φ : HardySpace} (hφ : IsInnerHardy φ) :
    LinearMap.range (hardyInnerMul φ).toLinearMap =
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) φ)).topologicalClosure := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
      (fun x hx ↦ ?_) ((Submodule.isClosed_topologicalClosure _).preimage
        (hardyInnerMul φ).continuous) f
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, rfl⟩ := hy
      change hardyInnerMul φ (hardyBasis n) ∈ _
      rw [hardyInnerMul_hardyBasis hφ n]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨n, rfl⟩; exact ⟨hardyBasis n, hardyInnerMul_hardyBasis hφ n⟩
    · rw [hardyInnerMul_of_isInnerHardy hφ]
      exact isClosed_range_toeplitz_of_isInnerMultiplier hφ.isInnerMultiplier_innerMultiplier

/-- Membership in $\mathrm{ran}(M_\varphi)$ is exact almost-everywhere factorization by $\varphi$
with a factor in $H^2(\mathbb{T})$. -/
theorem mem_range_hardyInnerMul_iff_ae {φ : HardySpace} (hφ : IsInnerHardy φ) (g : HardySpace) :
    g ∈ LinearMap.range (hardyInnerMul φ).toLinearMap ↔
      ∃ f : HardySpace,
        (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          fun z ↦ (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z *
            (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf ▸ coe_hardyInnerMul_ae hφ f⟩, fun ⟨f, hgf⟩ ↦ ?_⟩
  refine ⟨f, Subtype.ext <| Lp.ext ?_⟩
  filter_upwards [coe_hardyInnerMul_ae hφ f, hgf] with z hz1 hz2
  exact hz1.trans hz2.symm

/-- The general Hardy model submodule $(\theta H^2(\mathbb{T}))^\perp$ associated to a symbol
$\theta \in L^\infty(\mathbb{T})$, packaged as a `ClosedSubmodule ℂ HardySpace`. -/
def hardyModelSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ClosedSubmodule ℂ HardySpace :=
  ⟨(LinearMap.range (toeplitz θ).toLinearMap)ᗮ, Submodule.isClosed_orthogonal _⟩

theorem hardyModelSubmodule_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSubmodule θ =
      ⟨(LinearMap.range (toeplitz θ).toLinearMap)ᗮ, Submodule.isClosed_orthogonal _⟩ := (rfl)

theorem toSubmodule_hardyModelSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (hardyModelSubmodule θ).toSubmodule = (LinearMap.range (toeplitz θ).toLinearMap)ᗮ := (rfl)

theorem mem_hardyModelSubmodule_iff (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : HardySpace) :
    f ∈ hardyModelSubmodule θ ↔ ∀ g : HardySpace, ⟪toeplitz θ g, f⟫_ℂ = 0 := by
  change f ∈ (hardyModelSubmodule θ).toSubmodule ↔ _
  rw [toSubmodule_hardyModelSubmodule, Submodule.mem_orthogonal]
  exact ⟨fun h g ↦ h _ ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact h g⟩

@[simp]
theorem hardyModelSubmodule_zero_eq_top : hardyModelSubmodule 0 = ⊤ := by
  apply ClosedSubmodule.toSubmodule_injective
  rw [toSubmodule_hardyModelSubmodule, ClosedSubmodule.toSubmodule_top, map_zero]
  simp

@[simp]
theorem hardyModelSubmodule_one_eq_bot : hardyModelSubmodule 1 = ⊥ := by
  apply ClosedSubmodule.toSubmodule_injective
  rw [toSubmodule_hardyModelSubmodule, ClosedSubmodule.toSubmodule_bot]
  have h1 : (toeplitz (1 : LinfT)).toLinearMap = LinearMap.id := LinearMap.ext fun f ↦ by
    have htoe : toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace := by
      rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap,
        one_smul]
    exact DFunLike.congr_fun htoe f
  rw [h1, LinearMap.range_id, Submodule.top_orthogonal_eq_bot]

/-- Scaling a symbol by a unimodular constant preserves its Hardy model submodule. -/
theorem hardyModelSubmodule_circle_smul (u : Circle)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSubmodule ((u : ℂ) • θ) = hardyModelSubmodule θ := by
  apply ClosedSubmodule.toSubmodule_injective
  rw [toSubmodule_hardyModelSubmodule, toSubmodule_hardyModelSubmodule]
  congr 1; ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, map_smul, smul_apply]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨(u : ℂ) • g, by rw [map_smul, hg]⟩,
    fun ⟨g, hg⟩ ↦ ⟨((u : ℂ)⁻¹) • g, by
      rw [map_smul, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul, hg]⟩⟩

/-- For an inner multiplier $\theta$, $(K_\theta)^\perp = \mathrm{ran}(T_\theta)$. -/
theorem orthogonal_toSubmodule_hardyModelSubmodule_eq_range
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (hardyModelSubmodule θ).toSubmoduleᗮ = LinearMap.range (toeplitz θ).toLinearMap := by
  have : CompleteSpace (LinearMap.range (toeplitz θ).toLinearMap) :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  rw [toSubmodule_hardyModelSubmodule, Submodule.orthogonal_orthogonal]

/-- Every analytic Hardy model submodule ($\theta \in H^\infty(\mathbb{T})$) is invariant under
`TauCeti.hardyBackwardShift`. -/
theorem hardyBackwardShift_mem_hardyModelSubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {f : HardySpace} (hf : f ∈ hardyModelSubmodule θ) :
    hardyBackwardShift f ∈ hardyModelSubmodule θ := by
  rw [mem_hardyModelSubmodule_iff] at hf ⊢
  intro g
  have hcomm : Commute (toeplitz θ) hardyShift := by
    rw [hardyShift_def]; exact (commute_toeplitz_fourierLp_one_iff θ).mpr hθ
  have hS : hardyShift (toeplitz θ g) = toeplitz θ (hardyShift g) := by
    have hcomp := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T g) hcomm.eq
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using hcomp.symm
  rw [hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right]
  change ⟪hardyShift (toeplitz θ g), f⟫_ℂ = 0
  rw [hS]; exact hf (hardyShift g)

/-- For a finite Blaschke boundary multiplier, `hardyModelSubmodule` recovers `modelSpace`. -/
theorem toSubmodule_hardyModelSubmodule_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    (hardyModelSubmodule (blaschkeBoundaryMultiplier σ hσ)).toSubmodule = modelSpace σ hσ := by
  rw [toSubmodule_hardyModelSubmodule, modelSpace_def]

end InnerHardyAndModel

/-! ### Section 2: Compressed Shift and $H^\infty$ Functional Calculus -/

section CompressedShiftAndFunctionalCalculus

/-- The compression $P_Q S|_Q : Q \to Q$ of the unilateral forward shift $S$ to a closed
subspace $Q \subseteq H^2(\mathbb{T})$. -/
def compressedShift (Q : ClosedSubmodule ℂ HardySpace) : Q →L[ℂ] Q :=
  Q.toSubmodule.orthogonalProjectionOnto ∘L hardyShift ∘L Q.toSubmodule.subtypeL

theorem compressedShift_def (Q : ClosedSubmodule ℂ HardySpace) :
    compressedShift Q =
      Q.toSubmodule.orthogonalProjectionOnto ∘L hardyShift ∘L Q.toSubmodule.subtypeL := (rfl)

@[simp]
theorem coe_compressedShift_apply (Q : ClosedSubmodule ℂ HardySpace) (g : Q) :
    (compressedShift Q g : HardySpace) =
      Q.toSubmodule.starProjection (hardyShift (g : HardySpace)) := (rfl)

/-- Every compressed shift is a contraction (`‖compressedShift Q‖ ≤ 1`). -/
theorem norm_compressedShift_le (Q : ClosedSubmodule ℂ HardySpace) :
    ‖compressedShift Q‖ ≤ 1 := by
  rw [compressedShift_def]
  calc ‖Q.toSubmodule.orthogonalProjectionOnto ∘L hardyShift ∘L Q.toSubmodule.subtypeL‖
      ≤ ‖Q.toSubmodule.orthogonalProjectionOnto‖ * (‖hardyShift‖ * ‖Q.toSubmodule.subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact Q.toSubmodule.orthogonalProjectionOnto_norm_le
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
            rw [one_mul, norm_hardyShift_apply]
        · exact Submodule.norm_subtypeL_le _
    _ = 1 := by ring

/-- The orthogonal complement of a `hardyBackwardShift`-invariant closed submodule is invariant
under `TauCeti.hardyShift`. -/
theorem hardyShift_mem_orthogonal_of_hardyBackwardShift_invariant
    {Q : ClosedSubmodule ℂ HardySpace} (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q)
    {u : HardySpace} (hu : u ∈ Q.toSubmoduleᗮ) :
    hardyShift u ∈ Q.toSubmoduleᗮ := by
  rw [Submodule.mem_orthogonal] at hu ⊢
  intro f hf
  rw [inner_eq_zero_symm, ← ContinuousLinearMap.adjoint_inner_right, ← hardyBackwardShift_def]
  exact inner_eq_zero_symm.mp (hu _ (hQ f hf))

private lemma starProjection_comp_starProjection_eq_of_orthogonal_invariant
    (Q : ClosedSubmodule ℂ HardySpace) (A : HardySpace →L[ℂ] HardySpace)
    (hA : ∀ u ∈ Q.toSubmoduleᗮ, A u ∈ Q.toSubmoduleᗮ) :
    Q.toSubmodule.starProjection ∘L A ∘L Q.toSubmodule.starProjection =
      Q.toSubmodule.starProjection ∘L A := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsplit := Q.toSubmodule.starProjection_add_starProjection_orthogonal x
  have hcomp : Q.toSubmodule.starProjection (A (Q.toSubmoduleᗮ.starProjection x)) = 0 := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact hA _ (Submodule.starProjection_apply_mem _ x)
  calc (Q.toSubmodule.starProjection ∘L A ∘L Q.toSubmodule.starProjection) x
      = Q.toSubmodule.starProjection (A (Q.toSubmodule.starProjection x)) +
          Q.toSubmodule.starProjection (A (Q.toSubmoduleᗮ.starProjection x)) := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hcomp, add_zero]
    _ = Q.toSubmodule.starProjection (A (Q.toSubmodule.starProjection x +
          Q.toSubmoduleᗮ.starProjection x)) := by rw [map_add, map_add]
    _ = (Q.toSubmodule.starProjection ∘L A) x := by rw [hsplit, ContinuousLinearMap.comp_apply]

/-- Projection absorption for the forward shift on a `hardyBackwardShift`-invariant submodule:
$P_Q S P_Q = P_Q S$. -/
theorem starProjection_hardyShift_comp_starProjection
    {Q : ClosedSubmodule ℂ HardySpace} (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q) :
    Q.toSubmodule.starProjection ∘L hardyShift ∘L Q.toSubmodule.starProjection =
      Q.toSubmodule.starProjection ∘L hardyShift :=
  starProjection_comp_starProjection_eq_of_orthogonal_invariant Q hardyShift
    fun _ hu ↦ hardyShift_mem_orthogonal_of_hardyBackwardShift_invariant hQ hu

/-- Powers of the compressed shift on a `hardyBackwardShift`-invariant submodule coincide with the
compressed powers of `TauCeti.hardyShift`. -/
theorem compressedShift_pow {Q : ClosedSubmodule ℂ HardySpace}
    (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q) (n : ℕ) (g : Q) :
    (compressedShift Q ^ n) g =
      Q.toSubmodule.orthogonalProjectionOnto ((hardyShift ^ n) (g : HardySpace)) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  | succ k ih =>
    refine Subtype.ext ?_
    have hcomp := DFunLike.congr_fun (starProjection_hardyShift_comp_starProjection hQ)
      ((hardyShift ^ k) (g : HardySpace))
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    have h1 : hardyShift ((hardyShift ^ k) (g : HardySpace)) =
        (hardyShift ^ (k + 1)) (g : HardySpace) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ', mul_apply_eq_comp, coe_compressedShift_apply, ih,
      Submodule.coe_orthogonalProjectionOnto_apply, hcomp, h1,
      ← Submodule.coe_orthogonalProjectionOnto_apply]

/-- The compression $P_Q T_a|_Q : Q \to Q$ of an analytic Toeplitz operator $T_a$
($a \in H^\infty(\mathbb{T})$) to a closed submodule $Q \subseteq H^2(\mathbb{T})$. -/
def compressedToeplitz (Q : ClosedSubmodule ℂ HardySpace) (a : hardyMultiplierAlgebra) :
    Q →L[ℂ] Q :=
  Q.toSubmodule.orthogonalProjectionOnto ∘L toeplitz a ∘L Q.toSubmodule.subtypeL

theorem compressedToeplitz_def (Q : ClosedSubmodule ℂ HardySpace) (a : hardyMultiplierAlgebra) :
    compressedToeplitz Q a =
      Q.toSubmodule.orthogonalProjectionOnto ∘L toeplitz a ∘L Q.toSubmodule.subtypeL := (rfl)

@[simp]
theorem coe_compressedToeplitz_apply (Q : ClosedSubmodule ℂ HardySpace)
    (a : hardyMultiplierAlgebra) (g : Q) :
    (compressedToeplitz Q a g : HardySpace) =
      Q.toSubmodule.starProjection (toeplitz a (g : HardySpace)) := (rfl)

/-- Operator norm bound: `‖compressedToeplitz Q a‖ ≤ ‖(a : L∞)‖`. -/
theorem norm_compressedToeplitz_le (Q : ClosedSubmodule ℂ HardySpace)
    (a : hardyMultiplierAlgebra) :
    ‖compressedToeplitz Q a‖ ≤ ‖(a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ := by
  rw [compressedToeplitz_def]
  calc ‖Q.toSubmodule.orthogonalProjectionOnto ∘L toeplitz a ∘L Q.toSubmodule.subtypeL‖
      ≤ ‖Q.toSubmodule.orthogonalProjectionOnto‖ *
          (‖toeplitz (a : LinfT)‖ * ‖Q.toSubmodule.subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖(a : LinfT)‖ * 1) := by
        gcongr
        · exact Q.toSubmodule.orthogonalProjectionOnto_norm_le
        · exact (norm_toeplitz (a : LinfT)).le
        · exact Submodule.norm_subtypeL_le _
    _ = ‖(a : LinfT)‖ := by ring

@[simp]
theorem compressedToeplitz_one (Q : ClosedSubmodule ℂ HardySpace) :
    compressedToeplitz Q 1 = 1 := by
  refine ContinuousLinearMap.ext fun g ↦ Subtype.ext ?_
  rw [coe_compressedToeplitz_apply, Subalgebra.coe_one,
    show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap,
    one_smul, ContinuousLinearMap.id_apply, one_apply_eq_self,
    Submodule.starProjection_eq_self_iff.mpr g.property]

/-- The radial Taylor slice $a_r = \sum_{n=0}^\infty \widehat{a}(n) r^n e_n$ in
$L^\infty(\mathbb{T})$ of a symbol $a \in L^\infty(\mathbb{T})$ for radius $r \in [0, 1)$. -/
def radialTaylorSlice (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (r : ℝ) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ∑' n : ℕ, (AddCircle.fourierCoeff a n * (r : ℂ) ^ n) • AddCircle.fourierLp (T := 1) ∞ (n : ℤ)

theorem radialTaylorSlice_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (r : ℝ) :
    radialTaylorSlice a r =
      ∑' n : ℕ, (AddCircle.fourierCoeff a n * (r : ℂ) ^ n) • AddCircle.fourierLp (T :=
          1) ∞ (n : ℤ) := (rfl)

private lemma norm_fourierCoeff_Linf_le (a : LinfT) (n : ℤ) :
    ‖AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) n‖ ≤ ‖a‖ := by
  rw [AddCircle.fourierCoeff]
  calc ‖∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-n) t • a t ∂μT‖
      ≤ ∫ t : UnitAddCircle, ‖AddCircle.fourier (T := 1) (-n) t • a t‖ ∂μT :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddCircle, ‖a‖ ∂μT := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) ?_
        filter_upwards [Lp.ae_norm_le_norm_top a] with t ht
        rwa [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    _ = ‖a‖ := by simp

/-- For $0 \le r < 1$, the radial Taylor series defining `radialTaylorSlice a r` converges in
$L^\infty(\mathbb{T})$. -/
theorem summable_radialTaylorSlice (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      (AddCircle.fourierCoeff a n * (r : ℂ) ^ n) • AddCircle.fourierLp (T := 1) ∞ (n : ℤ) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖a‖) fun n ↦ ?_
  have hfn : ‖AddCircle.fourierLp (T := 1) ∞ (n : ℤ)‖ ≤ 1 :=
    Lp.norm_le_of_ae_bound_top zero_le_one
      ((ae_norm_fourierLp_eq_one ∞ (n : ℤ)).mono fun _ h ↦ h.le)
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  calc ‖AddCircle.fourierCoeff a (n : ℤ)‖ * r ^ n * ‖AddCircle.fourierLp (T := 1) ∞ (n : ℤ)‖
      ≤ ‖a‖ * r ^ n * 1 := by gcongr; exact norm_fourierCoeff_Linf_le a (n : ℤ)
    _ = ‖a‖ * r ^ n := mul_one _

/-- For $0 \le r < 1$, `radialTaylorSlice a r` belongs to $H^\infty(\mathbb{T})$. -/
theorem radialTaylorSlice_mem_hardyMultiplierAlgebra
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialTaylorSlice a r ∈ hardyMultiplierAlgebra := by
  rw [radialTaylorSlice_def]
  refine isClosed_hardyMultiplierAlgebra.mem_of_tendsto
    (summable_radialTaylorSlice a hr0 hr1).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun s ↦ hardyMultiplierAlgebra.sum_mem fun n _ ↦ ?_)
  exact Subalgebra.smul_mem hardyMultiplierAlgebra
    ((fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Int.natCast_nonneg n)) _

/-- Pointwise almost-everywhere identification of `radialTaylorSlice a r` with the radial slice of
the disc function $F_{T_a e_0}$. -/
theorem ae_radialTaylorSlice_eq_diskFunction
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      radialTaylorSlice a r t =
        (toeplitz a (hardyBasis 0)).diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  let g : ℕ → C(UnitAddCircle, ℂ) := fun n ↦
    (AddCircle.fourierCoeff (a : UnitAddCircle →
        ℂ) (n : ℤ) * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ)
  have hg : Summable g := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖a‖) fun n ↦ ?_
    rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs,
      abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_Linf_le a (n : ℤ)) (pow_nonneg hr0 n)
  have hrad : radialTaylorSlice a r = ContinuousMap.toLp ∞ μT ℂ (∑' n, g n) := by
    rw [radialTaylorSlice_def, (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ).map_tsum hg]
    refine tsum_congr fun n ↦ ?_
    simp [g]
  rw [hrad]
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μT (∑' n, g n)] with t ht
  have hts := tsum_apply hg t
  rw [ht, hts, HardySpace.diskFunction_def]
  refine tsum_congr fun n ↦ ?_
  have hfc : AddCircle.fourierCoeff ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) (n : ℤ) =
      AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) (n : ℤ) :=
    congrFun (AddCircle.fourierCoeff_congr_ae (coe_toeplitz_hardyBasis_zero_ae ha)) (n : ℤ)
  have hfour : AddCircle.fourier (T := 1) (n : ℤ) t = toC t ^ n := by
    rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  simp only [g, smul_apply, smul_eq_mul, hfc, hfour, mul_pow]
  ring

/-- Uniform $L^\infty$ contraction bound: `‖radialTaylorSlice a r‖ ≤ ‖a‖` for $0 \le r < 1$. -/
theorem norm_radialTaylorSlice_le
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖radialTaylorSlice a r‖ ≤ ‖a‖ := by
  refine Lp.norm_le_of_ae_bound_top (norm_nonneg a) ?_
  filter_upwards [ae_radialTaylorSlice_eq_diskFunction ha hr0 hr1] with t ht
  rw [ht]
  refine norm_diskFunction_toeplitz_hardyBasis_zero_le ha ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
    Circle.norm_coe, mul_one]
  exact hr1

/-- Radial Taylor slices converge to $a$ in $L^2(\mathbb{T})$ as $r \to 1^-$. -/
theorem tendsto_eLpNorm_radialTaylorSlice_sub
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra) :
    Tendsto (fun r : ℝ ↦
      eLpNorm (fun t ↦ radialTaylorSlice a r t - a t) 2 (AddCircle.haarAddCircle (T := 1)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine (toeplitz a (hardyBasis 0)).tendsto_eLpNorm_diskFunction_sub.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_radialTaylorSlice_eq_diskFunction ha hr.1 hr.2,
    coe_toeplitz_hardyBasis_zero_ae ha] with t ht1 ht2
  rw [ht1, ht2]

private lemma norm_toeplitz_hardyBasis_le_eLpNorm (b : LinfT) (k : ℕ) :
    ‖toeplitz b (hardyBasis k)‖ ≤ (eLpNorm (fun t ↦ b t) 2 μT).toReal := by
  have hnorm : ‖toeplitz b (hardyBasis k)‖ ≤ ‖b • ((hardyBasis k : HardySpace) : L2T)‖ := by
    rw [← Submodule.norm_coe, coe_toeplitz_apply]
    exact hardySubmodule.norm_starProjection_apply_le _
  refine hnorm.trans_eq ?_
  rw [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ((Lp.memLp _).aestronglyMeasurable)
    ((Lp.memLp b).aestronglyMeasurable) ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) b ((hardyBasis k : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 (k : ℤ)] with t hmul hk
  rw [hmul, Pi.smul_apply', smul_eq_mul, coe_hardyBasis, AddCircle.coe_fourierBasis, hk, norm_mul,
    AddCircle.fourier_apply, Circle.norm_coe, mul_one]

/-- Strong operator convergence of `toeplitz (radialTaylorSlice a r)` to `toeplitz a` on
`TauCeti.HardySpace` as $r \to 1^-$. -/
theorem tendsto_toeplitz_radialTaylorSlice
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (g : HardySpace) :
    Tendsto (fun r : ℝ ↦ toeplitz (radialTaylorSlice a r) g) (𝓝[<] (1 : ℝ)) (𝓝 (toeplitz a g)) := by
  have hspan_tendsto : ∀ q ∈ Submodule.span ℂ (Set.range hardyBasis),
      Tendsto (fun r : ℝ ↦ ‖toeplitz (radialTaylorSlice a r - a) q‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have he_lim : Tendsto (fun r : ℝ ↦
          (eLpNorm (fun t ↦ radialTaylorSlice a r t - a t) 2 μT).toReal)
          (𝓝[<] (1 : ℝ)) (𝓝 0) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_eLpNorm_radialTaylorSlice_sub ha)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he_lim
        (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      refine (norm_toeplitz_hardyBasis_le_eLpNorm (radialTaylorSlice a r - a) k).trans_eq ?_
      rw [eLpNorm_congr_ae (Lp.coeFn_sub (radialTaylorSlice a r) a)]; rfl
    | zero => simp
    | add x y _ _ hx hy =>
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hx.add hy) (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      rw [map_add]; exact norm_add_le _ _
    | smul c x _ hx =>
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hx.const_mul ‖c‖) (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      rw [map_smul, norm_smul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense : Dense (Submodule.span ℂ (Set.range hardyBasis) : Set HardySpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span
  let δ : ℝ := ε / (3 * (‖a‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨p, hp_span, hp_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ g) δ hδ
  have hp_lt : ‖g - p‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hp_dist
  have hbound : 2 * ‖a‖ * ‖g - p‖ < 2 * ε / 3 := by
    calc 2 * ‖a‖ * ‖g - p‖ ≤ 2 * ‖a‖ * δ := by gcongr
      _ = (2 * ε / 3) * (‖a‖ / (‖a‖ + 1)) := by dsimp only [δ]; field_simp
      _ < (2 * ε / 3) * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (lt_add_one ‖a‖)
      _ = 2 * ε / 3 := mul_one _
  have hp_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖toeplitz (radialTaylorSlice a r - a) p‖ < ε / 3 :=
    (hspan_tendsto p hp_span).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1), hp_ev] with r hr hpr
  rw [dist_eq_norm]
  calc ‖toeplitz (radialTaylorSlice a r) g - toeplitz a g‖
      = ‖toeplitz (radialTaylorSlice a r - a) (g - p) +
          toeplitz (radialTaylorSlice a r - a) p‖ := by
        rw [← map_add, sub_add_cancel, map_sub, sub_apply]
    _ ≤ ‖toeplitz (radialTaylorSlice a r - a) (g - p)‖ +
          ‖toeplitz (radialTaylorSlice a r - a) p‖ := norm_add_le _ _
    _ ≤ (‖radialTaylorSlice a r‖ + ‖a‖) * ‖g - p‖ +
          ‖toeplitz (radialTaylorSlice a r - a) p‖ := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [norm_toeplitz]; exact norm_sub_le _ _
    _ ≤ 2 * ‖a‖ * ‖g - p‖ + ‖toeplitz (radialTaylorSlice a r - a) p‖ := by
        gcongr; linarith [norm_radialTaylorSlice_le ha hr.1 hr.2]
    _ < 2 * ε / 3 + ε / 3 := add_lt_add hbound hpr
    _ = ε := by ring

/-- The orthogonal complement of a `hardyBackwardShift`-invariant closed submodule is invariant
under every analytic Toeplitz operator $T_a$ ($a \in H^\infty(\mathbb{T})$). -/
theorem toeplitz_mem_orthogonal_of_hardyBackwardShift_invariant
    {Q : ClosedSubmodule ℂ HardySpace} (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q)
    (a : hardyMultiplierAlgebra) {u : HardySpace} (hu : u ∈ Q.toSubmoduleᗮ) :
    toeplitz a u ∈ Q.toSubmoduleᗮ := by
  have hpow : ∀ n : ℕ, (hardyShift ^ n) u ∈ Q.toSubmoduleᗮ := by
    intro n; induction n with
    | zero => simpa using hu
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hardyShift_mem_orthogonal_of_hardyBackwardShift_invariant hQ ih
  have hrad : ∀ r : ℝ, 0 ≤ r → r < 1 → toeplitz (radialTaylorSlice a r) u ∈ Q.toSubmoduleᗮ := by
    intro r hr0 hr1
    have hsum_toe : HasSum (fun n : ℕ ↦
        (AddCircle.fourierCoeff (a : LinfT) n * (r : ℂ) ^ n) • (hardyShift ^ n) u)
        (toeplitz (radialTaylorSlice a r) u) := by
      have h1 := ((ContinuousLinearMap.apply ℂ HardySpace u).comp toeplitz).hasSum
        (summable_radialTaylorSlice (a : LinfT) hr0 hr1).hasSum
      refine h1.congr_fun fun n ↦ ?_
      simp [hardyShift_pow]
    exact (Q.toSubmodule.isClosed_orthogonal).mem_of_tendsto hsum_toe.tendsto_sum_nat
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (hpow n))
  refine (Q.toSubmodule.isClosed_orthogonal).mem_of_tendsto
    (tendsto_toeplitz_radialTaylorSlice a.property u) ?_
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  exact hrad r hr.1 hr.2

/-- Projection absorption for every analytic Toeplitz operator on a `hardyBackwardShift`-invariant
closed submodule: $P_Q T_a P_Q = P_Q T_a$. -/
theorem starProjection_toeplitz_comp_starProjection
    {Q : ClosedSubmodule ℂ HardySpace} (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q)
    (a : hardyMultiplierAlgebra) :
    Q.toSubmodule.starProjection ∘L toeplitz a ∘L Q.toSubmodule.starProjection =
      Q.toSubmodule.starProjection ∘L toeplitz a :=
  starProjection_comp_starProjection_eq_of_orthogonal_invariant Q (toeplitz a)
    fun _ hu ↦ toeplitz_mem_orthogonal_of_hardyBackwardShift_invariant hQ a hu

/-- Multiplicativity of `HardyModel.compressedToeplitz` on a `hardyBackwardShift`-invariant closed
submodule. -/
theorem compressedToeplitz_mul {Q : ClosedSubmodule ℂ HardySpace}
    (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q) (a b : hardyMultiplierAlgebra) :
    compressedToeplitz Q (a * b) = compressedToeplitz Q a * compressedToeplitz Q b := by
  refine ContinuousLinearMap.ext fun g ↦ Subtype.ext ?_
  have hcomp := DFunLike.congr_fun (starProjection_toeplitz_comp_starProjection hQ a)
    (toeplitz b (g : HardySpace))
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  have hmul : toeplitz (a : LinfT) (toeplitz (b : LinfT) (g : HardySpace)) =
      toeplitz ((a * b : hardyMultiplierAlgebra) : LinfT) (g : HardySpace) := by
    rw [← ContinuousLinearMap.comp_apply, toeplitz_comp_of_analytic (a : LinfT) (b : LinfT)
      ((mem_hardyMultiplierAlgebra_iff _).mp b.property)]
    rfl
  rw [coe_compressedToeplitz_apply, mul_apply_eq_comp, coe_compressedToeplitz_apply,
    coe_compressedToeplitz_apply, hcomp, hmul]

/-- Series formula for the compressed radial Taylor slice:
$P_Q T_{a_r} g = \sum_{n=0}^\infty \widehat{a}(n) r^n (S_Q)^n g$. -/
theorem compressedToeplitz_radialTaylorSlice {Q : ClosedSubmodule ℂ HardySpace}
    (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q) (a : hardyMultiplierAlgebra)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (g : Q) :
    compressedToeplitz Q
        ⟨radialTaylorSlice (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) r,
          radialTaylorSlice_mem_hardyMultiplierAlgebra _ hr0 hr1⟩ g =
      ∑' n : ℕ, (AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T :=
          1))) n * (r : ℂ) ^ n) •
        (compressedShift Q ^ n) g := by
  let L : LinfT →L[ℂ] Q :=
    Q.toSubmodule.orthogonalProjectionOnto.comp
      ((ContinuousLinearMap.apply ℂ HardySpace (g : HardySpace)).comp toeplitz)
  have hsum := L.hasSum (summable_radialTaylorSlice (a : LinfT) hr0 hr1).hasSum
  have hL_eq : L (radialTaylorSlice (a : LinfT) r) =
      compressedToeplitz Q ⟨radialTaylorSlice (a : LinfT) r,
        radialTaylorSlice_mem_hardyMultiplierAlgebra _ hr0 hr1⟩ g := rfl
  rw [← hL_eq, radialTaylorSlice_def, ← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_smul,
    ← hardyShift_pow, compressedShift_pow hQ n g]

/-- Radial Taylor series convergence in $Q$: as $r \to 1^-$,
$\sum_{n=0}^\infty \widehat{a}(n) r^n (S_Q)^n g \to P_Q T_a g$. -/
theorem tendsto_tsum_compressedShift_pow {Q : ClosedSubmodule ℂ HardySpace}
    (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q) (a : hardyMultiplierAlgebra) (g : Q) :
    Tendsto (fun r : ℝ ↦
      ∑' n : ℕ, (AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T :=
          1))) n * (r : ℂ) ^ n) •
        (compressedShift Q ^ n) g)
      (𝓝[<] (1 : ℝ)) (𝓝 (compressedToeplitz Q a g)) := by
  have hlim : Tendsto (fun r : ℝ ↦
      Q.toSubmodule.orthogonalProjectionOnto
        (toeplitz (radialTaylorSlice (a : LinfT) r) (g : HardySpace)))
      (𝓝[<] (1 : ℝ)) (𝓝 (compressedToeplitz Q a g)) :=
    (Q.toSubmodule.orthogonalProjectionOnto.continuous.tendsto _).comp
      (tendsto_toeplitz_radialTaylorSlice a.property (g : HardySpace))
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  have hrad := compressedToeplitz_radialTaylorSlice hQ a hr.1 hr.2 g
  rw [compressedToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] at hrad
  exact hrad

private lemma norm_compressedShift_pow_apply_le (Q : ClosedSubmodule ℂ HardySpace) (n : ℕ)
    (g : Q) : ‖(compressedShift Q ^ n) g‖ ≤ ‖g‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_compressedShift_le Q))).trans ih

private lemma summable_compressedShift_pow (Q : ClosedSubmodule ℂ HardySpace)
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (g : Q) :
    Summable fun n : ℕ ↦ (AddCircle.fourierCoeff a n * (r : ℂ) ^ n) •
        (compressedShift Q ^ n) g := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (‖a‖ * ‖g‖)) fun n ↦ ?_
  have hrpow : ‖(r : ℂ) ^ n‖ = r ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  rw [norm_smul, norm_mul, hrpow]
  calc ‖AddCircle.fourierCoeff a (n : ℤ)‖ * r ^ n * ‖(compressedShift Q ^ n) g‖
      ≤ ‖a‖ * r ^ n * ‖g‖ := by
        gcongr
        · exact norm_fourierCoeff_Linf_le a (n : ℤ)
        · exact norm_compressedShift_pow_apply_le Q n g
    _ = ‖a‖ * ‖g‖ * r ^ n := by ring

/-- Intertwining transfer: any bounded operator intertwining the compressed shifts on two
`hardyBackwardShift`-invariant closed submodules automatically intertwines their entire $H^\infty$
functional calculi `HardyModel.compressedToeplitz`. -/
theorem compressedToeplitz_intertwine_of_compressedShift_intertwine
    {Q₁ Q₂ : ClosedSubmodule ℂ HardySpace}
    (hQ₁ : ∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁)
    (hQ₂ : ∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂)
    {e : Q₁ →L[ℂ] Q₂} (he : e ∘L compressedShift Q₁ = compressedShift Q₂ ∘L e)
    (a : hardyMultiplierAlgebra) :
    e ∘L compressedToeplitz Q₁ a = compressedToeplitz Q₂ a ∘L e := by
  have he_pow (n : ℕ) (x : Q₁) :
      e ((compressedShift Q₁ ^ n) x) = (compressedShift Q₂ ^ n) (e x) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      exact DFunLike.congr_fun he ((compressedShift Q₁ ^ k) x)
  refine ContinuousLinearMap.ext fun g ↦ ?_
  have hlim1 : Tendsto (fun r : ℝ ↦
      e (∑' n : ℕ, (AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) n *
        (r : ℂ) ^ n) • (compressedShift Q₁ ^ n) g))
      (𝓝[<] (1 : ℝ)) (𝓝 (e (compressedToeplitz Q₁ a g))) :=
    (e.continuous.tendsto _).comp (tendsto_tsum_compressedShift_pow hQ₁ a g)
  have hlim2 : Tendsto (fun r : ℝ ↦
      ∑' n : ℕ, (AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) n *
        (r : ℂ) ^ n) • (compressedShift Q₂ ^ n) (e g))
      (𝓝[<] (1 : ℝ)) (𝓝 (compressedToeplitz Q₂ a (e g))) :=
    tendsto_tsum_compressedShift_pow hQ₂ a (e g)
  have heq : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      e (∑' n : ℕ, (AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) n *
        (r : ℂ) ^ n) • (compressedShift Q₁ ^ n) g) =
      ∑' n : ℕ, (AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) n *
        (r : ℂ) ^ n) • (compressedShift Q₂ ^ n) (e g) := by
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    refine (e.hasSum (summable_compressedShift_pow Q₁
      (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) hr.1 hr.2 g).hasSum).tsum_eq.symm.trans ?_
    refine tsum_congr fun n ↦ ?_
    exact (e.map_smul _ _).trans (congrArg
      ((AddCircle.fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) n * (r : ℂ) ^ n) • ·)
      (he_pow n g))
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

end CompressedShiftAndFunctionalCalculus

/-! ### Section 3: Sz.-Nagy--Foias Uniqueness of Compressed Shifts and Sharpness -/

section UniquenessOfCompressedShifts

private lemma eq_circle_smul_of_exists_toeplitz_eq
    {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂)
    {h₁ h₂ : HardySpace} (hh₁ : toeplitz θ₁ h₁ = toeplitz θ₂ (hardyBasis 0))
    (hh₂ : toeplitz θ₂ h₂ = toeplitz θ₁ (hardyBasis 0)) :
    ∃ u : Circle, θ₂ = (u : ℂ) • θ₁ := by
  have h1_ae : ∀ᵐ t ∂μT, θ₁ t * (h₁ : L2T) t = θ₂ t := by
    have hcoe := congrArg (fun f : HardySpace ↦ (f : L2T)) hh₁
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ₁.mem_hardyMultiplierAlgebra] at hcoe
    filter_upwards [Lp.multiplicationOperator_ae θ₁ (h₁ : L2T),
      coe_toeplitz_hardyBasis_zero_ae hθ₂.mem_hardyMultiplierAlgebra] with t ht1 ht2
    rw [smul_eq_mul] at ht1; rw [← ht1, hcoe, ht2]
  have h2_ae : ∀ᵐ t ∂μT, θ₂ t * (h₂ : L2T) t = θ₁ t := by
    have hcoe := congrArg (fun f : HardySpace ↦ (f : L2T)) hh₂
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ₂.mem_hardyMultiplierAlgebra] at hcoe
    filter_upwards [Lp.multiplicationOperator_ae θ₂ (h₂ : L2T),
      coe_toeplitz_hardyBasis_zero_ae hθ₁.mem_hardyMultiplierAlgebra] with t ht1 ht2
    rw [smul_eq_mul] at ht1; rw [← ht1, hcoe, ht2]
  have hh₁_in : IsInnerHardy h₁ := by
    rw [isInnerHardy_iff]
    filter_upwards [h1_ae, hθ₁.ae_norm_eq_one, hθ₂.ae_norm_eq_one] with t h1 hn1 hn2
    have hmul : ‖θ₁ t‖ * ‖(h₁ : L2T) t‖ = ‖θ₂ t‖ := by rw [← norm_mul, h1]
    rwa [hn1, hn2, one_mul] at hmul
  have hh₂_in : IsInnerHardy h₂ := by
    rw [isInnerHardy_iff]
    filter_upwards [h2_ae, hθ₁.ae_norm_eq_one, hθ₂.ae_norm_eq_one] with t h2 hn1 hn2
    have hmul : ‖θ₂ t‖ * ‖(h₂ : L2T) t‖ = ‖θ₁ t‖ := by rw [← norm_mul, h2]
    rwa [hn1, hn2, one_mul] at hmul
  have hprod_ae : (⇑(h₁ : L2T) * ⇑(h₂ : L2T)) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
    filter_upwards [h1_ae, h2_ae, hθ₁.ae_norm_eq_one] with t h1 h2 hn1
    have hθ₁_ne : θ₁ t ≠ 0 := norm_ne_zero_iff.mp (by rw [hn1]; exact one_ne_zero)
    apply mul_left_cancel₀ hθ₁_ne
    calc θ₁ t * (⇑(h₁ : L2T) * ⇑(h₂ : L2T)) t
        = (θ₁ t * (h₁ : L2T) t) * (h₂ : L2T) t := by simp only [Pi.mul_apply]; ring
      _ = θ₁ t * 1 := by rw [h1, h2, mul_one]
  have hsum := ((Lp.memLp (h₁ : L2T)).hasSum_fourierCoeff_mul (Lp.memLp (h₂ : L2T)) 0).tsum_eq
  have hfc1 : AddCircle.fourierCoeff (⇑(h₁ : L2T) * ⇑(h₂ : L2T)) 0 = 1 := by
    rw [AddCircle.fourierCoeff_congr_ae hprod_ae, AddCircle.fourierCoeff]; simp
  have htsum : ∑' m : ℤ, AddCircle.fourierCoeff (h₁ : L2T) m * AddCircle.fourierCoeff (h₂ : L2T)
      (0 - m) =
      AddCircle.fourierCoeff (h₁ : L2T) 0 * AddCircle.fourierCoeff (h₂ : L2T) 0 := by
    refine tsum_eq_single 0 fun m hm ↦ ?_
    rcases lt_or_gt_of_ne hm with hm0 | hm0
    · rw [HardySpace.fourierCoeff_eq_zero h₁ hm0, zero_mul]
    · rw [HardySpace.fourierCoeff_eq_zero h₂ (by omega), mul_zero]
  have hmul_zero : AddCircle.fourierCoeff (h₁ : L2T) 0 * AddCircle.fourierCoeff (h₂ : L2T) 0 =
      1 := by
    rw [← htsum, hsum, hfc1]
  set c₁ : ℂ := AddCircle.fourierCoeff (h₁ : L2T) 0
  set c₂ : ℂ := AddCircle.fourierCoeff (h₂ : L2T) 0
  have hc₁_le : ‖c₁‖ ≤ 1 := by
    simpa [hh₁_in.norm_eq_one] using HardySpace.norm_fourierCoeff_le h₁ (0 : ℕ)
  have hc₂_le : ‖c₂‖ ≤ 1 := by
    simpa [hh₂_in.norm_eq_one] using HardySpace.norm_fourierCoeff_le h₂ (0 : ℕ)
  have hc₁_norm : ‖c₁‖ = 1 := by
    have h1 : 1 = ‖c₁‖ * ‖c₂‖ := by rw [← norm_mul, hmul_zero, norm_one]
    have hle : 1 ≤ ‖c₁‖ := calc 1 = ‖c₁‖ * ‖c₂‖ := h1
      _ ≤ ‖c₁‖ * 1 := mul_le_mul_of_nonneg_left hc₂_le (norm_nonneg c₁)
      _ = ‖c₁‖ := mul_one _
    exact le_antisymm hc₁_le hle
  have hh₁_eq : h₁ = c₁ • hardyBasis 0 := by
    have hinner : ⟪hardyBasis 0, h₁⟫_ℂ = c₁ := by
      rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, Nat.cast_zero]
    have hsq : ‖h₁ - c₁ • hardyBasis 0‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hh₁_in.norm_eq_one, norm_smul, hc₁_norm, hardyBasis.orthonormal.1 0,
        inner_smul_right, ← inner_conj_symm h₁ (hardyBasis 0), hinner, Complex.mul_conj']
      simp [hc₁_norm]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let u : Circle := ⟨c₁, mem_sphere_zero_iff_norm.mpr hc₁_norm⟩
  refine ⟨u, ?_⟩
  have h_eq : toeplitz θ₂ (hardyBasis 0) = toeplitz ((u : ℂ) • θ₁) (hardyBasis 0) := by
    rw [← hh₁, hh₁_eq, map_smul, map_smul, smul_apply]
  exact (isInnerHardy_toeplitz_hardyBasis_zero hθ₂).exists_isInnerMultiplier.unique
    ⟨hθ₂, rfl⟩ ⟨hθ₁.smul_circle u, h_eq.symm⟩

/-- **Uniqueness of inner generators (`IsInnerMultiplier`).** Two inner multipliers whose
Toeplitz operators have the same range differ by a unimodular constant factor $u \in S^1$. -/
theorem eq_circle_smul_of_range_eq
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂)
    (hrange : LinearMap.range (toeplitz θ₁).toLinearMap =
      LinearMap.range (toeplitz θ₂).toLinearMap) :
    ∃ u : Circle, θ₂ = (u : ℂ) • θ₁ := by
  obtain ⟨h₁, hh₁⟩ : toeplitz θ₂ (hardyBasis 0) ∈ LinearMap.range (toeplitz θ₁).toLinearMap := by
    rw [hrange]; exact ⟨hardyBasis 0, rfl⟩
  obtain ⟨h₂, hh₂⟩ : toeplitz θ₁ (hardyBasis 0) ∈ LinearMap.range (toeplitz θ₂).toLinearMap := by
    rw [← hrange]; exact ⟨hardyBasis 0, rfl⟩
  exact eq_circle_smul_of_exists_toeplitz_eq hθ₁ hθ₂ hh₁ hh₂

private lemma exists_isInnerMultiplier_orthogonal_eq_range
    {Q : ClosedSubmodule ℂ HardySpace} (hQ_ne : Q ≠ ⊤)
    (hQ : ∀ f ∈ Q, hardyBackwardShift f ∈ Q) :
    ∃ θ : LinfT, IsInnerMultiplier θ ∧
      LinearMap.range (toeplitz θ).toLinearMap = Q.toSubmoduleᗮ := by
  have horth_ne : Q.toSubmoduleᗮ ≠ ⊥ := fun hbot ↦ hQ_ne <| by
    apply ClosedSubmodule.toSubmodule_injective
    rw [ClosedSubmodule.toSubmodule_top, ← Q.toSubmodule.orthogonal_orthogonal, hbot,
      Submodule.bot_orthogonal_eq_top]
  exact exists_isInnerMultiplier_range_eq_of_hardyShift_invariant Q.toSubmoduleᗮ horth_ne
    (Submodule.isClosed_orthogonal _)
    (fun _ hu ↦ hardyShift_mem_orthogonal_of_hardyBackwardShift_invariant hQ hu)

private lemma compressedToeplitz_left_eq_zero_of_orthogonal_range
    {Q₁ Q₂ : ClosedSubmodule ℂ HardySpace}
    (hQ₁ : ∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁)
    (hQ₂ : ∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂)
    (e : Q₁ ≃L[ℂ] Q₂)
    (he : e.toContinuousLinearMap ∘L compressedShift Q₁ =
      compressedShift Q₂ ∘L e.toContinuousLinearMap)
    {θ₂ : LinfT} (hθ₂ : IsInnerMultiplier θ₂)
    (hr₂ : LinearMap.range (toeplitz θ₂).toLinearMap = Q₂.toSubmoduleᗮ) :
    compressedToeplitz Q₁ ⟨θ₂, hθ₂.mem_hardyMultiplierAlgebra⟩ = 0 := by
  have hcomp2 : compressedToeplitz Q₂ ⟨θ₂, hθ₂.mem_hardyMultiplierAlgebra⟩ = 0 := by
    refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
    rw [coe_compressedToeplitz_apply, zero_apply, Submodule.coe_zero,
      ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, ← hr₂]
    exact ⟨(y : HardySpace), rfl⟩
  have hinter := compressedToeplitz_intertwine_of_compressedShift_intertwine hQ₁ hQ₂ he
    ⟨θ₂, hθ₂.mem_hardyMultiplierAlgebra⟩
  rw [hcomp2, ContinuousLinearMap.zero_comp] at hinter
  refine ContinuousLinearMap.ext fun x ↦ e.injective ?_
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply,
    map_zero] using DFunLike.congr_fun hinter x

private lemma eq_top_of_equiv_intertwining_compressedShift_left
    {Q₁ Q₂ : ClosedSubmodule ℂ HardySpace}
    (hQ₁ : ∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁)
    (hQ₂ : ∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂)
    (e : Q₁ ≃L[ℂ] Q₂)
    (he : e.toContinuousLinearMap ∘L compressedShift Q₁ =
      compressedShift Q₂ ∘L e.toContinuousLinearMap)
    (hQ₁_top : Q₁ = ⊤) : Q₂ = ⊤ := by
  by_contra hQ₂_ne
  obtain ⟨θ₂, hθ₂, hr₂⟩ := exists_isInnerMultiplier_orthogonal_eq_range hQ₂_ne hQ₂
  have hcomp1 := compressedToeplitz_left_eq_zero_of_orthogonal_range hQ₁ hQ₂ e he hθ₂ hr₂
  let a₂ : hardyMultiplierAlgebra := ⟨θ₂, hθ₂.mem_hardyMultiplierAlgebra⟩
  let g₀ : Q₁ := ⟨hardyBasis 0, by rw [hQ₁_top]; exact ClosedSubmodule.mem_top⟩
  have hg₀ : compressedToeplitz Q₁ a₂ g₀ = 0 := by rw [hcomp1, zero_apply]
  have hcoe := congrArg Subtype.val hg₀
  have hmem_all : ∀ x : HardySpace, x ∈ Q₁.toSubmodule := fun x ↦ by
    rw [hQ₁_top]; exact ClosedSubmodule.mem_top
  rw [coe_compressedToeplitz_apply, Submodule.coe_zero,
    Submodule.starProjection_eq_self_iff.mpr (hmem_all _)] at hcoe
  have hnorm := norm_toeplitz_apply_eq_of_isInnerMultiplier hθ₂ (hardyBasis 0)
  rw [show toeplitz (a₂ : LinfT) (hardyBasis 0) = 0 from hcoe, norm_zero,
    hardyBasis.orthonormal.1 0] at hnorm
  exact zero_ne_one hnorm

private lemma exists_toeplitz_eq_hardyBasis_zero_of_intertwine
    {Q₁ Q₂ : ClosedSubmodule ℂ HardySpace}
    (hQ₁ : ∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁)
    (hQ₂ : ∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂)
    (e : Q₁ ≃L[ℂ] Q₂)
    (he : e.toContinuousLinearMap ∘L compressedShift Q₁ =
      compressedShift Q₂ ∘L e.toContinuousLinearMap)
    {θ₁ θ₂ : LinfT} (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂)
    (hr₁ : LinearMap.range (toeplitz θ₁).toLinearMap = Q₁.toSubmoduleᗮ)
    (hr₂ : LinearMap.range (toeplitz θ₂).toLinearMap = Q₂.toSubmoduleᗮ) :
    ∃ h : HardySpace, toeplitz θ₁ h = toeplitz θ₂ (hardyBasis 0) := by
  have hcomp1 := compressedToeplitz_left_eq_zero_of_orthogonal_range hQ₁ hQ₂ e he hθ₂ hr₂
  let a₂ : hardyMultiplierAlgebra := ⟨θ₂, hθ₂.mem_hardyMultiplierAlgebra⟩
  have hg1 : toeplitz θ₂ (Q₁.toSubmodule.orthogonalProjectionOnto (hardyBasis 0) : HardySpace) ∈
      LinearMap.range (toeplitz θ₁).toLinearMap := by
    rw [hr₁, ← Submodule.orthogonalProjectionOnto_eq_zero_iff]
    refine Subtype.ext ?_
    rw [Submodule.coe_zero, Submodule.coe_orthogonalProjectionOnto_apply,
      ← coe_compressedToeplitz_apply Q₁ a₂ _, hcomp1, zero_apply, Submodule.coe_zero]
  obtain ⟨k, hk⟩ : Q₁.toSubmoduleᗮ.starProjection (hardyBasis 0) ∈
      LinearMap.range (toeplitz θ₁).toLinearMap := by
    rw [hr₁]; exact Submodule.starProjection_apply_mem _ _
  have hg2 : toeplitz θ₂ (Q₁.toSubmoduleᗮ.starProjection (hardyBasis 0)) ∈
      LinearMap.range (toeplitz θ₁).toLinearMap := by
    rw [← hk]
    have hcomm := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T k)
      (commute_toeplitz_of_mem hθ₂.mem_hardyMultiplierAlgebra hθ₁.mem_hardyMultiplierAlgebra).eq
    simp only [mul_apply_eq_comp] at hcomm
    exact ⟨toeplitz θ₂ k, hcomm.symm⟩
  have hsplit := Q₁.toSubmodule.starProjection_add_starProjection_orthogonal (hardyBasis 0)
  rw [← hsplit, Submodule.starProjection_apply, map_add]
  exact Submodule.add_mem _ hg1 hg2

private lemma equiv_symm_intertwines
    {Q₁ Q₂ : ClosedSubmodule ℂ HardySpace} (e : Q₁ ≃L[ℂ] Q₂)
    (he : e.toContinuousLinearMap ∘L compressedShift Q₁ =
      compressedShift Q₂ ∘L e.toContinuousLinearMap) :
    e.symm.toContinuousLinearMap ∘L compressedShift Q₂ =
      compressedShift Q₁ ∘L e.symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ e.injective ?_
  have h := DFunLike.congr_fun he (e.symm y)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

/-- **Sz.-Nagy--Foias uniqueness for compressed shifts.** If two `hardyBackwardShift`-invariant
closed subspaces $Q_1, Q_2 \subseteq H^2(\mathbb{T})$ have intertwined compressed forward shifts
via a continuous linear equivalence $e : Q_1 \simeqL[\mathbb{C}] Q_2$, then $Q_1 = Q_2$. -/
theorem eq_of_equiv_intertwining_compressedShift
    {Q₁ Q₂ : ClosedSubmodule ℂ HardySpace}
    (hQ₁ : ∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁)
    (hQ₂ : ∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂)
    (e : Q₁ ≃L[ℂ] Q₂)
    (he : e.toContinuousLinearMap ∘L compressedShift Q₁ =
      compressedShift Q₂ ∘L e.toContinuousLinearMap) :
    Q₁ = Q₂ := by
  have he_symm := equiv_symm_intertwines e he
  by_cases hQ₁_top : Q₁ = ⊤
  · rw [hQ₁_top, eq_top_of_equiv_intertwining_compressedShift_left hQ₁ hQ₂ e he hQ₁_top]
  by_cases hQ₂_top : Q₂ = ⊤
  · exact absurd (eq_top_of_equiv_intertwining_compressedShift_left hQ₂ hQ₁ e.symm he_symm hQ₂_top)
      hQ₁_top
  obtain ⟨θ₁, hθ₁, hr₁⟩ := exists_isInnerMultiplier_orthogonal_eq_range hQ₁_top hQ₁
  obtain ⟨θ₂, hθ₂, hr₂⟩ := exists_isInnerMultiplier_orthogonal_eq_range hQ₂_top hQ₂
  obtain ⟨h₁, hh₁⟩ := exists_toeplitz_eq_hardyBasis_zero_of_intertwine hQ₁ hQ₂ e he hθ₁ hθ₂ hr₁ hr₂
  obtain ⟨h₂, hh₂⟩ :=
    exists_toeplitz_eq_hardyBasis_zero_of_intertwine hQ₂ hQ₁ e.symm he_symm hθ₂ hθ₁ hr₂ hr₁
  obtain ⟨u, hu⟩ := eq_circle_smul_of_exists_toeplitz_eq hθ₁ hθ₂ hh₁ hh₂
  have hmod : hardyModelSubmodule θ₁ = hardyModelSubmodule θ₂ := by
    rw [hu, hardyModelSubmodule_circle_smul]
  have horth : Q₁.toSubmoduleᗮ = Q₂.toSubmoduleᗮ := by
    rw [← hr₁, ← hr₂, ← orthogonal_toSubmodule_hardyModelSubmodule_eq_range hθ₁,
      ← orthogonal_toSubmodule_hardyModelSubmodule_eq_range hθ₂, hmod]
  apply ClosedSubmodule.toSubmodule_injective
  rw [← Q₁.toSubmodule.orthogonal_orthogonal, ← Q₂.toSubmodule.orthogonal_orthogonal, horth]

/-- Model-subspace specialization of Sz.-Nagy--Foias uniqueness. -/
theorem hardyModelSubmodule_eq_of_equiv_intertwining_compressedShift
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂)
    (e : hardyModelSubmodule θ₁ ≃L[ℂ] hardyModelSubmodule θ₂)
    (he : e.toContinuousLinearMap ∘L compressedShift (hardyModelSubmodule θ₁) =
      compressedShift (hardyModelSubmodule θ₂) ∘L e.toContinuousLinearMap) :
    hardyModelSubmodule θ₁ = hardyModelSubmodule θ₂ ∧ ∃ u : Circle, θ₂ = (u : ℂ) • θ₁ := by
  have hQeq := eq_of_equiv_intertwining_compressedShift
    (fun _ hf ↦ hardyBackwardShift_mem_hardyModelSubmodule hθ₁.mem_hardyMultiplierAlgebra hf)
    (fun _ hf ↦ hardyBackwardShift_mem_hardyModelSubmodule hθ₂.mem_hardyMultiplierAlgebra hf)
    e he
  refine ⟨hQeq, eq_circle_smul_of_range_eq hθ₁ hθ₂ ?_⟩
  rw [← orthogonal_toSubmodule_hardyModelSubmodule_eq_range hθ₁,
    ← orthogonal_toSubmodule_hardyModelSubmodule_eq_range hθ₂, hQeq]

/-! ### Positive and Negative Sharpness Witnesses -/

private lemma finrank_modelSpace_singleton {w : ℂ}
    (hσ : ∀ i : Fin 1, (![w] : Fin 1 → ℂ) i ∈ Metric.ball (0 : ℂ) 1) :
    Module.finrank ℂ (hardyModelSubmodule (blaschkeBoundaryMultiplier ![w] hσ)) = 1 := by
  have hfin := finrank_modelSpace_repeatTuple (m := 1) (n := 1) hσ
    (fun a b _ ↦ Subsingleton.elim a b)
  have hmul : blaschkeBoundaryMultiplier (repeatTuple ![w] 1) (repeatTuple_mem_ball hσ 1) =
      blaschkeBoundaryMultiplier ![w] hσ := Lp.ext <| by
    filter_upwards [ae_blaschkeBoundaryMultiplier (repeatTuple ![w] 1) (repeatTuple_mem_ball hσ 1),
      ae_blaschkeBoundaryMultiplier ![w] hσ] with t h1 h2
    rw [h1, h2, finiteBlaschkeProd_repeatTuple, pow_one]
  have heq : (hardyModelSubmodule (blaschkeBoundaryMultiplier ![w] hσ)).toSubmodule =
      modelSpace (repeatTuple ![w] 1) (repeatTuple_mem_ball hσ 1) := by
    rw [toSubmodule_hardyModelSubmodule_blaschkeBoundaryMultiplier, modelSpace_def, modelSpace_def,
      hmul]
  have hrank : Module.finrank ℂ (hardyModelSubmodule (blaschkeBoundaryMultiplier ![w] hσ)) =
      Module.finrank ℂ (modelSpace (repeatTuple ![w] 1) (repeatTuple_mem_ball hσ 1)) :=
    (LinearEquiv.ofEq _ _ heq).finrank_eq
  rw [hrank, hfin, mul_one]

/-- Non-vacuous positive witness: on the nontrivial $1$-dimensional model space $K_{b_{1/2}}$,
$-I$ is a non-identity automorphism intertwining $S_{K_{b_{1/2}}}$. -/
theorem exists_nontrivial_hardyModelSubmodule_intertwining :
    ∃ (Q : ClosedSubmodule ℂ HardySpace),
      Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ (∀ f ∈ Q, hardyBackwardShift f ∈ Q) ∧
      ∃ e : Q ≃L[ℂ] Q,
        e ≠ ContinuousLinearEquiv.refl ℂ Q ∧
        e.toContinuousLinearMap ∘L compressedShift Q =
          compressedShift Q ∘L e.toContinuousLinearMap := by
  have hw : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  let hσ : ∀ i : Fin 1, (![(1 / 2 : ℂ)] : Fin 1 → ℂ) i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; exact hw
  let θ := blaschkeBoundaryMultiplier ![(1 / 2 : ℂ)] hσ
  let Q := hardyModelSubmodule θ
  have hQ_inv : ∀ f ∈ Q, hardyBackwardShift f ∈ Q := fun _ hf ↦
    hardyBackwardShift_mem_hardyModelSubmodule
      (blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ hσ) hf
  let k : HardySpace := HardySpace.reproducingKernel ⟨1 / 2, hσ 0⟩
  have hk_mem : k ∈ Q := by
    rw [mem_hardyModelSubmodule_iff]
    intro g
    rw [inner_eq_zero_symm, HardySpace.inner_reproducingKernel,
      diskFunction_toeplitz_blaschkeBoundaryMultiplier ![(1 / 2 : ℂ)] hσ g hw,
      Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one]
    simp [Complex.blaschkeFactor_self]
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ HardySpace.reproducingKernel_ne_zero ⟨1 / 2, hσ 0⟩
    (by rwa [hbot, ClosedSubmodule.mem_bot] at hk_mem)
  have hQ_ne_top : Q ≠ ⊤ := fun htop ↦ by
    have hf_mem : toeplitz θ (hardyBasis 0) ∈ Q := htop ▸ ClosedSubmodule.mem_top
    rw [mem_hardyModelSubmodule_iff] at hf_mem
    have h0 := hf_mem (hardyBasis 0)
    rw [inner_self_eq_zero, ← norm_eq_zero,
      norm_toeplitz_apply_eq_of_isInnerMultiplier
        (isInnerMultiplier_blaschkeBoundaryMultiplier _ hσ),
      hardyBasis.orthonormal.1 0] at h0
    exact one_ne_zero h0
  let e : Q ≃L[ℂ] Q :=
    { toFun := fun x ↦ -x
      map_add' := fun x y ↦ neg_add x y
      map_smul' := fun c x ↦ by simp
      invFun := fun x ↦ -x
      left_inv := fun x ↦ neg_neg x
      right_inv := fun x ↦ neg_neg x
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  have he_ne : e ≠ ContinuousLinearEquiv.refl ℂ Q := fun href ↦ by
    have hk_eq := congrArg (fun φ : Q ≃L[ℂ] Q ↦ (φ ⟨k, hk_mem⟩ : HardySpace)) href
    dsimp only [e, ContinuousLinearEquiv.refl_apply, Submodule.coe_neg] at hk_eq
    have h2k : (2 : ℂ) • k = 0 := by rw [two_smul, eq_neg_iff_add_eq_zero.mp hk_eq.symm]
    exact HardySpace.reproducingKernel_ne_zero ⟨1 / 2, hσ 0⟩
      ((smul_eq_zero.mp h2k).resolve_left (by norm_num))
  have he_comm : e.toContinuousLinearMap ∘L compressedShift Q =
      compressedShift Q ∘L e.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ (map_neg (compressedShift Q) x).symm
  exact ⟨Q, hQ_ne_bot, hQ_ne_top, hQ_inv, e, he_ne, he_comm⟩

/-- Negative witness: `⊤` and `hardyModelSubmodule (fourierLp ∞ 1)` are distinct and admit no
intertwining equivalence of compressed shifts. -/
theorem not_exists_equiv_intertwining_compressedShift_top_fourierLp_one :
    ¬ ∃ e : (⊤ : ClosedSubmodule ℂ HardySpace) ≃L[ℂ]
        hardyModelSubmodule (AddCircle.fourierLp (T := 1) ∞ 1),
      e.toContinuousLinearMap ∘L compressedShift ⊤ =
        compressedShift (hardyModelSubmodule (AddCircle.fourierLp (T := 1) ∞ 1)) ∘L
          e.toContinuousLinearMap := by
  rintro ⟨e, he⟩
  have hQ := eq_of_equiv_intertwining_compressedShift
    (fun _ _ ↦ ClosedSubmodule.mem_top)
    (fun _ hf ↦ hardyBackwardShift_mem_hardyModelSubmodule
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) hf)
    e he
  have hmem : hardyBasis 1 ∈ hardyModelSubmodule (AddCircle.fourierLp (T := 1) ∞ 1) := by
    rw [← hQ]; exact ClosedSubmodule.mem_top
  rw [mem_hardyModelSubmodule_iff] at hmem
  have h0 := hmem (hardyBasis 0)
  rw [toeplitz_fourierLp_one_hardyBasis, inner_self_eq_one_of_norm_eq_one
    (hardyBasis.orthonormal.1 1)] at h0
  exact one_ne_zero h0

/-- Negative witness: the $1$-dimensional model spaces $K_{b_0}$ and $K_{b_{1/2}}$ are distinct. -/
theorem hardyModelSubmodule_blaschke_zero_ne_half :
    hardyModelSubmodule (blaschkeBoundaryMultiplier ![(0 : ℂ)] fun i ↦ by
        rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num) ≠
    hardyModelSubmodule (blaschkeBoundaryMultiplier ![(1 / 2 : ℂ)] fun i ↦ by
        rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num) := by
  intro heq
  have hw0 : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hmem0 : hardyBasis 0 ∈ hardyModelSubmodule (blaschkeBoundaryMultiplier ![0] fun i ↦ by
      rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num) := by
    rw [mem_hardyModelSubmodule_iff]
    intro g
    rw [inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply, hardyBasis_repr, Nat.cast_zero,
      ← HardySpace.diskFunction_apply_zero,
      diskFunction_toeplitz_blaschkeBoundaryMultiplier _ _ g hw0,
      Complex.finiteBlaschkeProd_zero]
    simp
  rw [heq, mem_hardyModelSubmodule_iff] at hmem0
  have h0 := hmem0 (hardyBasis 0)
  rw [inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply, hardyBasis_repr, Nat.cast_zero,
    ← HardySpace.diskFunction_apply_zero,
    diskFunction_toeplitz_blaschkeBoundaryMultiplier _ _ (hardyBasis 0) hw0,
    Complex.finiteBlaschkeProd_zero, HardySpace.diskFunction_hardyBasis] at h0
  norm_num at h0

/-- Negative witness: $K_{b_0}$ and $K_{b_{1/2}}$ are isomorphic $1$-dimensional $S^*$-invariant
model spaces whose compressed shifts admit no intertwining equivalence. -/
theorem not_exists_equiv_intertwining_compressedShift_blaschke_zero_half :
    Nonempty (hardyModelSubmodule (blaschkeBoundaryMultiplier ![(0 : ℂ)] fun i ↦ by
        rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num) ≃L[ℂ]
      hardyModelSubmodule (blaschkeBoundaryMultiplier ![(1 / 2 : ℂ)] fun i ↦ by
        rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num)) ∧
    ¬ ∃ e : hardyModelSubmodule (blaschkeBoundaryMultiplier ![(0 : ℂ)] fun i ↦ by
          rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num) ≃L[ℂ]
        hardyModelSubmodule (blaschkeBoundaryMultiplier ![(1 / 2 : ℂ)] fun i ↦ by
          rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num),
      e.toContinuousLinearMap ∘L compressedShift _ =
        compressedShift _ ∘L e.toContinuousLinearMap := by
  let Q₀ := hardyModelSubmodule (blaschkeBoundaryMultiplier ![(0 : ℂ)] fun i ↦ by
    rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num)
  let Q₁ := hardyModelSubmodule (blaschkeBoundaryMultiplier ![(1 / 2 : ℂ)] fun i ↦ by
    rw [Fin.eq_zero i, Matrix.cons_val_zero, mem_ball_zero_iff]; norm_num)
  have hr0 : Module.finrank ℂ Q₀ = 1 := finrank_modelSpace_singleton _
  have hr1 : Module.finrank ℂ Q₁ = 1 := finrank_modelSpace_singleton _
  have : FiniteDimensional ℂ Q₀ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ Q₁ := Module.finite_of_finrank_pos (by omega)
  refine ⟨⟨(LinearEquiv.ofFinrankEq Q₀ Q₁ (hr0.trans hr1.symm)).toContinuousLinearEquiv⟩, ?_⟩
  rintro ⟨e, he⟩
  exact hardyModelSubmodule_blaschke_zero_ne_half <|
    eq_of_equiv_intertwining_compressedShift
      (fun _ hf ↦ hardyBackwardShift_mem_hardyModelSubmodule
        (blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _) hf)
      (fun _ hf ↦ hardyBackwardShift_mem_hardyModelSubmodule
        (blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _) hf)
      e he

/-- Sharpness of backward-shift invariance: without $S^*$-invariance on both subspaces, distinct
isomorphic closed subspaces can have intertwined compressed shifts. -/
theorem exists_equiv_intertwining_compressedShift_ne_of_not_backwardShift_invariant :
    ∃ (Q₁ Q₂ : ClosedSubmodule ℂ HardySpace),
      (∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁) ∧
      ¬ (∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂) ∧
      (∃ e : Q₁ ≃L[ℂ] Q₂,
        e.toContinuousLinearMap ∘L compressedShift Q₁ =
          compressedShift Q₂ ∘L e.toContinuousLinearMap) ∧
      Q₁ ≠ Q₂ := by
  let Q₁ : ClosedSubmodule ℂ HardySpace := hardyModelSubmodule (AddCircle.fourierLp (T := 1) ∞ 1)
  let S₁ : Submodule ℂ HardySpace := Submodule.span ℂ {hardyBasis 1}
  have : FiniteDimensional ℂ S₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  let Q₂ : ClosedSubmodule ℂ HardySpace := ⟨S₁, S₁.isClosed_of_finiteDimensional⟩
  have hQ₁_inv : ∀ f ∈ Q₁, hardyBackwardShift f ∈ Q₁ := fun _ hf ↦
    hardyBackwardShift_mem_hardyModelSubmodule
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) hf
  have h0_not_Q₂ : hardyBasis 0 ∉ Q₂ := by
    intro h0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h0
    have hinner := congrArg (fun f : HardySpace ↦ ⟪hardyBasis 0, f⟫_ℂ) hc
    rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 0),
      orthonormal_iff_ite.mp hardyBasis.orthonormal 0 1, ite_eq_right zero_ne_one, mul_zero]
      at hinner
    exact zero_ne_one hinner
  have hQ₂_not_inv : ¬ (∀ f ∈ Q₂, hardyBackwardShift f ∈ Q₂) := fun h ↦
    h0_not_Q₂ (by
      have h1 : hardyBasis 1 ∈ Q₂ := Submodule.subset_span (Set.mem_singleton _)
      simpa only [hardyBackwardShift_hardyBasis_succ] using h (hardyBasis 1) h1)
  have hQ₁_span : Q₁.toSubmodule = Submodule.span ℂ {hardyBasis 0} := by
    ext f
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨hardyBasis.repr f 0, hardyBasis.repr.injective ?_⟩
      ext k
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
        lp.single_apply]
      cases k with
      | zero => simp
      | succ m =>
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), mul_zero]
        rw [ClosedSubmodule.mem_toSubmodule_iff, mem_hardyModelSubmodule_iff] at hf
        rw [HilbertBasis.repr_apply_apply, ← toeplitz_fourierLp_one_hardyBasis m]
        exact (hf (hardyBasis m)).symm
    · rintro ⟨c, rfl⟩
      rw [ClosedSubmodule.mem_toSubmodule_iff, mem_hardyModelSubmodule_iff]
      intro g
      rw [inner_smul_right, ← inner_conj_symm _ (hardyBasis 0), ← HilbertBasis.repr_apply_apply,
        hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub,
        HardySpace.fourierCoeff_eq_zero g (by omega), map_zero, mul_zero]
  have hne0 : ∀ k : ℕ, hardyBasis k ≠ 0 := fun k hk ↦ by
    have h1 := hardyBasis.orthonormal.1 k; rw [hk, norm_zero] at h1; exact zero_ne_one h1
  have hr1 : Module.finrank ℂ Q₁ = 1 :=
    (LinearEquiv.ofEq _ _ hQ₁_span).finrank_eq.trans (finrank_span_singleton (hne0 0))
  have hr2 : Module.finrank ℂ Q₂ = 1 := finrank_span_singleton (hne0 1)
  have : FiniteDimensional ℂ Q₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ Q₂ := Module.finite_of_finrank_pos (by omega)
  let e : Q₁ ≃L[ℂ] Q₂ :=
    (LinearEquiv.ofFinrankEq Q₁ Q₂ (hr1.trans hr2.symm)).toContinuousLinearEquiv
  have hcomp1 : compressedShift Q₁ = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    rw [coe_compressedShift_apply, zero_apply, Submodule.coe_zero,
      ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, hardyShift_def]
    exact Submodule.le_orthogonal_orthogonal _ ⟨(x : HardySpace), rfl⟩
  have hcomp2 : compressedShift Q₂ = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
    rw [coe_compressedShift_apply, zero_apply, Submodule.coe_zero,
      ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change ⟪d • hardyBasis 1, hardyShift (x : HardySpace)⟫_ℂ = 0
    rw [← hc, map_smul, hardyShift_hardyBasis, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp hardyBasis.orthonormal 1 2, ite_eq_right (by decide), mul_zero,
      mul_zero]
  have he : e.toContinuousLinearMap ∘L compressedShift Q₁ =
      compressedShift Q₂ ∘L e.toContinuousLinearMap := by
    rw [hcomp1, hcomp2, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  have hne : Q₁ ≠ Q₂ := fun heq ↦ h0_not_Q₂ <| heq ▸ by
    rw [← ClosedSubmodule.mem_toSubmodule_iff, hQ₁_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact ⟨Q₁, Q₂, hQ₁_inv, hQ₂_not_inv, ⟨e, he⟩, hne⟩

end UniquenessOfCompressedShifts

end HardyModel
