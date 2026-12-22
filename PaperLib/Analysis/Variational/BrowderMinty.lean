module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# The Browder–Minty Theorem and Reflexive Variational Inequalities

This module develops hemicontinuity, monotonicity, strict and strong monotonicity, and
anchor-relative coercivity for dual-valued nonlinear operators `A : E → StrongDual ℝ E` on subsets
of real seminormed and normed spaces, proves Minty's convex linearization equivalence for
Stampacchia variational inequalities, establishes the reflexive Hartman–Stampacchia and coercive
variational inequality existence theorems via the Knaster–Kuratowski–Mazurkiewicz theorem on
`WeakSpace ℝ E`, derives affine-subspace variational equation corollaries in reflexive Banach and
Hilbert spaces together with the global Browder–Minty surjectivity and bijectivity theorems, and
provides infinite-dimensional nonlinear witnesses on `ℓ²(ℕ)` alongside sharpness counterexamples.

## Main declarations

* `NonlinearAnalysis.IsHemicontinuousDualOn`, `NonlinearAnalysis.IsHemicontinuousDual`,
  `NonlinearAnalysis.isHemicontinuousDualOn_of_continuousOn`,
  `NonlinearAnalysis.isHemicontinuousDual_of_continuous`,
  `NonlinearAnalysis.IsHemicontinuousDual.isHemicontinuousDualOn`,
  `NonlinearAnalysis.IsHemicontinuousDualOn.comp_continuousLinearMap`,
  `NonlinearAnalysis.IsHemicontinuousDual.comp_continuousLinearMap`.
* `NonlinearAnalysis.IsMonotoneDualOn`, `NonlinearAnalysis.IsStrictlyMonotoneDualOn`,
  `NonlinearAnalysis.IsStronglyMonotoneDualOn`, `NonlinearAnalysis.IsMonotoneDual`,
  `NonlinearAnalysis.IsStrictlyMonotoneDual`, `NonlinearAnalysis.IsStronglyMonotoneDual`,
  `NonlinearAnalysis.IsStronglyMonotoneDualOn.isStrictlyMonotoneDualOn`,
  `NonlinearAnalysis.IsStrictlyMonotoneDualOn.isMonotoneDualOn`,
  `NonlinearAnalysis.IsMonotoneDualOn.comp_continuousLinearMap`,
  `NonlinearAnalysis.IsStrictlyMonotoneDualOn.comp_continuousLinearMap`,
  `NonlinearAnalysis.IsStronglyMonotoneDualOn.comp_continuousLinearMap`.
* `NonlinearAnalysis.IsDualCoerciveOn`, `NonlinearAnalysis.isDualCoerciveOn_of_isBounded`,
  `NonlinearAnalysis.isDualCoerciveOn_of_quadratic_lower`,
  `NonlinearAnalysis.isDualCoerciveOn_of_rpow_lower`,
  `NonlinearAnalysis.IsStronglyMonotoneDualOn.isDualCoerciveOn`,
  `NonlinearAnalysis.IsDualCoerciveOn.comp_continuousLinearMap`.
* `NonlinearAnalysis.IsDualVariationalInequalitySol`,
  `NonlinearAnalysis.eq_of_isDualVariationalInequalitySol_of_isStrictlyMonotoneDualOn`,
  `NonlinearAnalysis.isDualVariationalInequalitySol_iff_minty`,
  `NonlinearAnalysis.isClosed_setOf_isDualVariationalInequalitySol`,
  `NonlinearAnalysis.convex_setOf_isDualVariationalInequalitySol`.
* `NonlinearAnalysis.exists_isDualVariationalInequalitySol_of_isBounded`,
  `NonlinearAnalysis.exists_isDualVariationalInequalitySol_of_isDualCoerciveOn`,
  `NonlinearAnalysis.existsUnique_isDualVariationalInequalitySol_of_isDualCoerciveOn`,
  `NonlinearAnalysis.exists_affine_subspace_dual_eq`,
  `NonlinearAnalysis.existsUnique_affine_subspace_dual_eq`,
  `NonlinearAnalysis.exists_hilbert_affine_subspace_variational_eq`,
  `NonlinearAnalysis.existsUnique_hilbert_affine_subspace_variational_eq`,
  `NonlinearAnalysis.browder_minty_surjective`, `NonlinearAnalysis.browder_minty_bijective`,
  `NonlinearAnalysis.browder_minty_hilbert_surjective`,
  `NonlinearAnalysis.browder_minty_hilbert_bijective`.
* `NonlinearAnalysis.bijective_lp_two_add_norm_sq_smul`,
  `NonlinearAnalysis.strictMono_and_not_surjective_div_one_add_abs`,
  `NonlinearAnalysis.exists_ne_isDualVariationalInequalitySol_Icc_zero`.

## References

* Dambaru Bhatta, Saugata Ghosh, S. M. Mallikarjunaiah, *Computational investigation of
  crack-tip fields in a compressed nonlinear strain-limiting material*, arXiv:2508.07175 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace NonlinearAnalysis

/-! ### Hemicontinuity of dual-valued operators -/

section HemicontinuousDual

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dual-valued operator `A : E → StrongDual ℝ E` is hemicontinuous on `C : Set E` if for all
`u, v ∈ C` and `w : E`, the scalar pairing `t ↦ A ((1 - t) • u + t • v) w` is continuous on
`Set.Icc 0 1`. -/
def IsHemicontinuousDualOn (A : E → StrongDual ℝ E) (C : Set E) : Prop :=
  ∀ ⦃u v : E⦄, u ∈ C → v ∈ C → ∀ w : E,
    ContinuousOn (fun t : ℝ ↦ A ((1 - t) • u + t • v) w) (Icc 0 1)

/-- Definitional characterization of `IsHemicontinuousDualOn A C`. -/
theorem isHemicontinuousDualOn_def (A : E → StrongDual ℝ E) (C : Set E) :
    IsHemicontinuousDualOn A C ↔ ∀ ⦃u v : E⦄, u ∈ C → v ∈ C → ∀ w : E,
      ContinuousOn (fun t : ℝ ↦ A ((1 - t) • u + t • v) w) (Icc 0 1) := Iff.rfl

/-- Simp characterization of `IsHemicontinuousDualOn A C` along convex segments. -/
@[simp, grind =]
theorem isHemicontinuousDualOn_iff {A : E → StrongDual ℝ E} {C : Set E} :
    IsHemicontinuousDualOn A C ↔ ∀ ⦃u v : E⦄, u ∈ C → v ∈ C → ∀ w : E,
      ContinuousOn (fun t : ℝ ↦ A ((1 - t) • u + t • v) w) (Icc 0 1) := Iff.rfl

/-- A dual-valued operator `A : E → StrongDual ℝ E` is globally hemicontinuous if for all
`u, v, w : E`, the scalar pairing `t ↦ A (u + t • v) w` is continuous on `ℝ`. -/
def IsHemicontinuousDual (A : E → StrongDual ℝ E) : Prop :=
  ∀ u v w : E, Continuous fun t : ℝ ↦ A (u + t • v) w

/-- Definitional characterization of `IsHemicontinuousDual A`. -/
theorem isHemicontinuousDual_def (A : E → StrongDual ℝ E) :
    IsHemicontinuousDual A ↔ ∀ u v w : E, Continuous fun t : ℝ ↦ A (u + t • v) w := Iff.rfl

/-- Simp characterization of `IsHemicontinuousDual A` along real lines. -/
@[simp, grind =]
theorem isHemicontinuousDual_iff {A : E → StrongDual ℝ E} :
    IsHemicontinuousDual A ↔ ∀ u v w : E, Continuous fun t : ℝ ↦ A (u + t • v) w := Iff.rfl

/-- Global hemicontinuity restricts to `IsHemicontinuousDualOn A C` on every subset `C ⊆ E`. -/
theorem IsHemicontinuousDual.isHemicontinuousDualOn {A : E → StrongDual ℝ E}
    (hA : IsHemicontinuousDual A) (C : Set E) : IsHemicontinuousDualOn A C := fun u v _ _ w ↦ by
  have hseg : ∀ t : ℝ, (1 - t) • u + t • v = u + t • (v - u) := fun t ↦ by
    rw [sub_smul, one_smul, smul_sub]
    abel
  simp_rw [hseg]
  exact (hA u (v - u) w).continuousOn

/-- Hemicontinuity on `Set.univ` is equivalent to global hemicontinuity `IsHemicontinuousDual`. -/
theorem isHemicontinuousDualOn_univ {A : E → StrongDual ℝ E} :
    IsHemicontinuousDualOn A univ ↔ IsHemicontinuousDual A := by
  refine ⟨fun h u v w ↦ continuous_iff_continuousAt.mpr fun t₀ ↦ ?_,
    fun h ↦ h.isHemicontinuousDualOn univ⟩
  let u' : E := u + (t₀ - 1) • v
  let v' : E := u + (t₀ + 1) • v
  let s : ℝ → ℝ := fun t ↦ (t - (t₀ - 1)) / 2
  have hs_cont : Continuous s := (continuous_id.sub continuous_const).div_const 2
  have hs_maps : MapsTo s (Icc (t₀ - 1) (t₀ + 1)) (Icc 0 1) := fun t ht ↦
    ⟨by dsimp only [s]; linarith [ht.1], by dsimp only [s]; linarith [ht.2]⟩
  have hline : ∀ t : ℝ, (1 - s t) • u' + s t • v' = u + t • v := fun t ↦ by
    have h1 : (1 - s t) + s t = 1 := sub_add_cancel 1 (s t)
    have h2 : (1 - s t) * (t₀ - 1) + s t * (t₀ + 1) = t := by dsimp only [s]; ring
    calc (1 - s t) • (u + (t₀ - 1) • v) + s t • (u + (t₀ + 1) • v)
        = ((1 - s t) + s t) • u + ((1 - s t) * (t₀ - 1) + s t * (t₀ + 1)) • v := by
          rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
          abel
      _ = u + t • v := by rw [h1, h2, one_smul]
  have hcont_on : ContinuousOn (fun t : ℝ ↦ A (u + t • v) w) (Icc (t₀ - 1) (t₀ + 1)) := by
    simp_rw [← hline]
    exact (h (mem_univ u') (mem_univ v') w).comp hs_cont.continuousOn hs_maps
  exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Hemicontinuity on subsets is anti-monotone in the subset. -/
theorem IsHemicontinuousDualOn.mono {A : E → StrongDual ℝ E} {C D : Set E}
    (hA : IsHemicontinuousDualOn A D) (hCD : C ⊆ D) : IsHemicontinuousDualOn A C :=
  fun _ _ hu hv w ↦ hA (hCD hu) (hCD hv) w

/-- Every operator is vacuously hemicontinuous on the empty set. -/
theorem isHemicontinuousDualOn_empty (A : E → StrongDual ℝ E) :
    IsHemicontinuousDualOn A ∅ := fun _ _ hu ↦ False.elim hu

/-- Every norm-continuous operator `A : E → StrongDual ℝ E` is globally hemicontinuous. -/
theorem isHemicontinuousDual_of_continuous {A : E → StrongDual ℝ E} (hA : Continuous A) :
    IsHemicontinuousDual A := fun _ _ w ↦
  (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
    (hA.comp (continuous_const.add (continuous_id.smul continuous_const)))

/-- Every norm-continuous operator `A : E → StrongDual ℝ E` on a convex set `C` is hemicontinuous
on `C`. -/
theorem isHemicontinuousDualOn_of_continuousOn {A : E → StrongDual ℝ E} {C : Set E}
    (hA : ContinuousOn A C) (hC : Convex ℝ C) : IsHemicontinuousDualOn A C := fun u v hu hv w ↦ by
  have hseg_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) • u + t • v) (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ (1 - t) • u + t • v) (Icc 0 1) C := fun t ht ↦
    hC hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_continuousOn (hA.comp hseg_cont hmaps)

/-- The zero operator `0 : E → StrongDual ℝ E` is globally hemicontinuous. -/
theorem isHemicontinuousDual_zero : IsHemicontinuousDual (0 : E → StrongDual ℝ E) :=
  isHemicontinuousDual_of_continuous continuous_const

/-- The zero operator `0 : E → StrongDual ℝ E` is hemicontinuous on every subset `C ⊆ E`. -/
theorem isHemicontinuousDualOn_zero (C : Set E) :
    IsHemicontinuousDualOn (0 : E → StrongDual ℝ E) C :=
  isHemicontinuousDual_zero.isHemicontinuousDualOn C

/-- Every constant functional `fun _ ↦ η` is globally hemicontinuous. -/
theorem isHemicontinuousDual_const (η : StrongDual ℝ E) :
    IsHemicontinuousDual (fun _ : E ↦ η) := isHemicontinuousDual_of_continuous continuous_const

/-- Every constant functional `fun _ ↦ η` is hemicontinuous on every subset `C ⊆ E`. -/
theorem isHemicontinuousDualOn_const (η : StrongDual ℝ E) (C : Set E) :
    IsHemicontinuousDualOn (fun _ : E ↦ η) C :=
  (isHemicontinuousDual_const η).isHemicontinuousDualOn C

/-- Every continuous linear operator `L : E →L[ℝ] StrongDual ℝ E` is globally hemicontinuous. -/
theorem isHemicontinuousDual_continuousLinearMap (L : E →L[ℝ] StrongDual ℝ E) :
    IsHemicontinuousDual L := isHemicontinuousDual_of_continuous L.continuous

/-- Every continuous linear operator `L : E →L[ℝ] StrongDual ℝ E` is hemicontinuous on any subset
`C ⊆ E`. -/
theorem isHemicontinuousDualOn_continuousLinearMap (L : E →L[ℝ] StrongDual ℝ E) (C : Set E) :
    IsHemicontinuousDualOn L C :=
  (isHemicontinuousDual_continuousLinearMap L).isHemicontinuousDualOn C

/-- Pointwise addition preserves global hemicontinuity. -/
theorem IsHemicontinuousDual.add {A₁ A₂ : E → StrongDual ℝ E}
    (h₁ : IsHemicontinuousDual A₁) (h₂ : IsHemicontinuousDual A₂) :
    IsHemicontinuousDual (A₁ + A₂) := fun u v w ↦ (h₁ u v w).add (h₂ u v w)

/-- Pointwise addition preserves subset hemicontinuity. -/
theorem IsHemicontinuousDualOn.add {A₁ A₂ : E → StrongDual ℝ E} {C : Set E}
    (h₁ : IsHemicontinuousDualOn A₁ C) (h₂ : IsHemicontinuousDualOn A₂ C) :
    IsHemicontinuousDualOn (A₁ + A₂) C := fun _ _ hu hv w ↦ (h₁ hu hv w).add (h₂ hu hv w)

/-- Pointwise negation preserves global hemicontinuity. -/
theorem IsHemicontinuousDual.neg {A : E → StrongDual ℝ E} (hA : IsHemicontinuousDual A) :
    IsHemicontinuousDual (-A) := fun u v w ↦ (hA u v w).neg

/-- Pointwise negation preserves subset hemicontinuity. -/
theorem IsHemicontinuousDualOn.neg {A : E → StrongDual ℝ E} {C : Set E}
    (hA : IsHemicontinuousDualOn A C) : IsHemicontinuousDualOn (-A) C :=
  fun _ _ hu hv w ↦ (hA hu hv w).neg

/-- Pointwise subtraction preserves global hemicontinuity. -/
theorem IsHemicontinuousDual.sub {A₁ A₂ : E → StrongDual ℝ E}
    (h₁ : IsHemicontinuousDual A₁) (h₂ : IsHemicontinuousDual A₂) :
    IsHemicontinuousDual (A₁ - A₂) := fun u v w ↦ (h₁ u v w).sub (h₂ u v w)

/-- Pointwise subtraction preserves subset hemicontinuity. -/
theorem IsHemicontinuousDualOn.sub {A₁ A₂ : E → StrongDual ℝ E} {C : Set E}
    (h₁ : IsHemicontinuousDualOn A₁ C) (h₂ : IsHemicontinuousDualOn A₂ C) :
    IsHemicontinuousDualOn (A₁ - A₂) C := fun _ _ hu hv w ↦ (h₁ hu hv w).sub (h₂ hu hv w)

/-- Pointwise real scalar multiplication preserves global hemicontinuity. -/
theorem IsHemicontinuousDual.smul {A : E → StrongDual ℝ E}
    (hA : IsHemicontinuousDual A) (r : ℝ) : IsHemicontinuousDual (r • A) :=
  fun u v w ↦ continuous_const.mul (hA u v w)

/-- Pointwise real scalar multiplication preserves subset hemicontinuity. -/
theorem IsHemicontinuousDualOn.smul {A : E → StrongDual ℝ E} {C : Set E}
    (hA : IsHemicontinuousDualOn A C) (r : ℝ) : IsHemicontinuousDualOn (r • A) C :=
  fun _ _ hu hv w ↦ continuousOn_const.mul (hA hu hv w)

end HemicontinuousDual

section HemicontinuousPullback

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` along `B : F →L[ℝ] E` preserves global
hemicontinuity. -/
theorem IsHemicontinuousDual.comp_continuousLinearMap {A : E → StrongDual ℝ E}
    (hA : IsHemicontinuousDual A) (B : F →L[ℝ] E) :
    IsHemicontinuousDual (fun u ↦ (A (B u)).comp B) := fun u v w ↦ by
  simpa only [ContinuousLinearMap.comp_apply, map_add, map_smul] using hA (B u) (B v) (B w)

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` along `B : F →L[ℝ] E` mapping `C ⊆ F` into
`D ⊆ E` preserves subset hemicontinuity. -/
theorem IsHemicontinuousDualOn.comp_continuousLinearMap {A : E → StrongDual ℝ E} {D : Set E}
    {C : Set F} (hA : IsHemicontinuousDualOn A D) (B : F →L[ℝ] E) (hBC : MapsTo B C D) :
    IsHemicontinuousDualOn (fun u ↦ (A (B u)).comp B) C := fun u v hu hv w ↦ by
  simpa only [ContinuousLinearMap.comp_apply, map_add, map_smul] using
    hA (hBC hu) (hBC hv) (B w)

end HemicontinuousPullback

/-! ### Monotonicity, strict monotonicity, and strong monotonicity -/

section MonotoneDual

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dual-valued operator `A : E → StrongDual ℝ E` is monotone on `C : Set E` if
`0 ≤ (A u - A v) (u - v)` for all `u, v ∈ C`. -/
def IsMonotoneDualOn (A : E → StrongDual ℝ E) (C : Set E) : Prop :=
  ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → 0 ≤ (A u - A v) (u - v)

/-- Definitional characterization of `IsMonotoneDualOn A C`. -/
theorem isMonotoneDualOn_def (A : E → StrongDual ℝ E) (C : Set E) :
    IsMonotoneDualOn A C ↔ ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsMonotoneDualOn A C`. -/
@[simp, grind =]
theorem isMonotoneDualOn_iff {A : E → StrongDual ℝ E} {C : Set E} :
    IsMonotoneDualOn A C ↔ ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- A dual-valued operator `A : E → StrongDual ℝ E` is strictly monotone on `C : Set E` if
`0 < (A u - A v) (u - v)` for all distinct `u, v ∈ C`. -/
def IsStrictlyMonotoneDualOn (A : E → StrongDual ℝ E) (C : Set E) : Prop :=
  ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → u ≠ v → 0 < (A u - A v) (u - v)

/-- Definitional characterization of `IsStrictlyMonotoneDualOn A C`. -/
theorem isStrictlyMonotoneDualOn_def (A : E → StrongDual ℝ E) (C : Set E) :
    IsStrictlyMonotoneDualOn A C ↔
      ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → u ≠ v → 0 < (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsStrictlyMonotoneDualOn A C`. -/
@[simp, grind =]
theorem isStrictlyMonotoneDualOn_iff {A : E → StrongDual ℝ E} {C : Set E} :
    IsStrictlyMonotoneDualOn A C ↔
      ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → u ≠ v → 0 < (A u - A v) (u - v) := Iff.rfl

/-- A dual-valued operator `A : E → StrongDual ℝ E` is `m`-strongly monotone on `C : Set E` if
`m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)` for all `u, v ∈ C`. -/
def IsStronglyMonotoneDualOn (A : E → StrongDual ℝ E) (C : Set E) (m : ℝ) : Prop :=
  ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)

/-- Definitional characterization of `IsStronglyMonotoneDualOn A C m`. -/
theorem isStronglyMonotoneDualOn_def (A : E → StrongDual ℝ E) (C : Set E) (m : ℝ) :
    IsStronglyMonotoneDualOn A C m ↔
      ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsStronglyMonotoneDualOn A C m`. -/
@[simp, grind =]
theorem isStronglyMonotoneDualOn_iff {A : E → StrongDual ℝ E} {C : Set E} {m : ℝ} :
    IsStronglyMonotoneDualOn A C m ↔
      ∀ ⦃u : E⦄, u ∈ C → ∀ ⦃v : E⦄, v ∈ C → m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- A dual-valued operator `A : E → StrongDual ℝ E` is globally monotone if
`0 ≤ (A u - A v) (u - v)` for all `u, v : E`. -/
def IsMonotoneDual (A : E → StrongDual ℝ E) : Prop :=
  ∀ u v : E, 0 ≤ (A u - A v) (u - v)

/-- Definitional characterization of `IsMonotoneDual A`. -/
theorem isMonotoneDual_def (A : E → StrongDual ℝ E) :
    IsMonotoneDual A ↔ ∀ u v : E, 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsMonotoneDual A`. -/
@[simp, grind =]
theorem isMonotoneDual_iff {A : E → StrongDual ℝ E} :
    IsMonotoneDual A ↔ ∀ u v : E, 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- A dual-valued operator `A : E → StrongDual ℝ E` is globally strictly monotone if
`0 < (A u - A v) (u - v)` whenever `u ≠ v`. -/
def IsStrictlyMonotoneDual (A : E → StrongDual ℝ E) : Prop :=
  ∀ ⦃u v : E⦄, u ≠ v → 0 < (A u - A v) (u - v)

/-- Definitional characterization of `IsStrictlyMonotoneDual A`. -/
theorem isStrictlyMonotoneDual_def (A : E → StrongDual ℝ E) :
    IsStrictlyMonotoneDual A ↔ ∀ ⦃u v : E⦄, u ≠ v → 0 < (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsStrictlyMonotoneDual A`. -/
@[simp, grind =]
theorem isStrictlyMonotoneDual_iff {A : E → StrongDual ℝ E} :
    IsStrictlyMonotoneDual A ↔ ∀ ⦃u v : E⦄, u ≠ v → 0 < (A u - A v) (u - v) := Iff.rfl

/-- A dual-valued operator `A : E → StrongDual ℝ E` is globally `m`-strongly monotone if
`m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)` for all `u, v : E`. -/
def IsStronglyMonotoneDual (A : E → StrongDual ℝ E) (m : ℝ) : Prop :=
  ∀ u v : E, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)

/-- Definitional characterization of `IsStronglyMonotoneDual A m`. -/
theorem isStronglyMonotoneDual_def (A : E → StrongDual ℝ E) (m : ℝ) :
    IsStronglyMonotoneDual A m ↔ ∀ u v : E, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Simp characterization of `IsStronglyMonotoneDual A m`. -/
@[simp, grind =]
theorem isStronglyMonotoneDual_iff {A : E → StrongDual ℝ E} {m : ℝ} :
    IsStronglyMonotoneDual A m ↔ ∀ u v : E, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- Monotonicity on `Set.univ` coincides with `IsMonotoneDual`. -/
theorem isMonotoneDualOn_univ {A : E → StrongDual ℝ E} :
    IsMonotoneDualOn A univ ↔ IsMonotoneDual A := by simp

/-- Strict monotonicity on `Set.univ` coincides with `IsStrictlyMonotoneDual`. -/
theorem isStrictlyMonotoneDualOn_univ {A : E → StrongDual ℝ E} :
    IsStrictlyMonotoneDualOn A univ ↔ IsStrictlyMonotoneDual A := by simp

/-- Strong monotonicity on `Set.univ` coincides with `IsStronglyMonotoneDual`. -/
theorem isStronglyMonotoneDualOn_univ {A : E → StrongDual ℝ E} {m : ℝ} :
    IsStronglyMonotoneDualOn A univ m ↔ IsStronglyMonotoneDual A m := by simp

/-- Global monotonicity restricts to every subset `C ⊆ E`. -/
theorem IsMonotoneDual.isMonotoneDualOn {A : E → StrongDual ℝ E}
    (hA : IsMonotoneDual A) (C : Set E) : IsMonotoneDualOn A C := fun u _ v _ ↦ hA u v

/-- Global strict monotonicity restricts to every subset `C ⊆ E`. -/
theorem IsStrictlyMonotoneDual.isStrictlyMonotoneDualOn {A : E → StrongDual ℝ E}
    (hA : IsStrictlyMonotoneDual A) (C : Set E) : IsStrictlyMonotoneDualOn A C :=
  fun _ _ _ _ hne ↦ hA hne

/-- Global `m`-strong monotonicity restricts to every subset `C ⊆ E`. -/
theorem IsStronglyMonotoneDual.isStronglyMonotoneDualOn {A : E → StrongDual ℝ E} {m : ℝ}
    (hA : IsStronglyMonotoneDual A m) (C : Set E) : IsStronglyMonotoneDualOn A C m :=
  fun u _ v _ ↦ hA u v

/-- Subset monotonicity is anti-monotone in the subset. -/
theorem IsMonotoneDualOn.mono {A : E → StrongDual ℝ E} {C D : Set E}
    (hA : IsMonotoneDualOn A D) (hCD : C ⊆ D) : IsMonotoneDualOn A C :=
  fun _ hu _ hv ↦ hA (hCD hu) (hCD hv)

/-- Subset strict monotonicity is anti-monotone in the subset. -/
theorem IsStrictlyMonotoneDualOn.mono {A : E → StrongDual ℝ E} {C D : Set E}
    (hA : IsStrictlyMonotoneDualOn A D) (hCD : C ⊆ D) : IsStrictlyMonotoneDualOn A C :=
  fun _ hu _ hv hne ↦ hA (hCD hu) (hCD hv) hne

/-- Subset `m`-strong monotonicity is anti-monotone in `C` and `m`. -/
theorem IsStronglyMonotoneDualOn.mono {A : E → StrongDual ℝ E} {C D : Set E} {m m' : ℝ}
    (hA : IsStronglyMonotoneDualOn A D m) (hCD : C ⊆ D) (hm : m' ≤ m) :
    IsStronglyMonotoneDualOn A C m' := fun u hu v hv ↦
  (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖u - v‖)).trans (hA (hCD hu) (hCD hv))

/-- Global `m`-strong monotonicity is anti-monotone in the modulus `m`. -/
theorem IsStronglyMonotoneDual.mono {A : E → StrongDual ℝ E} {m m' : ℝ}
    (hA : IsStronglyMonotoneDual A m) (hm : m' ≤ m) : IsStronglyMonotoneDual A m' :=
  fun u v ↦ (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖u - v‖)).trans (hA u v)

/-- Every strictly monotone operator on `C` is monotone on `C`. -/
theorem IsStrictlyMonotoneDualOn.isMonotoneDualOn {A : E → StrongDual ℝ E} {C : Set E}
    (hA : IsStrictlyMonotoneDualOn A C) : IsMonotoneDualOn A C := fun u hu v hv ↦ by
  rcases eq_or_ne u v with rfl | hne; · simp
  exact (hA hu hv hne).le

/-- Every globally strictly monotone operator is globally monotone. -/
theorem IsStrictlyMonotoneDual.isMonotoneDual {A : E → StrongDual ℝ E}
    (hA : IsStrictlyMonotoneDual A) : IsMonotoneDual A :=
  isMonotoneDualOn_univ.mp (hA.isStrictlyMonotoneDualOn univ).isMonotoneDualOn

/-- Every `m`-strongly monotone operator on `C` with `0 ≤ m` is monotone on `C`. -/
theorem IsStronglyMonotoneDualOn.isMonotoneDualOn {A : E → StrongDual ℝ E} {C : Set E} {m : ℝ}
    (hA : IsStronglyMonotoneDualOn A C m) (hm : 0 ≤ m) : IsMonotoneDualOn A C :=
  fun u hu v hv ↦ (mul_nonneg hm (sq_nonneg ‖u - v‖)).trans (hA hu hv)

/-- Every globally `m`-strongly monotone operator with `0 ≤ m` is globally monotone. -/
theorem IsStronglyMonotoneDual.isMonotoneDual {A : E → StrongDual ℝ E} {m : ℝ}
    (hA : IsStronglyMonotoneDual A m) (hm : 0 ≤ m) : IsMonotoneDual A :=
  fun u v ↦ (mul_nonneg hm (sq_nonneg ‖u - v‖)).trans (hA u v)

/-- Every strictly monotone operator on `C` is injective on `C`. -/
theorem IsStrictlyMonotoneDualOn.injOn {A : E → StrongDual ℝ E} {C : Set E}
    (hA : IsStrictlyMonotoneDualOn A C) : InjOn A C := fun _ hu _ hv huv ↦ by
  by_contra hne; have hpos := hA hu hv hne; simp [huv] at hpos

/-- Every globally strictly monotone operator is injective. -/
theorem IsStrictlyMonotoneDual.injective {A : E → StrongDual ℝ E}
    (hA : IsStrictlyMonotoneDual A) : Injective A := fun _ _ huv ↦ by
  by_contra hne; have hpos := hA hne; simp [huv] at hpos

/-- The zero operator is globally monotone. -/
theorem isMonotoneDual_zero : IsMonotoneDual (0 : E → StrongDual ℝ E) := by simp

/-- The zero operator is monotone on every subset `C ⊆ E`. -/
theorem isMonotoneDualOn_zero (C : Set E) : IsMonotoneDualOn (0 : E → StrongDual ℝ E) C := by simp

/-- Every constant functional is globally monotone. -/
theorem isMonotoneDual_const (η : StrongDual ℝ E) : IsMonotoneDual (fun _ : E ↦ η) := by simp

/-- Every constant functional is monotone on every subset `C ⊆ E`. -/
theorem isMonotoneDualOn_const (η : StrongDual ℝ E) (C : Set E) :
    IsMonotoneDualOn (fun _ : E ↦ η) C := by simp

private lemma add_sub_apply_sub (A₁ A₂ : E → StrongDual ℝ E) (u v : E) :
    ((A₁ + A₂) u - (A₁ + A₂) v) (u - v) = (A₁ u - A₁ v) (u - v) + (A₂ u - A₂ v) (u - v) := by
  simp only [Pi.add_apply, sub_apply, add_apply]; ring

private lemma smul_sub_apply_sub (A : E → StrongDual ℝ E) (r : ℝ) (u v : E) :
    ((r • A) u - (r • A) v) (u - v) = r * ((A u - A v) (u - v)) := by
  simp only [Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- Pointwise sums preserve subset monotonicity. -/
theorem IsMonotoneDualOn.add {A₁ A₂ : E → StrongDual ℝ E} {C : Set E}
    (h₁ : IsMonotoneDualOn A₁ C) (h₂ : IsMonotoneDualOn A₂ C) :
    IsMonotoneDualOn (A₁ + A₂) C := fun u hu v hv ↦ by
  rw [add_sub_apply_sub]; exact add_nonneg (h₁ hu hv) (h₂ hu hv)

/-- Pointwise sums preserve global monotonicity. -/
theorem IsMonotoneDual.add {A₁ A₂ : E → StrongDual ℝ E}
    (h₁ : IsMonotoneDual A₁) (h₂ : IsMonotoneDual A₂) : IsMonotoneDual (A₁ + A₂) :=
  isMonotoneDualOn_univ.mp ((h₁.isMonotoneDualOn univ).add (h₂.isMonotoneDualOn univ))

/-- Adding a monotone operator to a strictly monotone operator on `C` preserves strict
monotonicity on `C`. -/
theorem IsStrictlyMonotoneDualOn.add_isMonotoneDualOn {A₁ A₂ : E → StrongDual ℝ E} {C : Set E}
    (h₁ : IsStrictlyMonotoneDualOn A₁ C) (h₂ : IsMonotoneDualOn A₂ C) :
    IsStrictlyMonotoneDualOn (A₁ + A₂) C := fun u hu v hv hne ↦ by
  rw [add_sub_apply_sub]; exact add_pos_of_pos_of_nonneg (h₁ hu hv hne) (h₂ hu hv)

/-- Adding a globally monotone operator to a globally strictly monotone operator preserves global
strict monotonicity. -/
theorem IsStrictlyMonotoneDual.add_isMonotoneDual {A₁ A₂ : E → StrongDual ℝ E}
    (h₁ : IsStrictlyMonotoneDual A₁) (h₂ : IsMonotoneDual A₂) :
    IsStrictlyMonotoneDual (A₁ + A₂) :=
  isStrictlyMonotoneDualOn_univ.mp
    ((h₁.isStrictlyMonotoneDualOn univ).add_isMonotoneDualOn (h₂.isMonotoneDualOn univ))

/-- Pointwise sums preserve subset strong monotonicity with summed moduli `m₁ + m₂`. -/
theorem IsStronglyMonotoneDualOn.add {A₁ A₂ : E → StrongDual ℝ E} {C : Set E} {m₁ m₂ : ℝ}
    (h₁ : IsStronglyMonotoneDualOn A₁ C m₁) (h₂ : IsStronglyMonotoneDualOn A₂ C m₂) :
    IsStronglyMonotoneDualOn (A₁ + A₂) C (m₁ + m₂) := fun u hu v hv ↦ by
  rw [add_sub_apply_sub, add_mul]; exact add_le_add (h₁ hu hv) (h₂ hu hv)

/-- Pointwise sums preserve global strong monotonicity with summed moduli `m₁ + m₂`. -/
theorem IsStronglyMonotoneDual.add {A₁ A₂ : E → StrongDual ℝ E} {m₁ m₂ : ℝ}
    (h₁ : IsStronglyMonotoneDual A₁ m₁) (h₂ : IsStronglyMonotoneDual A₂ m₂) :
    IsStronglyMonotoneDual (A₁ + A₂) (m₁ + m₂) :=
  isStronglyMonotoneDualOn_univ.mp
    ((h₁.isStronglyMonotoneDualOn univ).add (h₂.isStronglyMonotoneDualOn univ))

/-- Nonnegative scalar multiples preserve subset monotonicity. -/
theorem IsMonotoneDualOn.smul_of_nonneg {A : E → StrongDual ℝ E} {C : Set E} {r : ℝ}
    (hA : IsMonotoneDualOn A C) (hr : 0 ≤ r) : IsMonotoneDualOn (r • A) C := fun u hu v hv ↦ by
  rw [smul_sub_apply_sub]; exact mul_nonneg hr (hA hu hv)

/-- Nonnegative scalar multiples preserve global monotonicity. -/
theorem IsMonotoneDual.smul_of_nonneg {A : E → StrongDual ℝ E} {r : ℝ}
    (hA : IsMonotoneDual A) (hr : 0 ≤ r) : IsMonotoneDual (r • A) :=
  isMonotoneDualOn_univ.mp ((hA.isMonotoneDualOn univ).smul_of_nonneg hr)

/-- Positive scalar multiples preserve subset strict monotonicity. -/
theorem IsStrictlyMonotoneDualOn.smul_of_pos {A : E → StrongDual ℝ E} {C : Set E} {r : ℝ}
    (hA : IsStrictlyMonotoneDualOn A C) (hr : 0 < r) :
    IsStrictlyMonotoneDualOn (r • A) C := fun u hu v hv hne ↦ by
  rw [smul_sub_apply_sub]; exact mul_pos hr (hA hu hv hne)

/-- Positive scalar multiples preserve global strict monotonicity. -/
theorem IsStrictlyMonotoneDual.smul_of_pos {A : E → StrongDual ℝ E} {r : ℝ}
    (hA : IsStrictlyMonotoneDual A) (hr : 0 < r) : IsStrictlyMonotoneDual (r • A) :=
  isStrictlyMonotoneDualOn_univ.mp ((hA.isStrictlyMonotoneDualOn univ).smul_of_pos hr)

/-- Nonnegative scalar multiples `r • A` scale strong monotonicity moduli to `r * m`. -/
theorem IsStronglyMonotoneDualOn.smul_of_nonneg {A : E → StrongDual ℝ E} {C : Set E} {m r : ℝ}
    (hA : IsStronglyMonotoneDualOn A C m) (hr : 0 ≤ r) :
    IsStronglyMonotoneDualOn (r • A) C (r * m) := fun u hu v hv ↦ by
  rw [smul_sub_apply_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (hA hu hv) hr

/-- Nonnegative scalar multiples `r • A` scale global strong monotonicity moduli to `r * m`. -/
theorem IsStronglyMonotoneDual.smul_of_nonneg {A : E → StrongDual ℝ E} {m r : ℝ}
    (hA : IsStronglyMonotoneDual A m) (hr : 0 ≤ r) : IsStronglyMonotoneDual (r • A) (r * m) :=
  isStronglyMonotoneDualOn_univ.mp ((hA.isStronglyMonotoneDualOn univ).smul_of_nonneg hr)

/-- Shifting `A` by a constant functional `η : StrongDual ℝ E` leaves subset monotonicity
invariant. -/
theorem isMonotoneDualOn_sub_const_iff {A : E → StrongDual ℝ E} {C : Set E} (η : StrongDual ℝ E) :
    IsMonotoneDualOn (fun u ↦ A u - η) C ↔ IsMonotoneDualOn A C := by
  simp [sub_sub_sub_cancel_right]

/-- Shifting `A` by a constant functional `η : StrongDual ℝ E` leaves subset strict monotonicity
invariant. -/
theorem isStrictlyMonotoneDualOn_sub_const_iff {A : E → StrongDual ℝ E} {C : Set E}
    (η : StrongDual ℝ E) :
    IsStrictlyMonotoneDualOn (fun u ↦ A u - η) C ↔ IsStrictlyMonotoneDualOn A C := by
  simp [sub_sub_sub_cancel_right]

/-- Shifting `A` by a constant functional `η : StrongDual ℝ E` leaves subset strong monotonicity
invariant. -/
theorem isStronglyMonotoneDualOn_sub_const_iff {A : E → StrongDual ℝ E} {C : Set E} {m : ℝ}
    (η : StrongDual ℝ E) :
    IsStronglyMonotoneDualOn (fun u ↦ A u - η) C m ↔ IsStronglyMonotoneDualOn A C m := by
  simp [sub_sub_sub_cancel_right]

end MonotoneDual

section StronglyToStrictlyMonotone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space `E`, every `m`-strongly monotone operator on `C` with modulus `0 < m` is
strictly monotone on `C`. -/
theorem IsStronglyMonotoneDualOn.isStrictlyMonotoneDualOn {A : E → StrongDual ℝ E} {C : Set E}
    {m : ℝ} (hA : IsStronglyMonotoneDualOn A C m) (hm : 0 < m) : IsStrictlyMonotoneDualOn A C :=
  fun _ hu _ hv hne ↦
    (mul_pos hm (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))).trans_le (hA hu hv)

/-- On a normed space `E`, every globally `m`-strongly monotone operator with modulus `0 < m` is
globally strictly monotone. -/
theorem IsStronglyMonotoneDual.isStrictlyMonotoneDual {A : E → StrongDual ℝ E} {m : ℝ}
    (hA : IsStronglyMonotoneDual A m) (hm : 0 < m) : IsStrictlyMonotoneDual A :=
  isStrictlyMonotoneDualOn_univ.mp ((hA.isStronglyMonotoneDualOn univ).isStrictlyMonotoneDualOn hm)

end StronglyToStrictlyMonotone

section MonotonePullback

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma comp_sub_apply_sub (A : E → StrongDual ℝ E) (B : F →L[ℝ] E) (u v : F) :
    ((A (B u)).comp B - (A (B v)).comp B) (u - v) = (A (B u) - A (B v)) (B u - B v) := by
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` along `B : F →L[ℝ] E` preserves global
monotonicity. -/
theorem IsMonotoneDual.comp_continuousLinearMap {A : E → StrongDual ℝ E}
    (hA : IsMonotoneDual A) (B : F →L[ℝ] E) :
    IsMonotoneDual (fun u ↦ (A (B u)).comp B) := fun u v ↦ by
  rw [comp_sub_apply_sub]
  exact hA (B u) (B v)

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` along `B : F →L[ℝ] E` mapping `C ⊆ F` into
`D ⊆ E` preserves subset monotonicity. -/
theorem IsMonotoneDualOn.comp_continuousLinearMap {A : E → StrongDual ℝ E} {D : Set E} {C : Set F}
    (hA : IsMonotoneDualOn A D) (B : F →L[ℝ] E) (hBC : MapsTo B C D) :
    IsMonotoneDualOn (fun u ↦ (A (B u)).comp B) C := fun u hu v hv ↦ by
  rw [comp_sub_apply_sub]
  exact hA (hBC hu) (hBC hv)

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` preserves subset strict monotonicity whenever
`B` is injective on differences `u - v` for `u, v ∈ C` (as in Korn's inequality on affine
Dirichlet cosets). -/
theorem IsStrictlyMonotoneDualOn.comp_continuousLinearMap {A : E → StrongDual ℝ E} {D : Set E}
    {C : Set F} (hA : IsStrictlyMonotoneDualOn A D) (B : F →L[ℝ] E) (hBC : MapsTo B C D)
    (hinj : ∀ ⦃u : F⦄, u ∈ C → ∀ ⦃v : F⦄, v ∈ C → B (u - v) = 0 → u = v) :
    IsStrictlyMonotoneDualOn (fun u ↦ (A (B u)).comp B) C := fun u hu v hv hne ↦ by
  rw [comp_sub_apply_sub]
  refine hA (hBC hu) (hBC hv) fun hBu ↦ hne (hinj hu hv ?_)
  rw [map_sub, sub_eq_zero]
  exact hBu

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` preserves global strict monotonicity whenever
`B` is injective. -/
theorem IsStrictlyMonotoneDual.comp_continuousLinearMap {A : E → StrongDual ℝ E}
    (hA : IsStrictlyMonotoneDual A) {B : F →L[ℝ] E} (hinj : Injective B) :
    IsStrictlyMonotoneDual (fun u ↦ (A (B u)).comp B) :=
  isStrictlyMonotoneDualOn_univ.mp <|
    (hA.isStrictlyMonotoneDualOn univ).comp_continuousLinearMap B (mapsTo_univ B univ)
      fun u _ v _ hBuv ↦ hinj (sub_eq_zero.mp ((map_sub B u v).symm.trans hBuv))

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` preserves subset strong monotonicity with
modulus `m * c` whenever `0 ≤ m` and `c * ‖u - v‖ ^ 2 ≤ ‖B (u - v)‖ ^ 2` on `C` (e.g. Korn
coercivity of `B = sobolevSymmStrainL` on an affine Dirichlet coset). -/
theorem IsStronglyMonotoneDualOn.comp_continuousLinearMap {A : E → StrongDual ℝ E} {D : Set E}
    {C : Set F} {m c : ℝ} (hA : IsStronglyMonotoneDualOn A D m) (hm : 0 ≤ m) (B : F →L[ℝ] E)
    (hBC : MapsTo B C D)
    (hcoerc : ∀ ⦃u : F⦄, u ∈ C → ∀ ⦃v : F⦄, v ∈ C → c * ‖u - v‖ ^ 2 ≤ ‖B (u - v)‖ ^ 2) :
    IsStronglyMonotoneDualOn (fun u ↦ (A (B u)).comp B) C (m * c) := fun u hu v hv ↦ by
  rw [comp_sub_apply_sub]
  calc (m * c) * ‖u - v‖ ^ 2 = m * (c * ‖u - v‖ ^ 2) := mul_assoc m c _
    _ ≤ m * ‖B (u - v)‖ ^ 2 := mul_le_mul_of_nonneg_left (hcoerc hu hv) hm
    _ = m * ‖B u - B v‖ ^ 2 := by rw [map_sub]
    _ ≤ (A (B u) - A (B v)) (B u - B v) := hA (hBC hu) (hBC hv)

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` preserves global strong monotonicity with
modulus `m * c` whenever `0 ≤ m` and `c * ‖w‖ ^ 2 ≤ ‖B w‖ ^ 2` for all `w : F`. -/
theorem IsStronglyMonotoneDual.comp_continuousLinearMap {A : E → StrongDual ℝ E} {m c : ℝ}
    (hA : IsStronglyMonotoneDual A m) (hm : 0 ≤ m) {B : F →L[ℝ] E}
    (hcoerc : ∀ w : F, c * ‖w‖ ^ 2 ≤ ‖B w‖ ^ 2) :
    IsStronglyMonotoneDual (fun u ↦ (A (B u)).comp B) (m * c) :=
  isStronglyMonotoneDualOn_univ.mp <|
    (hA.isStronglyMonotoneDualOn univ).comp_continuousLinearMap hm B (mapsTo_univ B univ)
      fun u _ v _ ↦ hcoerc (u - v)

end MonotonePullback

/-! ### Anchor-relative dual coercivity and quadratic / power lower bounds -/

section DualCoercive

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dual-valued operator `A : E → StrongDual ℝ E` is dual-coercive on `C : Set E` relative to an
anchor `u₀ : E` if `A u (u - u₀) / ‖u - u₀‖ → +∞` along `Bornology.cobounded E ⊓ 𝓟 C`. -/
def IsDualCoerciveOn (A : E → StrongDual ℝ E) (C : Set E) (u₀ : E) : Prop :=
  Tendsto (fun u : E ↦ A u (u - u₀) / ‖u - u₀‖) (cobounded E ⊓ 𝓟 C) atTop

/-- Definitional characterization of `IsDualCoerciveOn A C u₀`. -/
theorem isDualCoerciveOn_def (A : E → StrongDual ℝ E) (C : Set E) (u₀ : E) :
    IsDualCoerciveOn A C u₀ ↔
      Tendsto (fun u : E ↦ A u (u - u₀) / ‖u - u₀‖) (cobounded E ⊓ 𝓟 C) atTop := Iff.rfl

/-- Simp characterization of `IsDualCoerciveOn A C u₀`. -/
@[simp, grind =]
theorem isDualCoerciveOn_iff {A : E → StrongDual ℝ E} {C : Set E} {u₀ : E} :
    IsDualCoerciveOn A C u₀ ↔
      Tendsto (fun u : E ↦ A u (u - u₀) / ‖u - u₀‖) (cobounded E ⊓ 𝓟 C) atTop := Iff.rfl

/-- Anchor-relative dual coercivity is anti-monotone in the subset `C`. -/
theorem IsDualCoerciveOn.mono_set {A : E → StrongDual ℝ E} {C D : Set E} {u₀ : E}
    (hA : IsDualCoerciveOn A D u₀) (hCD : C ⊆ D) : IsDualCoerciveOn A C u₀ :=
  hA.mono_left (inf_le_inf_left _ (principal_mono.mpr hCD))

/-- On any norm-bounded subset `C ⊆ E` (including when `Subsingleton E`), `IsDualCoerciveOn A C u₀`
holds vacuously since `cobounded E ⊓ 𝓟 C = ⊥`. -/
theorem isDualCoerciveOn_of_isBounded {A : E → StrongDual ℝ E} {C : Set E}
    (hC : IsBounded C) (u₀ : E) : IsDualCoerciveOn A C u₀ := by
  have hbot : cobounded E ⊓ 𝓟 C = ⊥ := by
    rw [← empty_mem_iff_bot, mem_inf_iff]
    exact ⟨Cᶜ, isBounded_def.mp hC, C, mem_principal_self C, (compl_inter_self C).symm⟩
  rw [IsDualCoerciveOn, hbot]
  exact tendsto_bot

/-- Superlinear power lower bound `c₀ * ‖u - u₀‖ ^ p - C₁ * ‖u - u₀‖ - C₂ ≤ A u (u - u₀)` (`p > 1`,
`c₀ > 0`) on `C` implies anchor-relative dual coercivity `IsDualCoerciveOn A C u₀`. -/
theorem isDualCoerciveOn_of_rpow_lower {A : E → StrongDual ℝ E} {C : Set E} {u₀ : E}
    {p c₀ C₁ C₂ : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀)
    (hlow : ∀ u ∈ C, c₀ * ‖u - u₀‖ ^ p - C₁ * ‖u - u₀‖ - C₂ ≤ A u (u - u₀)) :
    IsDualCoerciveOn A C u₀ := by
  rw [IsDualCoerciveOn, Filter.tendsto_atTop]
  intro M
  have hlim : Tendsto (fun r : ℝ ↦ c₀ * r ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop hc₀
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (M + C₁ + |C₂|))
  set R := max (‖u₀‖ + 1) (‖u₀‖ + max 1 R₁)
  refine mem_inf_principal.mpr (Filter.mem_of_superset
    (isBounded_def.mp (isBounded_closedBall (x := (0 : E)) (r := R))) fun u hu huC ↦ ?_)
  have hnorm_gt : R < ‖u‖ := by simpa [mem_closedBall_zero_iff] using hu
  have hdiff_ge_one : 1 ≤ ‖u - u₀‖ := by
    have htri := norm_le_insert' u u₀
    linarith [le_max_left (‖u₀‖ + 1) (‖u₀‖ + max 1 R₁)]
  have hdiff_pos : 0 < ‖u - u₀‖ := zero_lt_one.trans_le hdiff_ge_one
  have hdiff_ge_R₁ : R₁ ≤ ‖u - u₀‖ := by
    have htri := norm_le_insert' u u₀
    linarith [le_max_right (‖u₀‖ + 1) (‖u₀‖ + max 1 R₁), le_max_right 1 R₁]
  have hrpow : (M + C₁ + |C₂|) * ‖u - u₀‖ ≤ c₀ * ‖u - u₀‖ ^ p := by
    calc (M + C₁ + |C₂|) * ‖u - u₀‖
        ≤ (c₀ * ‖u - u₀‖ ^ (p - 1)) * ‖u - u₀‖ :=
          mul_le_mul_of_nonneg_right (hR₁ ‖u - u₀‖ hdiff_ge_R₁) hdiff_pos.le
      _ = c₀ * (‖u - u₀‖ ^ (p - 1) * ‖u - u₀‖ ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
      _ = c₀ * ‖u - u₀‖ ^ p := by rw [← Real.rpow_add hdiff_pos, sub_add_cancel]
  have hC₂ : -C₂ ≥ -(|C₂| * ‖u - u₀‖) := by
    have h1 : |C₂| ≤ |C₂| * ‖u - u₀‖ := le_mul_of_one_le_right (abs_nonneg C₂) hdiff_ge_one
    linarith [le_abs_self C₂]
  exact (le_div_iff₀ hdiff_pos).mpr (by linarith [hlow u huC])

/-- Quadratic lower bound `c₀ * ‖u - u₀‖ ^ 2 - C₁ * ‖u - u₀‖ - C₂ ≤ A u (u - u₀)` (`c₀ > 0`) on `C`
implies anchor-relative dual coercivity `IsDualCoerciveOn A C u₀`. -/
theorem isDualCoerciveOn_of_quadratic_lower {A : E → StrongDual ℝ E} {C : Set E} {u₀ : E}
    {c₀ C₁ C₂ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ u ∈ C, c₀ * ‖u - u₀‖ ^ 2 - C₁ * ‖u - u₀‖ - C₂ ≤ A u (u - u₀)) :
    IsDualCoerciveOn A C u₀ :=
  isDualCoerciveOn_of_rpow_lower one_lt_two hc₀ fun u hu ↦ by
    rw [Real.rpow_two]
    exact hlow u hu

/-- Every `m`-strongly monotone operator on `C` with `0 < m` is dual-coercive on `C` relative to
any anchor `u₀ ∈ C`. -/
theorem IsStronglyMonotoneDualOn.isDualCoerciveOn {A : E → StrongDual ℝ E} {C : Set E} {m : ℝ}
    (hA : IsStronglyMonotoneDualOn A C m) (hm : 0 < m) {u₀ : E} (hu₀ : u₀ ∈ C) :
    IsDualCoerciveOn A C u₀ := by
  refine isDualCoerciveOn_of_quadratic_lower (C₁ := ‖A u₀‖) (C₂ := 0) hm fun u hu ↦ ?_
  have hmono := hA hu hu₀
  have hbound : -‖A u₀‖ * ‖u - u₀‖ ≤ A u₀ (u - u₀) := by
    have habs : |A u₀ (u - u₀)| ≤ ‖A u₀‖ * ‖u - u₀‖ := by
      simpa only [Real.norm_eq_abs] using (A u₀).le_opNorm (u - u₀)
    linarith [neg_abs_le (A u₀ (u - u₀))]
  simp only [sub_apply] at hmono
  linarith

/-- Every globally `m`-strongly monotone operator with `0 < m` is dual-coercive on every subset `C`
relative to every anchor `u₀ : E`. -/
theorem IsStronglyMonotoneDual.isDualCoerciveOn {A : E → StrongDual ℝ E} {m : ℝ}
    (hA : IsStronglyMonotoneDual A m) (hm : 0 < m) (C : Set E) (u₀ : E) :
    IsDualCoerciveOn A C u₀ :=
  ((hA.isStronglyMonotoneDualOn univ).isDualCoerciveOn hm (mem_univ u₀)).mono_set (subset_univ C)

end DualCoercive

private lemma exists_norm_le_of_cobounded {α : Type*} [SeminormedAddCommGroup α] {s : Set α}
    (hs : s ∈ cobounded α) : ∃ M : ℝ, ∀ x : α, x ∉ s → ‖x‖ ≤ M := by
  have hbdd : IsBounded sᶜ := isBounded_def.mpr (by rwa [compl_compl])
  exact isBounded_iff_forall_norm_le.mp hbdd

section DualCoercivePullback

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear pullback `u ↦ (A (B u)).comp B` along `B : F →L[ℝ] E` mapping `C ⊆ F` into
`D ⊆ E` preserves anchor-relative dual coercivity whenever `c * ‖u - u₀‖ ^ 2 ≤ ‖B (u - u₀)‖ ^ 2`
(`0 < c`) on `C`. -/
theorem IsDualCoerciveOn.comp_continuousLinearMap {A : E → StrongDual ℝ E} {D : Set E} {C : Set F}
    {B : F →L[ℝ] E} {u₀ : F} {c : ℝ} (hA : IsDualCoerciveOn A D (B u₀)) (hBC : MapsTo B C D)
    (hc : 0 < c) (hcoerc : ∀ ⦃u : F⦄, u ∈ C → c * ‖u - u₀‖ ^ 2 ≤ ‖B (u - u₀)‖ ^ 2) :
    IsDualCoerciveOn (fun u ↦ (A (B u)).comp B) C u₀ := by
  rw [IsDualCoerciveOn, Filter.tendsto_atTop] at hA ⊢
  intro M
  set sc := Real.sqrt c
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  set M' := max 1 (M / sc)
  have hM'_pos : 0 < M' := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨R_E, hR_E⟩ := exists_norm_le_of_cobounded (mem_inf_principal.mp (hA M'))
  set R_F := ‖u₀‖ + (max 0 R_E + ‖B u₀‖ + 1) / sc
  refine mem_inf_principal.mpr (Filter.mem_of_superset
    (isBounded_def.mp (isBounded_closedBall (x := (0 : F)) (r := R_F))) fun u hu huC ↦ ?_)
  have hu_gt : R_F < ‖u‖ := by simpa [mem_closedBall_zero_iff] using hu
  have hdiff_gt : (max 0 R_E + ‖B u₀‖ + 1) / sc < ‖u - u₀‖ := by
    have htri := norm_le_insert' u u₀
    linarith
  have hdiff_pos : 0 < ‖u - u₀‖ :=
    (div_pos (by linarith [le_max_left 0 R_E, norm_nonneg (B u₀)]) hsc).trans hdiff_gt
  have hBdiff_ge : sc * ‖u - u₀‖ ≤ ‖B u - B u₀‖ := by
    have hsq : (sc * ‖u - u₀‖) ^ 2 ≤ ‖B u - B u₀‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, ← map_sub]
      exact hcoerc huC
    nlinarith [norm_nonneg (B u - B u₀)]
  have hBdiff_gt : max 0 R_E + ‖B u₀‖ + 1 < ‖B u - B u₀‖ :=
    ((div_lt_iff₀ hsc).mp hdiff_gt).trans_le (by simpa [mul_comm] using hBdiff_ge)
  have hBdiff_pos : 0 < ‖B u - B u₀‖ :=
    (by linarith [le_max_left 0 R_E, norm_nonneg (B u₀)] : 0 < max 0 R_E + ‖B u₀‖ + 1).trans
      hBdiff_gt
  have hBu_gt : R_E < ‖B u‖ := by
    have htri := norm_sub_le (B u) (B u₀)
    linarith [le_max_right 0 R_E]
  have hAE : M' ≤ A (B u) (B u - B u₀) / ‖B u - B u₀‖ := by
    by_contra! hlt
    exact not_le_of_gt hBu_gt (hR_E (B u) fun hgood ↦ not_le_of_gt hlt (hgood (hBC huC)))
  have hpair : M * ‖u - u₀‖ ≤ A (B u) (B (u - u₀)) := by
    have h1 : M' * ‖B u - B u₀‖ ≤ A (B u) (B u - B u₀) := (le_div_iff₀ hBdiff_pos).mp hAE
    have h2 : M ≤ M' * sc := (div_le_iff₀ hsc).mp (le_max_right 1 (M / sc))
    calc M * ‖u - u₀‖ ≤ (M' * sc) * ‖u - u₀‖ := mul_le_mul_of_nonneg_right h2 hdiff_pos.le
      _ = M' * (sc * ‖u - u₀‖) := mul_assoc _ _ _
      _ ≤ M' * ‖B u - B u₀‖ := mul_le_mul_of_nonneg_left hBdiff_ge hM'_pos.le
      _ ≤ A (B u) (B u - B u₀) := h1
      _ = A (B u) (B (u - u₀)) := by rw [← map_sub B u u₀]
  exact mem_ofPred_eq.mpr
    (by simpa only [ContinuousLinearMap.comp_apply] using (le_div_iff₀ hdiff_pos).mpr hpair)

end DualCoercivePullback

/-! ### Stampacchia and Minty variational inequalities on convex sets -/

section VariationalInequality

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `u : E` solves the Stampacchia dual variational inequality for `(A, ℓ)` on `C : Set E`
if `u ∈ C` and `0 ≤ (A u - ℓ) (v - u)` for every `v ∈ C`. -/
def IsDualVariationalInequalitySol (A : E → StrongDual ℝ E) (ℓ : StrongDual ℝ E) (C : Set E)
    (u : E) : Prop :=
  u ∈ C ∧ ∀ v ∈ C, 0 ≤ (A u - ℓ) (v - u)

/-- Definitional characterization of `IsDualVariationalInequalitySol A ℓ C u`. -/
theorem isDualVariationalInequalitySol_def (A : E → StrongDual ℝ E) (ℓ : StrongDual ℝ E)
    (C : Set E) (u : E) :
    IsDualVariationalInequalitySol A ℓ C u ↔ u ∈ C ∧ ∀ v ∈ C, 0 ≤ (A u - ℓ) (v - u) := Iff.rfl

/-- Simp characterization of `IsDualVariationalInequalitySol A ℓ C u`. -/
@[simp, grind =]
theorem isDualVariationalInequalitySol_iff {A : E → StrongDual ℝ E} {ℓ : StrongDual ℝ E}
    {C : Set E} {u : E} :
    IsDualVariationalInequalitySol A ℓ C u ↔ u ∈ C ∧ ∀ v ∈ C, 0 ≤ (A u - ℓ) (v - u) := Iff.rfl

/-- Every solution `u` of `IsDualVariationalInequalitySol A ℓ C u` belongs to `C`. -/
theorem IsDualVariationalInequalitySol.mem {A : E → StrongDual ℝ E} {ℓ : StrongDual ℝ E}
    {C : Set E} {u : E} (hu : IsDualVariationalInequalitySol A ℓ C u) : u ∈ C := hu.1

/-- Stampacchia pairing bound `0 ≤ (A u - ℓ) (v - u)` for `v ∈ C`. -/
theorem IsDualVariationalInequalitySol.sub_apply_sub_nonneg {A : E → StrongDual ℝ E}
    {ℓ : StrongDual ℝ E} {C : Set E} {u v : E}
    (hu : IsDualVariationalInequalitySol A ℓ C u) (hv : v ∈ C) : 0 ≤ (A u - ℓ) (v - u) :=
  hu.2 v hv

/-- Uniqueness of Stampacchia variational inequality solutions under strict monotonicity on `C`. -/
theorem eq_of_isDualVariationalInequalitySol_of_isStrictlyMonotoneDualOn
    {A : E → StrongDual ℝ E} {ℓ : StrongDual ℝ E} {C : Set E}
    (hstrict : IsStrictlyMonotoneDualOn A C) {u₁ u₂ : E}
    (hu₁ : IsDualVariationalInequalitySol A ℓ C u₁)
    (hu₂ : IsDualVariationalInequalitySol A ℓ C u₂) : u₁ = u₂ := by
  by_contra hne
  have hpos := hstrict hu₁.1 hu₂.1 hne
  have h₁ := hu₁.2 u₂ hu₂.1
  have h₂ := hu₂.2 u₁ hu₁.1
  have hneg : u₂ - u₁ = -(u₁ - u₂) := by abel
  rw [hneg, map_neg] at h₁
  simp only [sub_apply] at hpos h₁ h₂
  linarith

/-- **Minty's Equivalence Lemma.** On a convex subset `C ⊆ E`, if `A : E → StrongDual ℝ E` is
hemicontinuous and monotone on `C`, then `u` solves the Stampacchia variational inequality
`IsDualVariationalInequalitySol A ℓ C u` if and only if `u ∈ C` and `0 ≤ (A v - ℓ) (v - u)` for
every `v ∈ C`. -/
theorem isDualVariationalInequalitySol_iff_minty {A : E → StrongDual ℝ E} {ℓ : StrongDual ℝ E}
    {C : Set E} (hC : Convex ℝ C) (hhemi : IsHemicontinuousDualOn A C)
    (hmono : IsMonotoneDualOn A C) {u : E} :
    IsDualVariationalInequalitySol A ℓ C u ↔ u ∈ C ∧ ∀ v ∈ C, 0 ≤ (A v - ℓ) (v - u) := by
  refine ⟨fun ⟨hu, hvi⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩, fun ⟨hu, hminty⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  · have hm := hmono hv hu
    have hs := hvi v hv
    simp only [sub_apply] at hm hs ⊢
    linarith
  · let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht_pos : ∀ n, 0 < t n := fun _ ↦ Nat.one_div_pos_of_nat
    have ht_le : ∀ n, t n ≤ 1 := fun n ↦
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have ht_mem : ∀ n, t n ∈ Icc (0 : ℝ) 1 := fun n ↦ ⟨(ht_pos n).le, ht_le n⟩
    let φ : ℝ → ℝ := fun s ↦ A ((1 - s) • u + s • v) (v - u) - ℓ (v - u)
    have hφ_nonneg : ∀ n, 0 ≤ φ (t n) := fun n ↦ by
      let z := (1 - t n) • u + t n • v
      have hzC : z ∈ C :=
        hC hu hv (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
      have hsub : z - u = t n • (v - u) := by
        dsimp only [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hm := hminty z hzC
      rw [hsub, map_smul, smul_eq_mul] at hm
      simpa only [φ, z, sub_apply] using (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hm
    have hφ_cont : ContinuousOn φ (Icc 0 1) := (hhemi hu hv (v - u)).sub continuousOn_const
    have ht_within : Tendsto t atTop (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall ht_mem⟩
    have hlim : Tendsto (φ ∘ t) atTop (𝓝 (φ 0)) :=
      (hφ_cont.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht_within
    have h0 : 0 ≤ φ 0 := ge_of_tendsto' hlim hφ_nonneg
    simpa [φ] using h0

private lemma setOf_isDualVariationalInequalitySol_eq_minty {A : E → StrongDual ℝ E}
    {ℓ : StrongDual ℝ E} {C : Set E} (hC : Convex ℝ C) (hhemi : IsHemicontinuousDualOn A C)
    (hmono : IsMonotoneDualOn A C) :
    {u : E | IsDualVariationalInequalitySol A ℓ C u} =
      C ∩ ⋂ v ∈ C, {u : E | (A v - ℓ) u ≤ (A v - ℓ) v} := by
  ext u
  rw [mem_ofPred_eq, isDualVariationalInequalitySol_iff_minty hC hhemi hmono]
  simp [map_sub, sub_nonneg]

/-- Under Minty's hypotheses on a norm-closed convex subset `C ⊆ E`, the variational inequality
solution set `{u : E | IsDualVariationalInequalitySol A ℓ C u}` is norm-closed. -/
theorem isClosed_setOf_isDualVariationalInequalitySol {A : E → StrongDual ℝ E}
    {ℓ : StrongDual ℝ E} {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hhemi : IsHemicontinuousDualOn A C) (hmono : IsMonotoneDualOn A C) :
    IsClosed {u : E | IsDualVariationalInequalitySol A ℓ C u} := by
  rw [setOf_isDualVariationalInequalitySol_eq_minty hC_conv hhemi hmono]
  exact hC_closed.inter <| isClosed_biInter fun v _ ↦
    isClosed_le (A v - ℓ).continuous continuous_const

/-- Under Minty's hypotheses on a convex subset `C ⊆ E`, the variational inequality solution set
`{u : E | IsDualVariationalInequalitySol A ℓ C u}` is convex. -/
theorem convex_setOf_isDualVariationalInequalitySol {A : E → StrongDual ℝ E}
    {ℓ : StrongDual ℝ E} {C : Set E} (hC_conv : Convex ℝ C)
    (hhemi : IsHemicontinuousDualOn A C) (hmono : IsMonotoneDualOn A C) :
    Convex ℝ {u : E | IsDualVariationalInequalitySol A ℓ C u} := by
  rw [setOf_isDualVariationalInequalitySol_eq_minty hC_conv hhemi hmono]
  refine hC_conv.inter <| convex_iInter fun v ↦ convex_iInter fun _ ↦ ?_
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hu₁ hu₂ ⊢
  calc a * (A v - ℓ) u₁ + b * (A v - ℓ) u₂
      ≤ a * (A v - ℓ) v + b * (A v - ℓ) v :=
        add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
    _ = (A v - ℓ) v := by linear_combination (A v - ℓ) v * hab

end VariationalInequality

/-! ### Reflexive Hartman–Stampacchia and Browder–Minty theorems -/

section ReflexiveVariationalInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isClosed_weakSpace_le_strongDual (φ : StrongDual ℝ E) (c : ℝ) :
    IsClosed {w : WeakSpace ℝ E | φ ((toWeakSpace ℝ E).symm w) ≤ c} := by
  let S : Set E := {u : E | φ u ≤ c}
  have hS_closed : IsClosed S := isClosed_le φ.continuous continuous_const
  have hS_conv : Convex ℝ S := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    simp only [S, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hu₁ hu₂ ⊢
    calc a * φ u₁ + b * φ u₂ ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
      _ = c := by linear_combination c * hab
  have himg_closed : IsClosed (toWeakSpace ℝ E '' S) := by
    rw [← hS_closed.closure_eq, hS_conv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  rwa [(toWeakSpace ℝ E).image_eq_preimage_symm] at himg_closed

/-- **Reflexive Hartman–Stampacchia Theorem (bounded case).** Let `E` be a reflexive real normed
space (`Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`) and `C ⊆ E` a nonempty, norm-closed,
convex, bounded subset. For every operator `A : E → StrongDual ℝ E` that is hemicontinuous and
monotone on `C` and every `ℓ : StrongDual ℝ E`, there exists `u : E` solving
`IsDualVariationalInequalitySol A ℓ C u`. -/
theorem exists_isDualVariationalInequalitySol_of_isBounded
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_bdd : IsBounded C) {A : E → StrongDual ℝ E} (hhemi : IsHemicontinuousDualOn A C)
    (hmono : IsMonotoneDualOn A C) (ℓ : StrongDual ℝ E) :
    ∃ u : E, IsDualVariationalInequalitySol A ℓ C u := by
  let e : WeakSpace ℝ E ≃ₗ[ℝ] E := (toWeakSpace ℝ E).symm
  let Kw : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' C
  have hKw_ne : Kw.Nonempty := hC_ne.image _
  have hKw_comp : IsCompact Kw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hC_closed hC_conv hC_bdd
  have hKw_conv : Convex ℝ Kw := hC_conv.linear_image (toWeakSpace ℝ E).toLinearMap
  have he_mem : ∀ {w : WeakSpace ℝ E}, w ∈ Kw → e w ∈ C := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [e] using hx
  let Ψ : WeakSpace ℝ E → WeakSpace ℝ E → ℝ := fun v w ↦ (A (e w) - ℓ) (e w - e v)
  have hdiag : ∀ w ∈ Kw, Ψ w w ≤ 0 := fun w _ ↦ by simp [Ψ]
  have hconc : ∀ w ∈ Kw, ConcaveOn ℝ Kw (fun v ↦ Ψ v w) := fun w _ ↦
    ⟨hKw_conv, fun v₁ _ v₂ _ a b _ _ hab ↦ le_of_eq <| by
      simp only [Ψ, map_sub, map_add, map_smul, smul_eq_mul]
      linear_combination (A (e w) - ℓ) (e w) * hab⟩
  have hG_kkm : IsKKMMapOn Kw (kyFanLevelSet Kw Ψ) :=
    isKKMMapOn_kyFanLevelSet hKw_conv hdiag
      fun w hw ↦ convex_kyFanPosSet_of_concaveOn (hconc w hw)
  let F : WeakSpace ℝ E → Set (WeakSpace ℝ E) :=
    fun v ↦ {w ∈ Kw | 0 ≤ (A (e v) - ℓ) (e v - e w)}
  have hGF : ∀ v ∈ Kw, kyFanLevelSet Kw Ψ v ⊆ F v := fun v hv w hw ↦ by
    obtain ⟨hwKw, hΨ⟩ := mem_kyFanLevelSet_iff.mp hw
    refine ⟨hwKw, ?_⟩
    have hm := hmono (he_mem hv) (he_mem hwKw)
    simp only [Ψ, sub_apply, map_sub] at hΨ hm ⊢
    linarith
  have hF_kkm : IsKKMMapOn Kw F := hG_kkm.mono_correspondence hGF
  have hF_closed : ∀ v ∈ Kw, IsClosed (((↑) : Kw → WeakSpace ℝ E) ⁻¹' F v) := fun v _ ↦ by
    let φ : StrongDual ℝ E := A (e v) - ℓ
    have hpre : ((↑) : Kw → WeakSpace ℝ E) ⁻¹' F v =
        ((↑) : Kw → WeakSpace ℝ E) ⁻¹' {w : WeakSpace ℝ E | φ (e w) ≤ φ (e v)} := by
      ext ⟨w, hwKw⟩
      simp [F, φ, map_sub, sub_nonneg]
    rw [hpre]
    exact (isClosed_weakSpace_le_strongDual φ (φ (e v))).preimage continuous_subtypeVal
  obtain ⟨wStar, hwKw, hwAll⟩ :=
    hF_kkm.exists_mem_forall_mem_of_isCompact Subset.rfl hKw_ne hKw_comp hKw_conv hF_closed
  refine ⟨e wStar, (isDualVariationalInequalitySol_iff_minty hC_conv hhemi hmono).mpr
    ⟨he_mem hwKw, fun v hv ↦ ?_⟩⟩
  have hvKw : toWeakSpace ℝ E v ∈ Kw := ⟨v, hv, rfl⟩
  have hmem := (hwAll (toWeakSpace ℝ E v) hvKw).2
  simpa [e] using hmem

/-- **Reflexive Coercive Variational Inequality Theorem (unbounded case).** Let `E` be a reflexive
real normed space, `C ⊆ E` norm-closed and convex with anchor `u₀ ∈ C`, and `A : E → StrongDual ℝ E`
hemicontinuous and monotone on `C` and dual-coercive on `C` relative to `u₀`. Then for every
`ℓ : StrongDual ℝ E`, there exists `u : E` solving `IsDualVariationalInequalitySol A ℓ C u`. -/
theorem exists_isDualVariationalInequalitySol_of_isDualCoerciveOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u₀ : E} (hu₀ : u₀ ∈ C)
    {A : E → StrongDual ℝ E} (hhemi : IsHemicontinuousDualOn A C)
    (hmono : IsMonotoneDualOn A C) (hcoerc : IsDualCoerciveOn A C u₀) (ℓ : StrongDual ℝ E) :
    ∃ u : E, IsDualVariationalInequalitySol A ℓ C u := by
  obtain ⟨M, hM⟩ :=
    exists_norm_le_of_cobounded (mem_inf_principal.mp (hcoerc.eventually (Ioi_mem_atTop ‖ℓ‖)))
  set R : ℝ := max 1 (M + ‖u₀‖ + 1)
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let C_R : Set E := C ∩ closedBall u₀ R
  have hu₀_CR : u₀ ∈ C_R := ⟨hu₀, mem_closedBall_self hR_pos.le⟩
  obtain ⟨u, ⟨huC, huBall⟩, huVI⟩ := exists_isDualVariationalInequalitySol_of_isBounded hE
    ⟨u₀, hu₀_CR⟩ (hC_closed.inter isClosed_closedBall) (hC_conv.inter (convex_closedBall u₀ R))
    (isBounded_closedBall.subset inter_subset_right) (hhemi.mono inter_subset_left)
    (hmono.mono inter_subset_left) ℓ
  have hu_lt : ‖u - u₀‖ < R := by
    refine lt_of_le_of_ne (mem_closedBall_iff_norm.mp huBall) fun h_eq ↦ ?_
    have htest := huVI u₀ hu₀_CR
    have hneg : u₀ - u = -(u - u₀) := by abel
    rw [hneg, map_neg] at htest
    have hAu_le : A u (u - u₀) ≤ ‖ℓ‖ * ‖u - u₀‖ := by
      have h1 : A u (u - u₀) ≤ ℓ (u - u₀) := by
        simp only [sub_apply] at htest
        linarith
      exact h1.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm _))
    have hdiv_le : A u (u - u₀) / ‖u - u₀‖ ≤ ‖ℓ‖ :=
      (div_le_iff₀ (h_eq.symm ▸ hR_pos)).mpr hAu_le
    have hu_le_M : ‖u‖ ≤ M := hM u fun hgt ↦ not_lt_of_ge hdiv_le (hgt huC)
    have htri : ‖u - u₀‖ ≤ ‖u‖ + ‖u₀‖ := norm_sub_le u u₀
    linarith [le_max_right 1 (M + ‖u₀‖ + 1)]
  refine ⟨u, huC, fun v hv ↦ ?_⟩
  set δ : ℝ := R - ‖u - u₀‖
  have hδ_pos : 0 < δ := sub_pos.mpr hu_lt
  set t : ℝ := min 1 (δ / (‖v - u₀‖ + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  have ht_le : t ≤ 1 := min_le_left _ _
  let w : E := (1 - t) • u + t • v
  have hwC : w ∈ C := hC_conv huC hv (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hwBall : w ∈ closedBall u₀ R := by
    rw [mem_closedBall_iff_norm]
    have hdecomp : w - u₀ = (1 - t) • (u - u₀) + t • (v - u₀) := by
      calc (1 - t) • u + t • v - u₀ = (1 - t) • u + t • v - ((1 - t) + t) • u₀ := by
            rw [sub_add_cancel, one_smul]
        _ = (1 - t) • (u - u₀) + t • (v - u₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖w - u₀‖ ≤ (1 - t) * ‖u - u₀‖ + t * ‖v - u₀‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans
        (by rw [norm_smul_of_nonneg (sub_nonneg.mpr ht_le), norm_smul_of_nonneg ht_pos.le])
    have hmul : t * (‖v - u₀‖ + 1) ≤ δ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right 1 (δ / (‖v - u₀‖ + 1)))
    have hnonneg : 0 ≤ t * ‖u - u₀‖ := mul_nonneg ht_pos.le (norm_nonneg _)
    linarith
  have hw_sub : w - u = t • (v - u) := by
    dsimp only [w]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hstep := huVI w ⟨hwC, hwBall⟩
  rw [hw_sub, map_smul, smul_eq_mul] at hstep
  exact (mul_nonneg_iff_of_pos_left ht_pos).mp hstep

/-- Unique solvability of `IsDualVariationalInequalitySol A ℓ C u` on a norm-closed convex subset
`C` of a reflexive space `E` under hemicontinuity, strict monotonicity, and anchor coercivity. -/
theorem existsUnique_isDualVariationalInequalitySol_of_isDualCoerciveOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u₀ : E} (hu₀ : u₀ ∈ C)
    {A : E → StrongDual ℝ E} (hhemi : IsHemicontinuousDualOn A C)
    (hstrict : IsStrictlyMonotoneDualOn A C) (hcoerc : IsDualCoerciveOn A C u₀)
    (ℓ : StrongDual ℝ E) :
    ∃! u : E, IsDualVariationalInequalitySol A ℓ C u := by
  obtain ⟨u, hu⟩ := exists_isDualVariationalInequalitySol_of_isDualCoerciveOn hE hC_closed hC_conv
    hu₀ hhemi hstrict.isMonotoneDualOn hcoerc ℓ
  exact ⟨u, hu, fun y hy ↦ eq_of_isDualVariationalInequalitySol_of_isStrictlyMonotoneDualOn
    hstrict hy hu⟩

/-- **Affine-Subspace Variational Equation Theorem (reflexive Banach space).** Let `E` be a
reflexive real normed space, `V₀ : Submodule ℝ E` a norm-closed subspace, `u₀ : E`, and
`C := {u : E | u - u₀ ∈ V₀}`. If `A : E → StrongDual ℝ E` is hemicontinuous and monotone on `C`
and dual-coercive on `C` relative to `u₀`, then for every `ℓ : StrongDual ℝ V₀` there exists
`u : E` with `u - u₀ ∈ V₀` and `∀ w : V₀, A u (w : E) = ℓ w`. -/
theorem exists_affine_subspace_dual_eq
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {V₀ : Submodule ℝ E} (hV₀ : IsClosed (V₀ : Set E)) (u₀ : E)
    {A : E → StrongDual ℝ E}
    (hhemi : IsHemicontinuousDualOn A {u : E | u - u₀ ∈ V₀})
    (hmono : IsMonotoneDualOn A {u : E | u - u₀ ∈ V₀})
    (hcoerc : IsDualCoerciveOn A {u : E | u - u₀ ∈ V₀} u₀)
    (ℓ : StrongDual ℝ V₀) :
    ∃ u : E, u - u₀ ∈ V₀ ∧ ∀ w : V₀, A u (w : E) = ℓ w := by
  let C : Set E := {u : E | u - u₀ ∈ V₀}
  have hC_closed : IsClosed C := hV₀.preimage (continuous_id.sub continuous_const)
  have hC_conv : Convex ℝ C := fun u₁ hu₁ u₂ hu₂ a b _ _ hab ↦ by
    have hdecomp : a • u₁ + b • u₂ - u₀ = a • (u₁ - u₀) + b • (u₂ - u₀) := by
      calc a • u₁ + b • u₂ - u₀ = a • u₁ + b • u₂ - (a + b) • u₀ := by rw [hab, one_smul]
        _ = a • (u₁ - u₀) + b • (u₂ - u₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    simpa only [C, mem_ofPred_eq, hdecomp] using V₀.add_mem (V₀.smul_mem a hu₁) (V₀.smul_mem b hu₂)
  have hu₀C : u₀ ∈ C := by simp [C]
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq V₀ ℓ
  obtain ⟨u, huC, huVI⟩ := exists_isDualVariationalInequalitySol_of_isDualCoerciveOn hE hC_closed
    hC_conv hu₀C hhemi hmono hcoerc L
  refine ⟨u, huC, fun w ↦ ?_⟩
  have hpos_mem : u + (w : E) ∈ C := by
    simpa only [C, mem_ofPred_eq, add_sub_right_comm] using V₀.add_mem huC w.property
  have hneg_mem : u - (w : E) ∈ C := by
    have hrew : u - (w : E) - u₀ = (u - u₀) - (w : E) := by abel
    simpa only [C, mem_ofPred_eq, hrew] using V₀.sub_mem huC w.property
  have h₁ := huVI (u + (w : E)) hpos_mem
  have h₂ := huVI (u - (w : E)) hneg_mem
  rw [add_sub_cancel_left, sub_apply, hL w] at h₁
  rw [sub_sub_cancel_left, map_neg, sub_apply, hL w] at h₂
  linarith

/-- **Unique Affine-Subspace Variational Equation Theorem (reflexive Banach space).** Under
`IsStrictlyMonotoneDualOn A {u : E | u - u₀ ∈ V₀}`, the affine-subspace variational equation
`u - u₀ ∈ V₀ ∧ ∀ w : V₀, A u (w : E) = ℓ w` admits a unique solution. -/
theorem existsUnique_affine_subspace_dual_eq
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {V₀ : Submodule ℝ E} (hV₀ : IsClosed (V₀ : Set E)) (u₀ : E)
    {A : E → StrongDual ℝ E}
    (hhemi : IsHemicontinuousDualOn A {u : E | u - u₀ ∈ V₀})
    (hstrict : IsStrictlyMonotoneDualOn A {u : E | u - u₀ ∈ V₀})
    (hcoerc : IsDualCoerciveOn A {u : E | u - u₀ ∈ V₀} u₀)
    (ℓ : StrongDual ℝ V₀) :
    ∃! u : E, u - u₀ ∈ V₀ ∧ ∀ w : V₀, A u (w : E) = ℓ w := by
  obtain ⟨u, hu⟩ := exists_affine_subspace_dual_eq hE hV₀ u₀ hhemi hstrict.isMonotoneDualOn
    hcoerc ℓ
  refine ⟨u, hu, fun y hy ↦ ?_⟩
  by_contra hne
  let w : V₀ := ⟨y - u, by
    have hrew : y - u = (y - u₀) - (u - u₀) := by abel
    exact hrew ▸ V₀.sub_mem hy.1 hu.1⟩
  have hpos := hstrict hy.1 hu.1 hne
  have hzero : (A y - A u) (y - u) = 0 := by
    change A y (w : E) - A u (w : E) = 0
    rw [hy.2 w, hu.2 w, sub_self]
  linarith

/-- **Global Browder–Minty Surjectivity Theorem.** Every globally hemicontinuous, globally monotone
operator `A : E → StrongDual ℝ E` on a reflexive real normed space `E` satisfying
`IsDualCoerciveOn A Set.univ 0` is surjective. -/
theorem browder_minty_surjective
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {A : E → StrongDual ℝ E} (hhemi : IsHemicontinuousDual A)
    (hmono : IsMonotoneDual A) (hcoerc : IsDualCoerciveOn A univ 0) :
    Surjective A := fun ℓ ↦ by
  obtain ⟨u, -, heq⟩ := exists_affine_subspace_dual_eq hE (V₀ := ⊤) (by simp) 0
    (by simpa using hhemi.isHemicontinuousDualOn univ)
    (by simpa using hmono.isMonotoneDualOn univ)
    (by simpa using hcoerc) (ℓ.comp (⊤ : Submodule ℝ E).subtypeL)
  exact ⟨u, ContinuousLinearMap.ext fun w ↦ heq ⟨w, Submodule.mem_top⟩⟩

/-- **Global Browder–Minty Bijectivity Theorem.** Every globally hemicontinuous, globally strictly
monotone operator `A : E → StrongDual ℝ E` on a reflexive real normed space `E` satisfying
`IsDualCoerciveOn A Set.univ 0` is bijective. -/
theorem browder_minty_bijective
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {A : E → StrongDual ℝ E} (hhemi : IsHemicontinuousDual A)
    (hstrict : IsStrictlyMonotoneDual A) (hcoerc : IsDualCoerciveOn A univ 0) :
    Bijective A :=
  ⟨hstrict.injective, browder_minty_surjective hE hhemi hstrict.isMonotoneDual hcoerc⟩

end ReflexiveVariationalInequality

/-! ### Hilbert-space specializations and Riesz self-map Browder–Minty theorems -/

section HilbertBrowderMinty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert Affine-Subspace Variational Equation Theorem.** On any real Hilbert space `H`
(requiring no explicit reflexivity hypothesis), if `V₀ : Submodule ℝ H` is norm-closed, `u₀ : H`,
and `A : H → StrongDual ℝ H` is hemicontinuous, monotone, and dual-coercive relative to `u₀` on
`{u : H | u - u₀ ∈ V₀}`, then for every `ℓ : StrongDual ℝ V₀` there exists `u : H` with
`u - u₀ ∈ V₀` and `∀ w : V₀, A u (w : H) = ℓ w`. -/
theorem exists_hilbert_affine_subspace_variational_eq
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H)) (u₀ : H)
    {A : H → StrongDual ℝ H}
    (hhemi : IsHemicontinuousDualOn A {u : H | u - u₀ ∈ V₀})
    (hmono : IsMonotoneDualOn A {u : H | u - u₀ ∈ V₀})
    (hcoerc : IsDualCoerciveOn A {u : H | u - u₀ ∈ V₀} u₀)
    (ℓ : StrongDual ℝ V₀) :
    ∃ u : H, u - u₀ ∈ V₀ ∧ ∀ w : V₀, A u (w : H) = ℓ w :=
  exists_affine_subspace_dual_eq TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hV₀ u₀ hhemi hmono hcoerc ℓ

/-- **Unique Hilbert Affine-Subspace Variational Equation Theorem.** On any real Hilbert space `H`,
if `V₀ : Submodule ℝ H` is norm-closed and `A : H → StrongDual ℝ H` is hemicontinuous, strictly
monotone, and dual-coercive relative to `u₀` on `{u : H | u - u₀ ∈ V₀}`, then for every
`ℓ : StrongDual ℝ V₀` there exists a unique `u : H` with `u - u₀ ∈ V₀` and
`∀ w : V₀, A u (w : H) = ℓ w`. -/
theorem existsUnique_hilbert_affine_subspace_variational_eq
    {V₀ : Submodule ℝ H} (hV₀ : IsClosed (V₀ : Set H)) (u₀ : H)
    {A : H → StrongDual ℝ H}
    (hhemi : IsHemicontinuousDualOn A {u : H | u - u₀ ∈ V₀})
    (hstrict : IsStrictlyMonotoneDualOn A {u : H | u - u₀ ∈ V₀})
    (hcoerc : IsDualCoerciveOn A {u : H | u - u₀ ∈ V₀} u₀)
    (ℓ : StrongDual ℝ V₀) :
    ∃! u : H, u - u₀ ∈ V₀ ∧ ∀ w : V₀, A u (w : H) = ℓ w :=
  existsUnique_affine_subspace_dual_eq TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hV₀ u₀ hhemi hstrict hcoerc ℓ

/-- **Hilbert Self-Map Browder–Minty Surjectivity Theorem.** On a real Hilbert space `H`, every
operator `T : H → H` that is hemicontinuous along lines (`t ↦ ⟪T (u + t • v), w⟫_ℝ` continuous),
monotone (`0 ≤ ⟪T u - T v, u - v⟫_ℝ`), and coercive (`⟪T u, u⟫_ℝ / ‖u‖ → +∞` along `cobounded H`)
is surjective. -/
theorem browder_minty_hilbert_surjective {T : H → H}
    (hhemi : ∀ u v w : H, Continuous fun t : ℝ ↦ ⟪T (u + t • v), w⟫_ℝ)
    (hmono : ∀ u v : H, 0 ≤ ⟪T u - T v, u - v⟫_ℝ)
    (hcoerc : Tendsto (fun u : H ↦ ⟪T u, u⟫_ℝ / ‖u‖) (cobounded H) atTop) :
    Surjective T := fun y ↦ by
  let A : H → StrongDual ℝ H := fun u ↦ innerSL ℝ (T u)
  have hA_hemi : IsHemicontinuousDual A := hhemi
  have hA_mono : IsMonotoneDual A := fun u v ↦ by
    simpa only [A, sub_apply, innerSL_apply_apply, ← inner_sub_left] using hmono u v
  have hA_coerc : IsDualCoerciveOn A univ 0 := by
    simpa [IsDualCoerciveOn, A] using hcoerc
  obtain ⟨u, hu⟩ := browder_minty_surjective
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hA_hemi hA_mono hA_coerc (innerSL ℝ y)
  exact ⟨u, innerSL_inj.mp hu⟩

/-- **Hilbert Self-Map Browder–Minty Bijectivity Theorem.** On a real Hilbert space `H`, every
operator `T : H → H` that is hemicontinuous along lines, strictly monotone
(`u ≠ v → 0 < ⟪T u - T v, u - v⟫_ℝ`), and coercive (`⟪T u, u⟫_ℝ / ‖u‖ → +∞` along `cobounded H`)
is bijective. -/
theorem browder_minty_hilbert_bijective {T : H → H}
    (hhemi : ∀ u v w : H, Continuous fun t : ℝ ↦ ⟪T (u + t • v), w⟫_ℝ)
    (hstrict : ∀ ⦃u v : H⦄, u ≠ v → 0 < ⟪T u - T v, u - v⟫_ℝ)
    (hcoerc : Tendsto (fun u : H ↦ ⟪T u, u⟫_ℝ / ‖u‖) (cobounded H) atTop) :
    Bijective T := by
  have hinj : Injective T := fun u v huv ↦ by
    by_contra hne
    have hpos := hstrict hne
    simp [huv] at hpos
  refine ⟨hinj, browder_minty_hilbert_surjective hhemi (fun u v ↦ ?_) hcoerc⟩
  rcases eq_or_ne u v with rfl | hne
  · simp
  · exact (hstrict hne).le

end HilbertBrowderMinty

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Infinite-dimensional nonlinear bijection on `ℓ²(ℕ)`.** On the infinite-dimensional real
Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, the nonlinear cubic operator `u ↦ u + ‖u‖ ^ 2 • u` is
continuous, `1`-strongly monotone, coercive, and bijective by `browder_minty_hilbert_bijective`. -/
theorem bijective_lp_two_add_norm_sq_smul :
    Continuous (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u + ‖u‖ ^ 2 • u) ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℝ) 2,
        ‖u - v‖ ^ 2 ≤ ⟪(u + ‖u‖ ^ 2 • u) - (v + ‖v‖ ^ 2 • v), u - v⟫_ℝ) ∧
      Bijective (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u + ‖u‖ ^ 2 • u) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let T : H → H := fun u ↦ u + ‖u‖ ^ 2 • u
  have hcont : Continuous T :=
    continuous_id.add ((continuous_norm.pow 2).smul continuous_id)
  have hstrong : ∀ u v : H, ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ := fun u v ↦ by
    have hpol : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
      linarith [norm_sub_sq_real u v]
    have hcub : ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ =
        1 / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 + 1 / 2 * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp_rw [real_inner_comm u v]
      linear_combination -(1 / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) * hpol
    have hsplit : T u - T v = (u - v) + (‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v) := by
      dsimp only [T]
      abel
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq, hcub]
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖, sq_nonneg ‖u - v‖, sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]
  have hstrict : ∀ ⦃u v : H⦄, u ≠ v → 0 < ⟪T u - T v, u - v⟫_ℝ := fun u v hne ↦
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)).trans_le (hstrong u v)
  have hcoerc_dual : IsDualCoerciveOn (fun u : H ↦ innerSL ℝ (T u)) univ 0 :=
    isDualCoerciveOn_of_quadratic_lower (c₀ := 1) (C₁ := 0) (C₂ := 0) zero_lt_one fun u _ ↦ by
      simp only [T, sub_zero, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg (‖u‖ ^ 2)]
  have hcoerc : Tendsto (fun u : H ↦ ⟪T u, u⟫_ℝ / ‖u‖) (cobounded H) atTop := by
    simpa [IsDualCoerciveOn] using hcoerc_dual
  have hhemi : ∀ u v w : H, Continuous fun t : ℝ ↦ ⟪T (u + t • v), w⟫_ℝ := fun u v w ↦
    (hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  exact ⟨hcont, hstrong, browder_minty_hilbert_bijective hhemi hstrict hcoerc⟩

/-- **Sharpness of coercivity (`x ↦ x / (1 + |x|)` on `ℝ`).** The scalar map
`x ↦ x / (1 + |x|)` on `ℝ` is continuous and strictly monotone (so its induced dual operator is
hemicontinuous and strictly monotone), yet fails `IsDualCoerciveOn` on `Set.univ` and is not
surjective (`1` is outside its range). -/
theorem strictMono_and_not_surjective_div_one_add_abs :
    Continuous (fun x : ℝ ↦ x / (1 + |x|)) ∧
      StrictMono (fun x : ℝ ↦ x / (1 + |x|)) ∧
      IsStrictlyMonotoneDual
        (fun x : ℝ ↦ (x / (1 + |x|)) • ContinuousLinearMap.id ℝ ℝ) ∧
      ¬ IsDualCoerciveOn
        (fun x : ℝ ↦ (x / (1 + |x|)) • ContinuousLinearMap.id ℝ ℝ) univ 0 ∧
      ¬ Surjective (fun x : ℝ ↦ x / (1 + |x|)) := by
  let f : ℝ → ℝ := fun x ↦ x / (1 + |x|)
  let A : ℝ → StrongDual ℝ ℝ := fun x ↦ f x • ContinuousLinearMap.id ℝ ℝ
  have hden : ∀ x : ℝ, 0 < 1 + |x| := fun x ↦ by linarith [abs_nonneg x]
  have hcont : Continuous f :=
    continuous_id.div (continuous_const.add continuous_abs) fun x ↦ (hden x).ne'
  have hsm : StrictMono f := fun x y hxy ↦ by
    rcases le_or_gt 0 x with hx0 | hx_neg
    · have hy0 : 0 ≤ y := hx0.trans hxy.le
      rw [div_lt_div_iff₀ (hden x) (hden y), abs_of_nonneg hx0, abs_of_nonneg hy0]
      nlinarith
    · rcases le_or_gt y 0 with hy0 | hy_pos
      · rw [div_lt_div_iff₀ (hden x) (hden y), abs_of_neg hx_neg, abs_of_nonpos hy0]
        nlinarith
      · exact (div_neg_of_neg_of_pos hx_neg (hden x)).trans (div_pos hy_pos (hden y))
  have hstrict_dual : IsStrictlyMonotoneDual A := fun u v hne ↦ by
    simp only [A, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← sub_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hsm hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (hsm hgt)) (sub_pos.mpr hgt)
  have hlt_one : ∀ x : ℝ, f x < 1 := fun x ↦
    (div_lt_one (hden x)).mpr (by linarith [le_abs_self x])
  have hnot_surj : ¬ Surjective f := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj 1
    exact (hlt_one x).ne hx
  have hnot_coerc : ¬ IsDualCoerciveOn A univ 0 := fun hcoerc ↦ by
    obtain ⟨M, hM⟩ :=
      exists_norm_le_of_cobounded (mem_inf_principal.mp (hcoerc.eventually (Ioi_mem_atTop 1)))
    set x : ℝ := max 1 (M + 1)
    have hx_pos : 0 < x := zero_lt_one.trans_le (le_max_left _ _)
    have hx_le_M : ‖x‖ ≤ M := hM x fun hgt ↦ by
      have hval : A x (x - 0) / ‖x - 0‖ = f x := by
        simp only [A, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          Real.norm_of_nonneg hx_pos.le]
        exact mul_div_cancel_right₀ (f x) hx_pos.ne'
      have hgt1 : 1 < f x := hval ▸ hgt (mem_univ x)
      exact not_lt_of_ge hgt1.le (hlt_one x)
    rw [Real.norm_of_nonneg hx_pos.le] at hx_le_M
    linarith [le_max_right 1 (M + 1)]
  exact ⟨hcont, hsm, hstrict_dual, hnot_coerc, hnot_surj⟩

/-- **Sharpness of strict monotonicity for uniqueness (`0` on `[0, 1] ⊆ ℝ`).** On the nonempty
norm-closed bounded convex interval `Set.Icc (0 : ℝ) 1`, the zero operator is hemicontinuous,
monotone, and dual-coercive relative to `0`, yet fails strict monotonicity and admits the distinct
Stampacchia variational inequality solutions `0` and `1`. -/
theorem exists_ne_isDualVariationalInequalitySol_Icc_zero :
    IsHemicontinuousDualOn (0 : ℝ → StrongDual ℝ ℝ) (Icc 0 1) ∧
      IsMonotoneDualOn (0 : ℝ → StrongDual ℝ ℝ) (Icc 0 1) ∧
      IsDualCoerciveOn (0 : ℝ → StrongDual ℝ ℝ) (Icc 0 1) 0 ∧
      ¬ IsStrictlyMonotoneDualOn (0 : ℝ → StrongDual ℝ ℝ) (Icc 0 1) ∧
      IsDualVariationalInequalitySol (0 : ℝ → StrongDual ℝ ℝ) 0 (Icc 0 1) 0 ∧
      IsDualVariationalInequalitySol (0 : ℝ → StrongDual ℝ ℝ) 0 (Icc 0 1) 1 ∧
      (0 : ℝ) ≠ 1 := by
  have hnot_strict : ¬ IsStrictlyMonotoneDualOn (0 : ℝ → StrongDual ℝ ℝ) (Icc 0 1) := fun h ↦ by
    have hpos := h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    simp at hpos
  exact ⟨isHemicontinuousDualOn_zero (Icc 0 1), isMonotoneDualOn_zero (Icc 0 1),
    isDualCoerciveOn_of_isBounded (isBounded_Icc (0 : ℝ) 1) 0, hnot_strict,
    ⟨left_mem_Icc.mpr zero_le_one, fun _ _ ↦ by simp⟩,
    ⟨right_mem_Icc.mpr zero_le_one, fun _ _ ↦ by simp⟩, zero_ne_one⟩

end Witnesses

end NonlinearAnalysis
