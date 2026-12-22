module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Banach Adjoint Regularity and Lyusternik–Graves Metric Regularity

This module develops Banach-space adjoint regularity, weak-\* closedness under open-mapping
coercivity, and Lyusternik–Graves metric regularity and tangent selection for strictly
differentiable mappings:

1. **Banach adjoint operator and open-mapping coercivity**: `adjointCLM`, `weakAdjointCLM`,
   open-mapping dual coercivity (`exists_pos_mul_norm_le_norm_adjointCLM`), injectivity, exact
   kernel-annihilator range characterization (`mem_range_adjointCLM_iff_ker_le`), weak-\* and norm
   closedness of $A^*(Y^*)$, and weak-\* closedness of $C + A^*(Y^*)$ under kernel-direction
   coercivity (`isClosed_preimage_add_range_adjointCLM_of_coercive`).
2. **Strict differentiability and Lyusternik–Graves metric regularity**: `IsMetricallyRegularAt`,
   local open-mapping neighborhood surjection (`IsMetricallyRegularAt.image_mem_nhds`), the
   Lyusternik–Graves theorem (`isMetricallyRegularAt_of_hasStrictFDerivAt_surjective`), sequential
   tangent selection along level sets (`exists_tendsto_levelSet_of_hasStrictFDerivAt_surjective`),
   and uniform-in-basepoint tangent selection
   (`exists_levelSet_approx_add_smul_of_hasStrictFDerivAt_surjective`).
3. **Non-vacuity witnesses**: positive and negative `[Nontrivial]` witnesses for
   `IsMetricallyRegularAt` and `isClosed_range_weakAdjointCLM`, including a non-closed weak-\*
   adjoint range witness for a dense-range diagonal operator on `ℓ²(ℕ, ℝ)`.

## Main declarations

- `VariationalAnalysis.adjointCLM`, `VariationalAnalysis.weakAdjointCLM`,
  `VariationalAnalysis.exists_pos_mul_norm_le_norm_adjointCLM`,
  `VariationalAnalysis.injective_adjointCLM_of_surjective`,
  `VariationalAnalysis.mem_range_adjointCLM_iff_ker_le`,
  `VariationalAnalysis.isClosed_range_weakAdjointCLM`,
  `VariationalAnalysis.isClosed_preimage_toStrongDual_range_adjointCLM`,
  `VariationalAnalysis.isClosed_range_adjointCLM`,
  `VariationalAnalysis.isClosed_preimage_add_range_adjointCLM_of_coercive`.
- `VariationalAnalysis.IsMetricallyRegularAt`,
  `VariationalAnalysis.IsMetricallyRegularAt.image_mem_nhds`,
  `VariationalAnalysis.isMetricallyRegularAt_of_hasStrictFDerivAt_surjective`,
  `VariationalAnalysis.exists_tendsto_levelSet_of_hasStrictFDerivAt_surjective`,
  `VariationalAnalysis.exists_levelSet_approx_add_smul_of_hasStrictFDerivAt_surjective`.
- `VariationalAnalysis.exists_nontrivial_isMetricallyRegularAt`,
  `VariationalAnalysis.exists_nontrivial_not_isMetricallyRegularAt`,
  `VariationalAnalysis.exists_nontrivial_isClosed_range_weakAdjointCLM`,
  `VariationalAnalysis.exists_nontrivial_not_isClosed_range_weakAdjointCLM`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set
open scoped Topology Pointwise NNReal

namespace VariationalAnalysis

/-! ### Part 1: Banach Adjoint Operator and Open Mapping Coercivity -/

section AdjointDefs

variable {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The Banach adjoint operator `A* : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X` sending `y*` to
`y*.comp A`. -/
def adjointCLM (A : X →L[ℝ] Y) : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
  ContinuousLinearMap.precomp ℝ A

/-- Definitional unfolding of `VariationalAnalysis.adjointCLM`. -/
theorem adjointCLM_def (A : X →L[ℝ] Y) :
    adjointCLM A = ContinuousLinearMap.precomp ℝ A := rfl

/-- Applying `adjointCLM A` to `yStar : StrongDual ℝ Y` yields `yStar.comp A`. -/
@[simp, grind =]
theorem adjointCLM_apply (A : X →L[ℝ] Y) (yStar : StrongDual ℝ Y) :
    adjointCLM A yStar = yStar.comp A := rfl

/-- Pointwise evaluation of `adjointCLM A yStar` at `x : X` yields `yStar (A x)`. -/
@[simp, grind =]
theorem adjointCLM_apply_apply (A : X →L[ℝ] Y) (yStar : StrongDual ℝ Y) (x : X) :
    adjointCLM A yStar x = yStar (A x) := rfl

/-- The operator norm of `adjointCLM A` is bounded above by `‖A‖`. -/
theorem norm_adjointCLM_le (A : X →L[ℝ] Y) : ‖adjointCLM A‖ ≤ ‖A‖ :=
  A.norm_precomp_le

/-- Over `ℝ`, taking the Banach adjoint preserves the operator norm: `‖adjointCLM A‖ = ‖A‖`. -/
@[simp]
theorem norm_adjointCLM (A : X →L[ℝ] Y) : ‖adjointCLM A‖ = ‖A‖ :=
  A.norm_precomp

/-- The Banach adjoint of the identity operator is the identity on `StrongDual ℝ X`. -/
@[simp]
theorem adjointCLM_id :
    adjointCLM (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ (StrongDual ℝ X) := by
  ext yStar x; rfl

/-- Contravariant functoriality of `adjointCLM` under composition. -/
@[simp]
theorem adjointCLM_comp (B : Y →L[ℝ] Z) (A : X →L[ℝ] Y) :
    adjointCLM (B.comp A) = (adjointCLM A).comp (adjointCLM B) := by
  ext zStar x; rfl

/-- The Banach adjoint of the zero operator is zero. -/
@[simp]
theorem adjointCLM_zero :
    adjointCLM (0 : X →L[ℝ] Y) = 0 := by
  ext yStar x; simp

/-- Every element in `Set.range (adjointCLM A)` annihilates `LinearMap.ker A`. -/
theorem apply_eq_zero_of_mem_range_adjointCLM {A : X →L[ℝ] Y} {xStar : StrongDual ℝ X}
    (hxStar : xStar ∈ Set.range (adjointCLM A)) {v : X} (hv : A v = 0) :
    xStar v = 0 := by
  rcases hxStar with ⟨yStar, rfl⟩
  simp [hv]

/-- Injectivity of `adjointCLM A` whenever `A` has dense range. -/
theorem injective_adjointCLM_of_denseRange {A : X →L[ℝ] Y} (hdense : DenseRange A) :
    Injective (adjointCLM A) := fun y₁ y₂ h ↦
  DFunLike.coe_injective <|
    hdense.equalizer y₁.continuous y₂.continuous (funext fun x ↦ DFunLike.congr_fun h x)

/-- Injectivity of `adjointCLM A` whenever `A` is surjective (valid on arbitrary real seminormed
spaces without completeness). -/
theorem injective_adjointCLM_of_surjective {A : X →L[ℝ] Y} (hsurj : Surjective A) :
    Injective (adjointCLM A) :=
  injective_adjointCLM_of_denseRange hsurj.denseRange

/-- The weak-\*-to-weak-\* continuous Banach adjoint `A* : WeakDual ℝ Y →L[ℝ] WeakDual ℝ X` sending
`y*` to `StrongDual.toWeakDual ((WeakDual.toStrongDual y*).comp A)`. -/
def weakAdjointCLM (A : X →L[ℝ] Y) : WeakDual ℝ Y →L[ℝ] WeakDual ℝ X where
  toLinearMap :=
    StrongDual.toWeakDual.toLinearMap.comp
      ((adjointCLM A).toLinearMap.comp WeakDual.toStrongDual.toLinearMap)
  cont := WeakDual.continuous_of_continuous_eval fun x ↦
    WeakDual.continuous_eval continuous_id (A x)

/-- Definitional unfolding of `VariationalAnalysis.weakAdjointCLM`. -/
theorem weakAdjointCLM_def (A : X →L[ℝ] Y) :
    weakAdjointCLM A =
      { toLinearMap :=
          StrongDual.toWeakDual.toLinearMap.comp
            ((adjointCLM A).toLinearMap.comp WeakDual.toStrongDual.toLinearMap)
        cont := WeakDual.continuous_of_continuous_eval fun x ↦
          WeakDual.continuous_eval continuous_id (A x) } := rfl

/-- Pointwise evaluation of `weakAdjointCLM A yStar` at `x : X` yields `yStar (A x)`. -/
@[simp, grind =]
theorem weakAdjointCLM_apply (A : X →L[ℝ] Y) (yStar : WeakDual ℝ Y) (x : X) :
    weakAdjointCLM A yStar x = yStar (A x) := rfl

/-- Compatibility between `weakAdjointCLM`, `adjointCLM`, and `WeakDual.toStrongDual`. -/
@[simp, grind =]
theorem toStrongDual_weakAdjointCLM (A : X →L[ℝ] Y) (yStar : WeakDual ℝ Y) :
    WeakDual.toStrongDual (weakAdjointCLM A yStar) =
      adjointCLM A (WeakDual.toStrongDual yStar) := rfl

/-- Compatibility between `weakAdjointCLM`, `adjointCLM`, and `StrongDual.toWeakDual`. -/
@[simp, grind =]
theorem weakAdjointCLM_toWeakDual (A : X →L[ℝ] Y) (yStar : StrongDual ℝ Y) :
    weakAdjointCLM A (StrongDual.toWeakDual yStar) =
      StrongDual.toWeakDual (adjointCLM A yStar) := rfl

/-- The weak-\* Banach adjoint of the identity operator is the identity on `WeakDual ℝ X`. -/
@[simp]
theorem weakAdjointCLM_id :
    weakAdjointCLM (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ (WeakDual ℝ X) := by
  ext yStar
  exact DFunLike.ext _ _ fun _ ↦ rfl

/-- Contravariant functoriality of `weakAdjointCLM` under composition. -/
@[simp]
theorem weakAdjointCLM_comp (B : Y →L[ℝ] Z) (A : X →L[ℝ] Y) :
    weakAdjointCLM (B.comp A) = (weakAdjointCLM A).comp (weakAdjointCLM B) := by
  ext zStar
  exact DFunLike.ext _ _ fun _ ↦ rfl

/-- The weak-\* Banach adjoint of the zero operator is zero. -/
@[simp]
theorem weakAdjointCLM_zero :
    weakAdjointCLM (0 : X →L[ℝ] Y) = 0 := by
  ext yStar
  apply (WeakDual.toStrongDual_inj _ _).mp
  simp

/-- Injectivity of `weakAdjointCLM A` whenever `A` is surjective. -/
theorem injective_weakAdjointCLM_of_surjective {A : X →L[ℝ] Y} (hsurj : Surjective A) :
    Injective (weakAdjointCLM A) := fun y₁ y₂ h ↦ by
  apply (WeakDual.toStrongDual_inj y₁ y₂).mp
  apply injective_adjointCLM_of_surjective hsurj
  simpa using congrArg WeakDual.toStrongDual h

/-- The weak-\* range of `weakAdjointCLM A` equals the preimage under `WeakDual.toStrongDual` of
`Set.range (adjointCLM A)`. -/
theorem range_weakAdjointCLM_eq_preimage_toStrongDual (A : X →L[ℝ] Y) :
    Set.range (weakAdjointCLM A) =
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' Set.range (adjointCLM A) := by
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨WeakDual.toStrongDual ψ, rfl⟩
  · rintro ⟨yStar, hy⟩
    refine ⟨StrongDual.toWeakDual yStar, (WeakDual.toStrongDual_inj _ _).mp ?_⟩
    simpa using hy

end AdjointDefs

section BanachAdjointRegularity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Banach Open Mapping Adjoint Coercivity**: if `A : X →L[ℝ] Y` is a surjective continuous
linear operator between real Banach spaces, then `adjointCLM A` is bounded below in dual operator
norm: there exists `c > 0` such that `c * ‖y*‖ ≤ ‖adjointCLM A y*‖` for all `y* : StrongDual ℝ Y`.
Derived directly from `ContinuousLinearMap.exists_preimage_norm_le`. -/
theorem exists_pos_mul_norm_le_norm_adjointCLM {A : X →L[ℝ] Y} (hsurj : Surjective A) :
    ∃ c > 0, ∀ yStar : StrongDual ℝ Y, c * ‖yStar‖ ≤ ‖adjointCLM A yStar‖ := by
  obtain ⟨C, hC, hpre⟩ := A.exists_preimage_norm_le hsurj
  refine ⟨C⁻¹, inv_pos.mpr hC, fun yStar ↦ ?_⟩
  rw [inv_mul_le_iff₀ hC, mul_comm]
  refine yStar.opNorm_le_bound (by positivity) fun y ↦ ?_
  obtain ⟨x, rfl, hx⟩ := hpre y
  calc
    ‖yStar (A x)‖ = ‖adjointCLM A yStar x‖ := rfl
    _ ≤ ‖adjointCLM A yStar‖ * ‖x‖ := (adjointCLM A yStar).le_opNorm x
    _ ≤ ‖adjointCLM A yStar‖ * (C * ‖A x‖) := by gcongr
    _ = ‖adjointCLM A yStar‖ * C * ‖A x‖ := by ring

/-- **Kernel-annihilator characterization of `Set.range (adjointCLM A)`**: for a surjective
continuous linear operator `A : X →L[ℝ] Y` between real Banach spaces, a continuous linear
functional `x* : StrongDual ℝ X` belongs to `Set.range (adjointCLM A)` if and only if `x*` vanishes
on `LinearMap.ker A`. -/
theorem mem_range_adjointCLM_iff_ker_le {A : X →L[ℝ] Y} (hsurj : Surjective A)
    {xStar : StrongDual ℝ X} :
    xStar ∈ Set.range (adjointCLM A) ↔ ∀ v : X, A v = 0 → xStar v = 0 := by
  have hclosed : IsClosed (A.range : Set Y) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact isClosed_univ
  have hrange := A.range_precomp_eq_orthogonalBilin_ker hclosed
  change xStar ∈ ((ContinuousLinearMap.precomp ℝ A :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).range : Set (StrongDual ℝ X)) ↔ _
  rw [SetLike.mem_coe, hrange]
  simp only [Submodule.mem_orthogonalBilin, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    LinearMap.flip_apply, topDualPairing_apply]

/-- Kernel-annihilator characterization of `Set.range (weakAdjointCLM A)` for surjective
`A : X →L[ℝ] Y` between real Banach spaces. -/
theorem mem_range_weakAdjointCLM_iff_ker_le {A : X →L[ℝ] Y} (hsurj : Surjective A)
    {φ : WeakDual ℝ X} :
    φ ∈ Set.range (weakAdjointCLM A) ↔ ∀ v : X, A v = 0 → φ v = 0 := by
  rw [range_weakAdjointCLM_eq_preimage_toStrongDual, Set.mem_preimage,
    mem_range_adjointCLM_iff_ker_le hsurj]
  rfl

/-- **Weak-\* closedness of `Set.range (weakAdjointCLM A)`**: for a surjective continuous linear
operator `A : X →L[ℝ] Y` between real Banach spaces, `Set.range (weakAdjointCLM A)` is closed in
`WeakDual ℝ X` (as an intersection of weak-\* closed point-evaluation hyperplanes over `ker A`). -/
theorem isClosed_range_weakAdjointCLM {A : X →L[ℝ] Y} (hsurj : Surjective A) :
    IsClosed (Set.range (weakAdjointCLM A)) := by
  have hEq : Set.range (weakAdjointCLM A) =
      ⋂ (v : X) (_ : A v = 0), {φ : WeakDual ℝ X | φ v = 0} := by
    ext φ
    simp [mem_range_weakAdjointCLM_iff_ker_le hsurj]
  rw [hEq]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    isClosed_eq (WeakDual.continuous_eval continuous_id v) continuous_const

/-- Weak-\* closedness of `Set.range (adjointCLM A)` pulled back to `WeakDual ℝ X` via
`WeakDual.toStrongDual`, for surjective `A : X →L[ℝ] Y` between real Banach spaces. -/
theorem isClosed_preimage_toStrongDual_range_adjointCLM {A : X →L[ℝ] Y} (hsurj : Surjective A) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' Set.range (adjointCLM A)) := by
  rw [← range_weakAdjointCLM_eq_preimage_toStrongDual]
  exact isClosed_range_weakAdjointCLM hsurj

/-- **Norm closedness of `Set.range (adjointCLM A)`**: for a surjective continuous linear operator
`A : X →L[ℝ] Y` between real Banach spaces, `Set.range (adjointCLM A)` is norm-closed in
`StrongDual ℝ X`. -/
theorem isClosed_range_adjointCLM {A : X →L[ℝ] Y} (hsurj : Surjective A) :
    IsClosed (Set.range (adjointCLM A)) := by
  have hpre := isClosed_preimage_toStrongDual_range_adjointCLM hsurj
  simpa [Set.preimage_preimage] using hpre.preimage NormedSpace.Dual.toWeakDual_continuous

/-- **Weak-\* closedness of $C + A^*(Y^*)$ under kernel-direction coercivity**: let `X, Y` be real
Banach spaces, `A : X →L[ℝ] Y` be surjective, and `C : Set (StrongDual ℝ X)` be weak-\* closed. If
there exist `d : X` with `A d = 0` and `κ > 0` such that `κ * ‖ξ‖ ≤ -(ξ d)` for every `ξ ∈ C`, then
`C + Set.range (adjointCLM A)` is weak-\* closed in `StrongDual ℝ X`. -/
theorem isClosed_preimage_add_range_adjointCLM_of_coercive {A : X →L[ℝ] Y} (hsurj : Surjective A)
    {C : Set (StrongDual ℝ X)}
    (hC : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' C))
    {d : X} (hd : A d = 0) {κ : ℝ} (hκ : 0 < κ)
    (hcoerc : ∀ ξ ∈ C, κ * ‖ξ‖ ≤ -(ξ d)) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
      (C + Set.range (adjointCLM A))) := by
  let S : Set (WeakDual ℝ X) :=
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' (C + Set.range (adjointCLM A))
  change IsClosed S
  rw [← closure_subset_iff_isClosed]
  intro φ₀ hφ₀
  set M : ℝ := max (-(φ₀ d) + 1) 0
  set R : ℝ := M / κ
  let K : Set (WeakDual ℝ X) :=
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' C ∩
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R).of_isClosed_subset
      (hC.inter (WeakDual.isClosed_closedBall 0 R)) inter_subset_right
  have hsum_closed : IsClosed (K + Set.range (weakAdjointCLM A)) :=
    (isClosed_range_weakAdjointCLM hsurj).add_left_of_isCompact hK_compact
  let U : Set (WeakDual ℝ X) := {φ : WeakDual ℝ X | -(φ d) < M}
  have hU_open : IsOpen U :=
    isOpen_lt (WeakDual.continuous_eval continuous_id d).neg continuous_const
  have hφ₀U : φ₀ ∈ U := by
    change -(φ₀ d) < max (-(φ₀ d) + 1) 0
    exact (lt_add_one _).trans_le (le_max_left _ _)
  have hSU : S ∩ U ⊆ K + Set.range (weakAdjointCLM A) := by
    rintro φ ⟨hφS, hφU⟩
    rcases hφS with ⟨ξ, hξC, η, ⟨yStar, rfl⟩, hsum⟩
    have hφd : φ d = ξ d := by
      have h1 : WeakDual.toStrongDual φ d = (ξ + adjointCLM A yStar) d :=
        congrArg (fun f : StrongDual ℝ X ↦ f d) hsum.symm
      simpa [hd] using h1
    have hξ_norm : ‖ξ‖ ≤ R := by
      rw [le_div_iff₀ hκ, mul_comm]
      calc
        κ * ‖ξ‖ ≤ -(ξ d) := hcoerc ξ hξC
        _ = -(φ d) := by rw [hφd]
        _ ≤ M := le_of_lt hφU
    refine ⟨StrongDual.toWeakDual ξ, ⟨?_, ?_⟩, weakAdjointCLM A (StrongDual.toWeakDual yStar),
      ⟨StrongDual.toWeakDual yStar, rfl⟩, ?_⟩
    · simpa using hξC
    · simpa [Metric.mem_closedBall, dist_zero_right] using hξ_norm
    · apply (WeakDual.toStrongDual_inj _ _).mp
      simpa using hsum
  have hφ₀_mem : φ₀ ∈ K + Set.range (weakAdjointCLM A) := by
    have hcl : φ₀ ∈ closure (S ∩ U) := mem_closure_iff_nhds.mpr fun V hV ↦ by
      obtain ⟨ψ, hψVU, hψS⟩ :=
        mem_closure_iff_nhds.mp hφ₀ (V ∩ U) (inter_mem hV (hU_open.mem_nhds hφ₀U))
      exact ⟨ψ, hψVU.1, hψS, hψVU.2⟩
    exact (closure_minimal hSU hsum_closed) hcl
  rcases hφ₀_mem with ⟨ψ₁, ⟨hψ₁C, _⟩, ψ₂, ⟨yStar, rfl⟩, rfl⟩
  refine ⟨WeakDual.toStrongDual ψ₁, hψ₁C, adjointCLM A (WeakDual.toStrongDual yStar),
    ⟨WeakDual.toStrongDual yStar, rfl⟩, ?_⟩
  simp

end BanachAdjointRegularity

/-! ### Part 2: Strict Differentiability and Lyusternik–Graves Metric Regularity -/

section MetricRegularityDefs

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Pointwise metric regularity of a single-valued map `h : X → Y` around `xBar : X`: there exist
a linear-rate constant `κ > 0` and neighborhoods `U ∈ 𝓝 xBar`, `V ∈ 𝓝 (h xBar)` such that for every
`x ∈ U` and `y ∈ V`, there exists `z : X` solving `h z = y` with `‖z - x‖ ≤ κ * ‖y - h x‖`. -/
def IsMetricallyRegularAt (h : X → Y) (xBar : X) : Prop :=
  ∃ κ > 0, ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (h xBar),
    ∀ x ∈ U, ∀ y ∈ V, ∃ z : X, h z = y ∧ ‖z - x‖ ≤ κ * ‖y - h x‖

/-- Definitional unfolding of `VariationalAnalysis.IsMetricallyRegularAt`. -/
theorem isMetricallyRegularAt_def (h : X → Y) (xBar : X) :
    IsMetricallyRegularAt h xBar =
      (∃ κ > 0, ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (h xBar),
        ∀ x ∈ U, ∀ y ∈ V, ∃ z : X, h z = y ∧ ‖z - x‖ ≤ κ * ‖y - h x‖) := rfl

/-- Logical equivalence unfolding `VariationalAnalysis.IsMetricallyRegularAt`. -/
@[simp, grind =]
theorem isMetricallyRegularAt_iff {h : X → Y} {xBar : X} :
    IsMetricallyRegularAt h xBar ↔
      ∃ κ > 0, ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (h xBar),
        ∀ x ∈ U, ∀ y ∈ V, ∃ z : X, h z = y ∧ ‖z - x‖ ≤ κ * ‖y - h x‖ := Iff.rfl

/-- Ball-neighborhood characterization of `IsMetricallyRegularAt`. -/
theorem isMetricallyRegularAt_iff_ball {h : X → Y} {xBar : X} :
    IsMetricallyRegularAt h xBar ↔
      ∃ κ > 0, ∃ r₁ > 0, ∃ r₂ > 0,
        ∀ x ∈ Metric.ball xBar r₁, ∀ y ∈ Metric.ball (h xBar) r₂,
          ∃ z : X, h z = y ∧ ‖z - x‖ ≤ κ * ‖y - h x‖ := by
  rw [isMetricallyRegularAt_iff]
  constructor
  · rintro ⟨κ, hκ, U, hU, V, hV, H⟩
    obtain ⟨r₁, hr₁, hU'⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r₂, hr₂, hV'⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨κ, hκ, r₁, hr₁, r₂, hr₂, fun x hx y hy ↦ H x (hU' hx) y (hV' hy)⟩
  · rintro ⟨κ, hκ, r₁, hr₁, r₂, hr₂, H⟩
    exact ⟨κ, hκ, Metric.ball xBar r₁, Metric.ball_mem_nhds xBar hr₁,
      Metric.ball (h xBar) r₂, Metric.ball_mem_nhds (h xBar) hr₂, H⟩

/-- Metric regularity at `xBar` implies local openness at `xBar`: every neighborhood `W ∈ 𝓝 xBar`
maps to a neighborhood `h '' W ∈ 𝓝 (h xBar)` (without any continuity assumption on `h`). -/
theorem IsMetricallyRegularAt.image_mem_nhds {h : X → Y} {xBar : X}
    (hreg : IsMetricallyRegularAt h xBar) {W : Set X} (hW : W ∈ 𝓝 xBar) :
    h '' W ∈ 𝓝 (h xBar) := by
  obtain ⟨κ, hκ, r₁, hr₁, r₂, hr₂, H⟩ := isMetricallyRegularAt_iff_ball.mp hreg
  obtain ⟨rW, hrW, hWsub⟩ := Metric.mem_nhds_iff.mp hW
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds (h xBar) (lt_min hr₂ (div_pos hrW hκ))) fun y hy ↦ ?_
  have hy₂ : y ∈ Metric.ball (h xBar) r₂ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
  obtain ⟨z, rfl, hz⟩ := H xBar (Metric.mem_ball_self hr₁) y hy₂
  refine ⟨z, hWsub (Metric.mem_ball.mpr ?_), rfl⟩
  rw [dist_eq_norm]
  have hy_lt : ‖h z - h xBar‖ < rW / κ := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
  calc
    ‖z - xBar‖ ≤ κ * ‖h z - h xBar‖ := hz
    _ < κ * (rW / κ) := mul_lt_mul_of_pos_left hy_lt hκ
    _ = rW := mul_div_cancel₀ rW hκ.ne'

end MetricRegularityDefs

section LyusternikGraves

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Quantitative local right-inverse surjection helper for strictly differentiable maps with
surjective derivative: given `HasStrictFDerivAt h A xBar` and `Surjective A`, there exist `κ > 0`
and `δ > 0` such that for every `b ∈ Metric.ball xBar (δ / 2)` and `y : Y` with
`κ * ‖y - h b‖ < δ / 2`, there exists `z : X` solving `h z = y` with `‖z - b‖ ≤ κ * ‖y - h b‖`. -/
private theorem exists_lyusternik_graves_data {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hh : HasStrictFDerivAt h A xBar) (hsurj : Surjective A) :
    ∃ κ > 0, ∃ δ > 0,
      ∀ b ∈ Metric.ball xBar (δ / 2), ∀ y : Y, κ * ‖y - h b‖ < δ / 2 →
        ∃ z : X, h z = y ∧ ‖z - b‖ ≤ κ * ‖y - h b‖ := by
  have hrange : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let f'symm := A.nonlinearRightInverseOfSurjective hrange
  have hM_nn : 0 < f'symm.nnNorm := A.nonlinearRightInverseOfSurjective_nnNorm_pos hrange
  have hM : 0 < (f'symm.nnNorm : ℝ) := mod_cast hM_nn
  set κ : ℝ := 2 * (f'symm.nnNorm : ℝ) with hκ_def
  have hκ : 0 < κ := by positivity
  let c : ℝ≥0 := ⟨(2 * κ)⁻¹, by positivity⟩
  have hc : 0 < c := by change (0 : ℝ) < (2 * κ)⁻¹; positivity
  obtain ⟨s, hs_nhds, happr⟩ := hh.approximates_deriv_on_nhds (c := c) (Or.inr hc)
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have happr_ball : ApproximatesLinearOn h A (Metric.ball xBar δ) c := happr.mono_set hball_sub
  refine ⟨κ, hκ, δ, hδ, fun b hb y hy ↦ ?_⟩
  set ε : ℝ := κ * ‖y - h b‖ with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hcb_sub : Metric.closedBall b ε ⊆ Metric.ball xBar δ := fun w hw ↦ by
    rw [Metric.mem_ball] at hb ⊢
    calc
      dist w xBar ≤ dist w b + dist b xBar := dist_triangle w b xBar
      _ ≤ ε + dist b xBar := add_le_add_left (Metric.mem_closedBall.mp hw) _
      _ < δ / 2 + δ / 2 := add_lt_add hy hb
      _ = δ := add_halves δ
  have hsurj_cb :=
    happr_ball.surjOn_closedBall_of_nonlinearRightInverse f'symm hε0 hcb_sub
  have hrad : ((f'symm.nnNorm : ℝ)⁻¹ - (c : ℝ)) * ε = (3 / 2 : ℝ) * ‖y - h b‖ := by
    have hM_ne : (f'symm.nnNorm : ℝ) ≠ 0 := hM.ne'
    change ((f'symm.nnNorm : ℝ)⁻¹ - (2 * (2 * (f'symm.nnNorm : ℝ)))⁻¹) *
        (2 * (f'symm.nnNorm : ℝ) * ‖y - h b‖) = (3 / 2 : ℝ) * ‖y - h b‖
    field_simp
    ring
  have hy_mem : y ∈ Metric.closedBall (h b) (((f'symm.nnNorm : ℝ)⁻¹ - (c : ℝ)) * ε) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hrad]
    linarith [norm_nonneg (y - h b)]
  obtain ⟨z, hz_mem, hzy⟩ := hsurj_cb hy_mem
  exact ⟨z, hzy, by simpa [Metric.mem_closedBall, dist_eq_norm, hε_def] using hz_mem⟩

/-- **Lyusternik–Graves Theorem for Strictly Differentiable Maps**: if `X, Y` are real Banach
spaces, `h : X → Y` has strict Fréchet derivative `A : X →L[ℝ] Y` at `xBar`, and `A` is surjective,
then `h` is metrically regular around `xBar`. -/
theorem isMetricallyRegularAt_of_hasStrictFDerivAt_surjective
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hh : HasStrictFDerivAt h A xBar) (hsurj : Surjective A) :
    IsMetricallyRegularAt h xBar := by
  obtain ⟨κ, hκ, δ, hδ, H⟩ := exists_lyusternik_graves_data hh hsurj
  have hcont : ContinuousAt h xBar := hh.hasFDerivAt.continuousAt
  have hpre : h ⁻¹' Metric.ball (h xBar) (δ / (4 * κ)) ∈ 𝓝 xBar :=
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds (h xBar) (by positivity))
  refine ⟨κ, hκ, Metric.ball xBar (δ / 2) ∩ h ⁻¹' Metric.ball (h xBar) (δ / (4 * κ)),
    inter_mem (Metric.ball_mem_nhds xBar (half_pos hδ)) hpre,
    Metric.ball (h xBar) (δ / (4 * κ)),
    Metric.ball_mem_nhds (h xBar) (by positivity), fun x ⟨hx_ball, hx_im⟩ y hy ↦ ?_⟩
  apply H x hx_ball y
  have hyx : ‖y - h x‖ < δ / (2 * κ) := by
    rw [← dist_eq_norm]
    calc
      dist y (h x) ≤ dist y (h xBar) + dist (h x) (h xBar) := dist_triangle_right y (h x) (h xBar)
      _ < δ / (4 * κ) + δ / (4 * κ) := add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hx_im)
      _ = δ / (2 * κ) := by field_simp; ring
  calc
    κ * ‖y - h x‖ < κ * (δ / (2 * κ)) := mul_lt_mul_of_pos_left hyx hκ
    _ = δ / 2 := by field_simp

/-- **Uniform-in-basepoint tangent selection near `xBar`**: if `X, Y` are real Banach spaces,
`h : X → Y` has surjective strict Fréchet derivative `A : X →L[ℝ] Y` at `xBar`, and `ε > 0`, then
there exists `δ > 0` such that for all `x ∈ Metric.ball xBar δ` with `h x = h xBar`, all `v : X`
with `A v = 0`, and all `t ≥ 0` with `x + t • v ∈ Metric.ball xBar δ`, there exists `z : X` solving
`h z = h xBar` with `‖z - (x + t • v)‖ ≤ ε * t * ‖v‖`. -/
theorem exists_levelSet_approx_add_smul_of_hasStrictFDerivAt_surjective
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hh : HasStrictFDerivAt h A xBar) (hsurj : Surjective A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.ball xBar δ, h x = h xBar →
      ∀ v : X, A v = 0 → ∀ t : ℝ, 0 ≤ t → x + t • v ∈ Metric.ball xBar δ →
        ∃ z : X, h z = h xBar ∧ ‖z - (x + t • v)‖ ≤ ε * t * ‖v‖ := by
  obtain ⟨κ, hκ, δ₀, hδ₀, H⟩ := exists_lyusternik_graves_data hh hsurj
  set η : ℝ := min (ε / κ) (1 / (8 * κ))
  have hη : 0 < η := by positivity
  let c : ℝ≥0 := ⟨η, hη.le⟩
  have hc : 0 < c := hη
  obtain ⟨s, hs_nhds, happr⟩ := hh.approximates_deriv_on_nhds (c := c) (Or.inr hc)
  obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  set δ : ℝ := min (δ₀ / 2) δ₁
  have hδ : 0 < δ := lt_min (half_pos hδ₀) hδ₁
  refine ⟨δ, hδ, fun x hx hx_eq v hv t ht hxt ↦ ?_⟩
  have hx_s : x ∈ s :=
    hball_sub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _)))
  have hxt_s : x + t • v ∈ s :=
    hball_sub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hxt).trans_le (min_le_right _ _)))
  have hxt_δ₀ : x + t • v ∈ Metric.ball xBar (δ₀ / 2) :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hxt).trans_le (min_le_left _ _))
  have htv_norm : ‖t • v‖ < 2 * δ := by
    calc
      ‖t • v‖ = ‖(x + t • v - xBar) - (x - xBar)‖ := by congr 1; abel
      _ ≤ ‖x + t • v - xBar‖ + ‖x - xBar‖ := norm_sub_le _ _
      _ < δ + δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using
          add_lt_add (Metric.mem_ball.mp hxt) (Metric.mem_ball.mp hx)
      _ = 2 * δ := by ring
  have herr : ‖h xBar - h (x + t • v)‖ ≤ η * (t * ‖v‖) := by
    have h1 : ‖h (x + t • v) - h x - A (x + t • v - x)‖ ≤ η * ‖x + t • v - x‖ :=
      happr (x + t • v) hxt_s x hx_s
    have hdiff : h (x + t • v) - h x - A (x + t • v - x) = h (x + t • v) - h xBar := by
      rw [hx_eq, add_sub_cancel_left, map_smul, hv, smul_zero, sub_zero]
    have hnorm : ‖x + t • v - x‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
    rw [norm_sub_rev, ← hdiff, ← hnorm]
    exact h1
  have hsmall : κ * ‖h xBar - h (x + t • v)‖ < δ₀ / 2 := by
    have hη_le : η ≤ 1 / (8 * κ) := min_le_right _ _
    have hδ_le : δ ≤ δ₀ / 2 := min_le_left _ _
    calc
      κ * ‖h xBar - h (x + t • v)‖ ≤ κ * (η * (t * ‖v‖)) := by gcongr
      _ ≤ κ * ((1 / (8 * κ)) * (t * ‖v‖)) := by gcongr
      _ = (t * ‖v‖) / 8 := by field_simp
      _ = ‖t • v‖ / 8 := by rw [norm_smul, Real.norm_of_nonneg ht]
      _ < (2 * δ) / 8 := by linarith
      _ ≤ (2 * (δ₀ / 2)) / 8 := by linarith
      _ < δ₀ / 2 := by linarith
  obtain ⟨z, hz_eq, hz_bound⟩ := H (x + t • v) hxt_δ₀ (h xBar) hsmall
  refine ⟨z, hz_eq, ?_⟩
  have hκη : κ * η ≤ ε := by
    have hle : η ≤ ε / κ := min_le_left _ _
    calc
      κ * η ≤ κ * (ε / κ) := by gcongr
      _ = ε := mul_div_cancel₀ ε hκ.ne'
  calc
    ‖z - (x + t • v)‖ ≤ κ * ‖h xBar - h (x + t • v)‖ := hz_bound
    _ ≤ κ * (η * (t * ‖v‖)) := by gcongr
    _ = (κ * η) * t * ‖v‖ := by ring
    _ ≤ ε * t * ‖v‖ := by gcongr

/-- **Quantitative tangent selection along level set $h(x) = h(\bar{x})$**: if `X, Y` are real
Banach spaces, `h : X → Y` has surjective strict Fréchet derivative `A : X →L[ℝ] Y` at `xBar`,
`v : X` satisfies `A v = 0`, and `t : ℕ → ℝ` satisfies `0 < t n` and `t n → 0`, then there exists
`z : ℕ → X` such that eventually `h (z n) = h xBar` and `(t n)⁻¹ • (z n - xBar) → v`. -/
theorem exists_tendsto_levelSet_of_hasStrictFDerivAt_surjective
    {h : X → Y} {A : X →L[ℝ] Y} {xBar v : X}
    (hh : HasStrictFDerivAt h A xBar) (hsurj : Surjective A) (hv : A v = 0)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht_lim : Tendsto t atTop (𝓝 0)) :
    ∃ z : ℕ → X, (∀ᶠ n in atTop, h (z n) = h xBar) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (z n - xBar)) atTop (𝓝 v) := by
  classical
  have hstep : ∀ k : ℕ, ∃ δ > 0, ∀ s : ℝ, 0 ≤ s → xBar + s • v ∈ Metric.ball xBar δ →
      ∃ w : X, h w = h xBar ∧ ‖w - (xBar + s • v)‖ ≤ ((k : ℝ) + 1)⁻¹ * s * ‖v‖ := by
    intro k
    obtain ⟨δ, hδ, H⟩ :=
      exists_levelSet_approx_add_smul_of_hasStrictFDerivAt_surjective hh hsurj
        (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨δ, hδ, fun s hs hxs ↦ H xBar (Metric.mem_ball_self hδ) rfl v hv s hs hxs⟩
  choose δ hδ H using hstep
  have hline_lim : Tendsto (fun n ↦ xBar + t n • v) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht_lim.smul_const v)
  have hev : ∀ k : ℕ, ∀ᶠ n in atTop, xBar + t n • v ∈ Metric.ball xBar (δ k) := fun k ↦
    hline_lim.eventually (Metric.ball_mem_nhds xBar (hδ k))
  let P (n k : ℕ) : Prop :=
    ∃ w : X, h w = h xBar ∧ ‖w - (xBar + t n • v)‖ ≤ ((k : ℝ) + 1)⁻¹ * t n * ‖v‖
  have hP0 : ∀ᶠ n in atTop, P n 0 :=
    (hev 0).mono fun n hn ↦ H 0 (t n) (ht_pos n).le hn
  let z : ℕ → X := fun n ↦
    if h0 : P n 0 then
      let kMax := sSup {k : ℕ | k ≤ n ∧ P n k}
      have hkMax : P n kMax := by
        have hne : ({k : ℕ | k ≤ n ∧ P n k}).Nonempty := ⟨0, Nat.zero_le n, h0⟩
        have hbdd : BddAbove {k : ℕ | k ≤ n ∧ P n k} := ⟨n, fun _ hk ↦ hk.1⟩
        exact (Nat.sSup_mem hne hbdd).2
      Classical.choose hkMax
    else xBar
  have hz_spec : ∀ {n k : ℕ}, k ≤ n → P n k →
      h (z n) = h xBar ∧ ‖z n - (xBar + t n • v)‖ ≤ ((k : ℝ) + 1)⁻¹ * t n * ‖v‖ := by
    intro n k hkn hPnk
    have htn0 : 0 ≤ t n := (ht_pos n).le
    have h0 : P n 0 := by
      rcases hPnk with ⟨w, hw1, hw2⟩
      refine ⟨w, hw1, hw2.trans ?_⟩
      have hk_inv : ((k : ℝ) + 1)⁻¹ ≤ ((0 : ℕ) + 1 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.zero_le k) 1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_inv htn0) (norm_nonneg v)
    let S : Set ℕ := {m : ℕ | m ≤ n ∧ P n m}
    have hne : S.Nonempty := ⟨0, Nat.zero_le n, h0⟩
    have hbdd : BddAbove S := ⟨n, fun _ hm ↦ hm.1⟩
    have hk_le : k ≤ sSup S := le_csSup hbdd ⟨hkn, hPnk⟩
    have hzn_eq : z n = Classical.choose (Nat.sSup_mem hne hbdd).2 :=
      dite_eq_left_of_eq_true (eq_true h0)
    have hspec := Classical.choose_spec (Nat.sSup_mem hne hbdd).2
    rw [hzn_eq]
    refine ⟨hspec.1, hspec.2.trans ?_⟩
    have hsSup_inv : (((sSup S : ℕ) : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsSup_inv htn0) (norm_nonneg v)
  refine ⟨z, hP0.mono fun n hn ↦ (hz_spec (Nat.zero_le n) hn).1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (‖v‖ / ε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev K)
  refine ⟨max N₀ K, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := (le_max_right N₀ K).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ K).trans hn
  have hPnK : P n K := H K (t n) (ht_pos n).le (hN₀ n hnN₀)
  have hbound := (hz_spec hnK hPnK).2
  have htn_ne : t n ≠ 0 := (ht_pos n).ne'
  have htn_inv_nonneg : 0 ≤ (t n)⁻¹ := inv_nonneg.mpr (ht_pos n).le
  have hdiff : (t n)⁻¹ • (z n - xBar) - v = (t n)⁻¹ • (z n - (xBar + t n • v)) := by
    calc
      (t n)⁻¹ • (z n - xBar) - v
        = (t n)⁻¹ • (z n - xBar) - (t n)⁻¹ • (t n • v) := by rw [inv_smul_smul₀ htn_ne]
      _ = (t n)⁻¹ • ((z n - xBar) - t n • v) := (smul_sub _ _ _).symm
      _ = (t n)⁻¹ • (z n - (xBar + t n • v)) := by rw [sub_add_eq_sub_sub]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg htn_inv_nonneg]
  calc
    (t n)⁻¹ * ‖z n - (xBar + t n • v)‖
      ≤ (t n)⁻¹ * (((K : ℝ) + 1)⁻¹ * t n * ‖v‖) :=
        mul_le_mul_of_nonneg_left hbound htn_inv_nonneg
    _ = ((K : ℝ) + 1)⁻¹ * ‖v‖ := by field_simp
    _ < ε := by
      rw [inv_mul_lt_iff₀ (by positivity)]
      have hK' : ‖v‖ < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      linarith

end LyusternikGraves

/-! ### Part 3: Non-Vacuity Witnesses -/

section Witnesses

/-- Every surjective continuous linear map between real Banach spaces is metrically regular at
every point. -/
theorem isMetricallyRegularAt_of_surjective_continuousLinearMap
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (hsurj : Surjective A) (xBar : X) :
    IsMetricallyRegularAt A xBar :=
  isMetricallyRegularAt_of_hasStrictFDerivAt_surjective (A.hasStrictFDerivAt) hsurj

/-- A constant map into a `[Nontrivial]` seminormed space is never metrically regular at any point,
because its image of `Set.univ` is a singleton and cannot be a neighborhood in a nontrivial normed
space. -/
theorem not_isMetricallyRegularAt_const {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] (xBar : X) (y₀ : Y) :
    ¬ IsMetricallyRegularAt (fun _ : X ↦ y₀) xBar := by
  intro hreg
  have him : (fun _ : X ↦ y₀) '' (Set.univ : Set X) ∈ 𝓝 y₀ :=
    hreg.image_mem_nhds Filter.univ_mem
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp him
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y₁ : Y := y₀ + (r / (2 * ‖v‖)) • v
  have hy₁_ball : y₁ ∈ Metric.ball y₀ r := by
    have hscal_pos : 0 < r / (2 * ‖v‖) := div_pos hr (by positivity)
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [y₁, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hscal_pos.le]
    calc
      r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  obtain ⟨_, -, hy₁_eq⟩ := hsub hy₁_ball
  have hzero : (r / (2 * ‖v‖)) • v = 0 := by
    have := sub_eq_zero.mpr hy₁_eq.symm
    simpa [y₁] using this
  rcases smul_eq_zero.mp hzero with hscal | rfl
  · exact (div_pos hr (by positivity)).ne' hscal
  · exact hv rfl

/-- On `ℝ`, `x ↦ x ^ 2` is not metrically regular at `0` (degenerate derivative `0`, nonnegative
range). -/
theorem not_isMetricallyRegularAt_sq_zero :
    ¬ IsMetricallyRegularAt (fun x : ℝ ↦ x ^ 2) 0 := by
  intro hreg
  have him := hreg.image_mem_nhds (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 0)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp him
  have hneg : -(r / 2) ∈ Metric.ball ((0 : ℝ) ^ 2) r := by
    rw [Metric.mem_ball, Real.dist_eq, sq, mul_zero, sub_zero, abs_neg,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨z, -, hz⟩ := hsub hneg
  nlinarith [sq_nonneg z]

/-- **Positive `[Nontrivial]` witness for `IsMetricallyRegularAt`**: on any nontrivial real Banach
space `X` (e.g., `ℝ` or `EuclideanSpace ℝ (Fin 2)`), there exists a nonconstant map `h : X → X`
and basepoint `xBar : X` at which `h` is metrically regular (namely `ContinuousLinearMap.id ℝ X`
at `0`). -/
theorem exists_nontrivial_isMetricallyRegularAt (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (h : X → X) (xBar : X), (∃ x, h x ≠ h xBar) ∧ IsMetricallyRegularAt h xBar := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨ContinuousLinearMap.id ℝ X, 0, ⟨x, hx⟩,
    isMetricallyRegularAt_of_surjective_continuousLinearMap
      (ContinuousLinearMap.id ℝ X) surjective_id 0⟩

/-- **Negative `[Nontrivial]` witness for `IsMetricallyRegularAt`**: on any nontrivial real normed
space `X`, there exists a map `h : X → X` and basepoint `xBar : X` at which `h` fails metric
regularity (namely the constant zero map at `0`). -/
theorem exists_nontrivial_not_isMetricallyRegularAt (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ (h : X → X) (xBar : X), ¬ IsMetricallyRegularAt h xBar :=
  ⟨fun _ ↦ 0, 0, not_isMetricallyRegularAt_const 0 0⟩

/-- **Positive `[Nontrivial]` witness for `isClosed_range_weakAdjointCLM`**: on any nontrivial real
Banach space `X`, there exists a nonzero operator `A : X →L[ℝ] X` whose weak-\* adjoint range
`Set.range (weakAdjointCLM A)` is closed in `WeakDual ℝ X`. -/
theorem exists_nontrivial_isClosed_range_weakAdjointCLM (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ A : X →L[ℝ] X, A ≠ 0 ∧ IsClosed (Set.range (weakAdjointCLM A)) := by
  refine ⟨ContinuousLinearMap.id ℝ X, fun h0 ↦ ?_, isClosed_range_weakAdjointCLM surjective_id⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact hv (by simpa using DFunLike.congr_fun h0 v)

/-- Bounded antitone geometric weight sequence `n ↦ 2⁻ⁿ` in `ℓ^∞(ℕ, ℝ)`. -/
private def geomWeightSeq : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  lp.ofAntitone ℝ (c := fun n : ℕ ↦ ⟨((2 : ℝ)⁻¹) ^ n, by positivity⟩)
    (fun m n hmn ↦ by
      change ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ m
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hmn)

private theorem geomWeightSeq_apply (n : ℕ) :
    geomWeightSeq n = ((2 : ℝ)⁻¹) ^ n :=
  lp.ofAntitone_apply ℝ _ n

/-- Diagonal multiplier `T(x)_n = 2⁻ⁿ x_n` on `ℓ²(ℕ, ℝ)`, whose range is dense yet not closed. -/
private def geomDiagonalL2 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) geomWeightSeq

private theorem not_isClosed_range_geomDiagonalL2 :
    ¬ IsClosed ((geomDiagonalL2.range : Set (lp (fun _ : ℕ ↦ ℝ) 2))) := by
  have hdense : Dense (geomDiagonalL2.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine (TauCeti.dense_finiteSupportL2 ℝ).mono ?_
    intro x hx
    have hfin : (Function.support fun n ↦ x n).Finite :=
      (TauCeti.mem_finiteSupportL2_iff ℝ x).mp hx
    let s : Finset ℕ := hfin.toFinset
    have hx_sum : x = ∑ i ∈ s, lp.single 2 i (x i) := by
      ext n
      rw [FunLike.coe_sum, Finset.sum_apply]
      simp only [lp.single_apply]
      rw [Finset.sum_pi_single]
      by_cases hn : n ∈ s
      · simp [hn]
      · have hxn : x n = 0 := by
          by_contra hne
          exact hn (hfin.mem_toFinset.mpr hne)
        simp [hn, hxn]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine ⟨lp.single 2 i ((2 : ℝ) ^ i * x i), ?_⟩
    change geomDiagonalL2 (lp.single 2 i ((2 : ℝ) ^ i * x i)) = lp.single 2 i (x i)
    simp only [geomDiagonalL2, lp.diagonalCLM_single, geomWeightSeq_apply]
    congr 1
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n, by
    apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
    apply memℓp_gen
    simpa [norm_pow, norm_inv] using summable_geometric_two⟩
  have hy_not_mem : y ∉ geomDiagonalL2.range := by
    rintro ⟨x, hx⟩
    have hcoord : ∀ n : ℕ, x n = 1 := fun n ↦ by
      have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hx
      simp only [ContinuousLinearMap.coe_coe, geomDiagonalL2, lp.diagonalCLM_apply,
        geomWeightSeq_apply, y] at hn
      have hpos : ((2 : ℝ)⁻¹) ^ n ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by simpa using hn)
    have hmem : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal :=
      (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x)
    have hlim : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal) atTop (𝓝 0) :=
      hmem.tendsto_atTop_zero
    have hconst : (fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext n; simp [hcoord n]
    rw [hconst] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  intro hclosed
  apply hy_not_mem
  have hy_cl : y ∈ closure (geomDiagonalL2.range : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := hdense y
  rwa [hclosed.closure_eq] at hy_cl

/-- **Negative `[Nontrivial]` witness for `isClosed_range_weakAdjointCLM`**: on the nontrivial real
Hilbert space `ℓ²(ℕ, ℝ)`, there exists a continuous linear operator `T` whose weak-\* adjoint range
`Set.range (weakAdjointCLM T)` is **not** closed in `WeakDual ℝ ℓ²(ℕ, ℝ)` (nor is
`Set.range (adjointCLM T)` norm-closed), demonstrating that surjectivity / closed range of `A` is
essential in `isClosed_range_weakAdjointCLM` and `isClosed_range_adjointCLM`. -/
theorem exists_nontrivial_not_isClosed_range_weakAdjointCLM :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
        ¬ IsClosed (Set.range (weakAdjointCLM T)) ∧
        ¬ IsClosed (Set.range (adjointCLM T)) := by
  refine ⟨⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by
    have := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h
    simp at this⟩, geomDiagonalL2, ?_, ?_⟩
  · intro hweak
    apply not_isClosed_range_geomDiagonalL2
    rw [← geomDiagonalL2.isClosed_range_precomp_iff]
    rw [range_weakAdjointCLM_eq_preimage_toStrongDual] at hweak
    have hstrong : IsClosed (Set.range (adjointCLM geomDiagonalL2)) := by
      simpa [Set.preimage_preimage] using hweak.preimage NormedSpace.Dual.toWeakDual_continuous
    exact hstrong
  · intro hstrong
    apply not_isClosed_range_geomDiagonalL2
    rw [← geomDiagonalL2.isClosed_range_precomp_iff]
    exact hstrong

end Witnesses

end VariationalAnalysis
