module

public import PaperLib.Analysis.Normed.ProjectionRigidity.FiniteMeanErgodic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Operator Rigidity, Codimension-$k$ Shadiness, and $\ell_\infty$-Sum Transfer

This module (`PaperLib.Analysis.Normed.ProjectionRigidity.OperatorRigidity`) develops
projection-rigidity results bridging relative projection constants, `1`-complemented subspaces,
fixed-point rigidity of linear operators, codimension-`k` shadiness, and finite `ℓ_∞`-direct
sums:

1. **Compactness attainment for `1`-complementation**: on a finite-dimensional space over
   `𝕜 ∈ {ℝ, ℂ}`, a nontrivial subspace `M` is `1`-complemented if and only if
   `M.relativeProjectionConstant = 1`, together with subspace restriction
   (`PaperLib.Submodule.IsOneComplemented.of_le`) and transitivity
   (`PaperLib.Submodule.IsOneComplemented.trans`).
2. **Codimension-`k` shadiness**: `PaperLib.NormedSpace.IsShadyInCodim c k X`, expressing that
   every continuous linear retraction onto a subspace of codimension between `1` and `k` has norm
   at least `c`, with relative-projection-constant, isometric-invariance, monotonicity, and
   low-dimension obstruction API.
3. **Dor–Gleit–Lazar fixed-point rigidity**: absence of `1`-complemented subspaces in codimension
   at most `k` (or shadiness in codimension `k`) yields `δ > 0` such that every operator `T` with
   large fixed-point space `ker (T - 1)` and `‖T - 1‖ ≥ 1` satisfies `‖T‖ ≥ 1 + δ`.
4. **Finite `ℓ_∞`-sum summand lemma**: every nonzero vector in a finite `PiLp ⊤` sum lies
   in a `1`-complemented isometric copy of one of the summands, and nontrivial complementary
   summands produce proper `1`-complemented summands.
5. **Gleit–Lazar–Kobos codimension-`k` shadiness transfer**: spaces covered by `1`-complemented
   isometric copies of finitely many codimension-`k` shady spaces `V i` inherit a uniform
   shadiness constant `c > 1` independent of ambient dimension.

## Main declarations

- `PaperLib.Submodule.isOneComplemented_iff_relativeProjectionConstant_eq_one`,
  `PaperLib.Submodule.IsOneComplemented.of_le`,
  `PaperLib.Submodule.relativeProjectionConstant_submoduleOf_le`,
  `PaperLib.Submodule.IsOneComplemented.trans`,
  `PaperLib.Submodule.IsOneComplemented.of_submoduleOf`:
  exact `1`-complementation criterion via relative projection constant `= 1`, subspace restriction,
  and transitivity.
- `PaperLib.NormedSpace.IsShadyInCodim`, `PaperLib.NormedSpace.isShadyInCodim_def`,
  `PaperLib.NormedSpace.isShadyInCodim_iff`,
  `PaperLib.NormedSpace.isShadyInCodim_iff_le_relativeProjectionConstant`,
  `PaperLib.LinearIsometryEquiv.isShadyInCodim_iff`,
  `PaperLib.NormedSpace.IsShadyInCodim.mono`,
  `PaperLib.NormedSpace.IsShadyInCodim.not_isOneComplemented`,
  `PaperLib.NormedSpace.not_isShadyInCodim_of_one_le_finrank_le_succ`:
  codimension-`k` shadiness predicate and API.
- `PaperLib.NormedSpace.exists_one_add_lt_norm_of_not_isOneComplemented`,
  `PaperLib.NormedSpace.exists_one_add_lt_norm_of_isShadyInCodim`:
  Dor–Gleit–Lazar fixed-point rigidity.
- `PaperLib.NormedSpace.exists_isOneComplemented_linearIsometryEquiv_piLp_top`,
  `PaperLib.NormedSpace.exists_isOneComplemented_proper_summand_piLp_top`:
  `1`-complemented isometric summands in finite `PiLp ⊤` direct sums.
- `PaperLib.NormedSpace.exists_isShadyInCodim_of_forall_isOneComplemented_isometry`,
  `PaperLib.NormedSpace.exists_isShadyInCodim_of_forall_relativeProjectionConstant_eq_one_isometry`:
  dimension-independent codimension-`k` shadiness transfer.
- `PaperLib.NormedSpace.not_isShadyInCodim_fin_two`,
  `PaperLib.NormedSpace.not_isShadyInCodim_fin_three`,
  `PaperLib.NormedSpace.exists_isOneComplemented_proper_summand_piLp_top_fin_two`:
  concrete witnesses.

## References

* Tomasz Kobos, *Finite-dimensional normed spaces without small-norm hyperplane projections*,
  arXiv:2610.09113 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Module Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib

namespace Submodule

section Attainment

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X]

/-- On a finite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}`, a nontrivial subspace `M ⊆ X` is
`1`-complemented if and only if its relative projection constant equals `1`. -/
theorem isOneComplemented_iff_relativeProjectionConstant_eq_one (M : Submodule 𝕜 X)
    [Nontrivial M] : M.IsOneComplemented ↔ M.relativeProjectionConstant = 1 := by
  refine ⟨IsOneComplemented.relativeProjectionConstant_eq_one, fun hM ↦ ?_⟩
  have : ProperSpace (X →L[𝕜] M) := FiniteDimensional.proper_rclike 𝕜 (X →L[𝕜] M)
  let K : Set (X →L[𝕜] M) := {P : X →L[𝕜] M | (∀ y : M, P y = y) ∧ ‖P‖ ≤ 2}
  have hretract_closed : IsClosed {P : X →L[𝕜] M | ∀ y : M, P y = y} := by
    have heq : {P : X →L[𝕜] M | ∀ y : M, P y = y} =
        ⋂ y : M, {P : X →L[𝕜] M | P y = y} := by
      ext P
      simp [Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun y ↦
      isClosed_eq (ContinuousLinearMap.apply 𝕜 M (y : X)).continuous continuous_const
  have hK_eq : K = Metric.closedBall (0 : X →L[𝕜] M) 2 ∩ {P : X →L[𝕜] M | ∀ y : M, P y = y} := by
    ext P
    simp [K, Metric.mem_closedBall, dist_zero_right, and_comm]
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_closedBall (0 : X →L[𝕜] M) 2).inter_right hretract_closed
  have hK_ne : K.Nonempty := by
    have hlt : M.relativeProjectionConstant < ENNReal.ofReal 2 := by
      rw [hM, ENNReal.ofReal_ofNat]
      norm_num
    obtain ⟨P, hP, hPnorm⟩ := M.relativeProjectionConstant_lt_iff.1 hlt
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff zero_lt_two] at hPnorm
    exact ⟨P, hP, hPnorm.le⟩
  obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine _root_.Submodule.isOneComplemented_iff.2 ⟨P₀, hP₀_mem.1, ?_⟩
  by_contra! hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
  set r : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hr_gt : 1 < r := lt_add_of_pos_right 1 (by positivity)
  have hr_le : r ≤ 2 := by
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hr_lt : r < ‖P₀‖ := by linarith
  have hlt_r : M.relativeProjectionConstant < ENNReal.ofReal r := by
    rw [hM]
    exact ENNReal.one_lt_ofReal.2 hr_gt
  obtain ⟨P, hP, hPnorm⟩ := M.relativeProjectionConstant_lt_iff.1 hlt_r
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr_gt)] at hPnorm
  have hP_mem : P ∈ K := ⟨hP, hPnorm.le.trans hr_le⟩
  exact absurd (hP₀_min hP_mem) (not_le_of_gt (hPnorm.trans hr_lt))

end Attainment

section RestrictionTransitivity

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def submoduleOfIsometry {M V : Submodule 𝕜 X} (hMV : M ≤ V) :
    M.submoduleOf V ≃ₗᵢ[𝕜] M where
  toLinearEquiv := Submodule.submoduleOfEquivOfLe hMV
  norm_map' _ := rfl

/-- **Subspace restriction of `1`-complementation.** If `M ≤ V` and `M` is `1`-complemented in
`X`, then `M.submoduleOf V` is `1`-complemented in `V`. -/
theorem IsOneComplemented.of_le {M V : Submodule 𝕜 X} (hM : M.IsOneComplemented) (hMV : M ≤ V) :
    (M.submoduleOf V).IsOneComplemented := by
  obtain ⟨P, hP, hPnorm⟩ := _root_.Submodule.isOneComplemented_iff.1 hM
  let e := submoduleOfIsometry hMV
  let R : V →L[𝕜] M.submoduleOf V :=
    e.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp V.subtypeL)
  refine _root_.Submodule.isOneComplemented_iff.2 ⟨R, fun y ↦ ?_, ?_⟩
  · have hyM : (e y : X) = (y : V) := rfl
    change e.symm (P ((y : V) : X)) = y
    have hPy : P ((y : V) : X) = e y := hP (e y)
    rw [hPy, e.symm_apply_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    calc ‖R v‖ = ‖e.symm (P (v : X))‖ := rfl
      _ = ‖P (v : X)‖ := e.symm.norm_map _
      _ ≤ ‖P‖ * ‖(v : X)‖ := P.le_opNorm _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hPnorm (norm_nonneg v)
      _ = ‖v‖ := one_mul _

/-- **Subspace restriction bound for relative projection constants.** If `M ≤ V`, then the
relative projection constant of `M.submoduleOf V` in `V` is at most that of `M` in `X`. -/
theorem relativeProjectionConstant_submoduleOf_le {M V : Submodule 𝕜 X} (hMV : M ≤ V) :
    (M.submoduleOf V).relativeProjectionConstant ≤ M.relativeProjectionConstant := by
  rw [_root_.Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  let e := submoduleOfIsometry hMV
  let R : V →L[𝕜] M.submoduleOf V :=
    e.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp V.subtypeL)
  have hR : ∀ y : M.submoduleOf V, R y = y := fun y ↦ by
    change e.symm (P ((y : V) : X)) = y
    rw [show P ((y : V) : X) = e y from hP (e y), e.symm_apply_apply]
  refine (_root_.Submodule.relativeProjectionConstant_le_of_retraction R hR).trans ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun v ↦ ?_
  calc ‖R v‖ = ‖e.symm (P (v : X))‖ := rfl
    _ = ‖P (v : X)‖ := e.symm.norm_map _
    _ ≤ ‖P‖ * ‖(v : X)‖ := P.le_opNorm _

/-- **Transitivity of `1`-complementation.** If `V ⊆ X` is `1`-complemented in `X` and `M ⊆ V` is
`1`-complemented in `V`, then `M.map V.subtype` is `1`-complemented in `X`. -/
theorem IsOneComplemented.trans {V : Submodule 𝕜 X} {M : Submodule 𝕜 V}
    (hM : M.IsOneComplemented) (hV : V.IsOneComplemented) :
    (M.map V.subtype).IsOneComplemented := by
  obtain ⟨P₁, hP₁, hP₁norm⟩ := _root_.Submodule.isOneComplemented_iff.1 hM
  obtain ⟨P₂, hP₂, hP₂norm⟩ := _root_.Submodule.isOneComplemented_iff.1 hV
  let e : M ≃ₗᵢ[𝕜] M.map V.subtype :=
    { toLinearEquiv := Submodule.equivMapOfInjective V.subtype V.subtype_injective M
      norm_map' := fun _ ↦ rfl }
  let P : X →L[𝕜] M.map V.subtype :=
    e.toLinearIsometry.toContinuousLinearMap.comp (P₁.comp P₂)
  refine _root_.Submodule.isOneComplemented_iff.2 ⟨P, fun z ↦ ?_, ?_⟩
  · obtain ⟨⟨y, hyV⟩, hyM, hy_eq⟩ := z.property
    have hP₂z : P₂ (z : X) = ⟨y, hyV⟩ := by
      have hzV : (z : X) = y := hy_eq.symm
      simpa [hzV] using hP₂ ⟨y, hyV⟩
    apply Subtype.ext
    change ((e (P₁ (P₂ (z : X))) : M.map V.subtype) : X) = (z : X)
    rw [hP₂z]
    have hP₁y : P₁ ⟨y, hyV⟩ = ⟨⟨y, hyV⟩, hyM⟩ := hP₁ ⟨⟨y, hyV⟩, hyM⟩
    rw [hP₁y]
    exact hy_eq
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    calc ‖P x‖ = ‖e (P₁ (P₂ x))‖ := rfl
      _ = ‖P₁ (P₂ x)‖ := e.norm_map _
      _ ≤ ‖P₁‖ * ‖P₂ x‖ := P₁.le_opNorm _
      _ ≤ 1 * (‖P₂‖ * ‖x‖) := mul_le_mul hP₁norm (P₂.le_opNorm x) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖x‖) := by
          gcongr
      _ = ‖x‖ := by ring

/-- Transitivity of `1`-complementation in terms of `Submodule.submoduleOf` for `M ≤ V`. -/
theorem IsOneComplemented.of_submoduleOf {M V : Submodule 𝕜 X}
    (hM : (M.submoduleOf V).IsOneComplemented) (hV : V.IsOneComplemented) (hMV : M ≤ V) :
    M.IsOneComplemented := by
  have hmap : (M.submoduleOf V).map V.subtype = M := by
    rw [Submodule.submoduleOf, Submodule.map_comap_eq, V.range_subtype, inf_of_le_right hMV]
  rw [← hmap]
  exact IsOneComplemented.trans hM hV

end RestrictionTransitivity

end Submodule

namespace NormedSpace

section ShadyInCodim

/-- A real normed space `X` is **`c`-shady in codimension `k`** if every continuous `ℝ`-linear
retraction `P : X →L[ℝ] Y` onto a subspace `Y ⊆ X` satisfying
`Module.finrank ℝ X ≤ Module.finrank ℝ Y + k` and `Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X`
has operator norm `c ≤ ‖P‖`. -/
def IsShadyInCodim (c : ℝ) (k : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y : Submodule ℝ X), Module.finrank ℝ X ≤ Module.finrank ℝ Y + k →
    Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X →
    ∀ (P : X →L[ℝ] Y), (∀ y : Y, P y = y) → c ≤ ‖P‖

/-- Defining formula for `PaperLib.NormedSpace.IsShadyInCodim`. -/
theorem isShadyInCodim_def (c : ℝ) (k : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsShadyInCodim c k X ↔
      ∀ (Y : Submodule ℝ X), Module.finrank ℝ X ≤ Module.finrank ℝ Y + k →
        Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X →
        ∀ (P : X →L[ℝ] Y), (∀ y : Y, P y = y) → c ≤ ‖P‖ :=
  Iff.rfl

/-- Characterization of `PaperLib.NormedSpace.IsShadyInCodim`. -/
@[grind =]
theorem isShadyInCodim_iff {c : ℝ} {k : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsShadyInCodim c k X ↔
      ∀ (Y : Submodule ℝ X), Module.finrank ℝ X ≤ Module.finrank ℝ Y + k →
        Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X →
        ∀ (P : X →L[ℝ] Y), (∀ y : Y, P y = y) → c ≤ ‖P‖ :=
  Iff.rfl

/-- For `0 ≤ c`, `IsShadyInCodim c k X` holds iff every subspace `Y ⊆ X` of codimension between `1`
and `k` satisfies `ENNReal.ofReal c ≤ Y.relativeProjectionConstant`. -/
theorem isShadyInCodim_iff_le_relativeProjectionConstant {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsShadyInCodim c k X ↔
      ∀ (Y : Submodule ℝ X), Module.finrank ℝ X ≤ Module.finrank ℝ Y + k →
        Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X →
        ENNReal.ofReal c ≤ Y.relativeProjectionConstant := by
  rw [isShadyInCodim_iff]
  constructor
  · intro h Y hlo hhi
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h Y hlo hhi P hP)
  · intro h Y hlo hhi P hP
    have hrel := (Submodule.le_relativeProjectionConstant_iff.1 (h Y hlo hhi)) P hP
    have htoReal := ENNReal.toReal_mono eNorm_ne_top hrel
    rwa [ENNReal.toReal_ofReal hc, toReal_eNorm] at htoReal

/-- Monotonicity of `IsShadyInCodim` in the lower-bound constant `c`. -/
theorem IsShadyInCodim.mono {c c' : ℝ} {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hc : c' ≤ c) (h : IsShadyInCodim c k X) :
    IsShadyInCodim c' k X :=
  fun Y hlo hhi P hP ↦ hc.trans (h Y hlo hhi P hP)

/-- When `1 < c`, `IsShadyInCodim c k X` rules out `1`-complemented subspaces in codimension
between `1` and `k`. -/
theorem IsShadyInCodim.not_isOneComplemented {c : ℝ} {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hc : 1 < c) (h : IsShadyInCodim c k X)
    (Y : Submodule ℝ X) (hlo : Module.finrank ℝ X ≤ Module.finrank ℝ Y + k)
    (hhi : Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X) : ¬ Y.IsOneComplemented := by
  intro hY
  obtain ⟨P, hP, hPnorm⟩ := Submodule.isOneComplemented_iff.1 hY
  have hcP : c ≤ ‖P‖ := h Y hlo hhi P hP
  linarith

/-- If `1 ≤ k`, `1 < c`, and `1 ≤ Module.finrank ℝ X ≤ k + 1`, then `X` cannot be `c`-shady in
codimension `k` (since `{0}` or a `1`-dimensional line is `1`-complemented). -/
theorem not_isShadyInCodim_of_one_le_finrank_le_succ {c : ℝ} {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hk : 1 ≤ k) (hc : 1 < c)
    (h1 : 1 ≤ Module.finrank ℝ X) (hle : Module.finrank ℝ X ≤ k + 1) :
    ¬ IsShadyInCodim c k X := by
  intro hshady
  by_cases hdim1 : Module.finrank ℝ X = 1
  · exact hshady.not_isOneComplemented hc ⊥ (by simp [hdim1, hk]) (by simp [hdim1])
      Submodule.isOneComplemented_bot
  · have h2 : 2 ≤ Module.finrank ℝ X := by omega
    have hnt : Nontrivial X := Module.nontrivial_of_finrank_pos h1
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    let L : Submodule ℝ X := Submodule.span ℝ {x}
    have hLdim : Module.finrank ℝ L = 1 := finrank_span_singleton hx
    have hL1 : L.IsOneComplemented := Submodule.isOneComplemented_of_finrank_eq_one hLdim
    exact hshady.not_isOneComplemented hc L (by omega) (by omega) hL1

end ShadyInCodim

end NormedSpace

namespace LinearIsometryEquiv

private theorem isShadyInCodim_mp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U : X ≃ₗᵢ[ℝ] Y) {c : ℝ} {k : ℕ}
    (hX : NormedSpace.IsShadyInCodim c k X) : NormedSpace.IsShadyInCodim c k Y := by
  intro M' hlo hhi P' hP'
  let M : Submodule ℝ X := M'.map U.symm.toLinearEquiv.toLinearMap
  let eM : M' ≃ₗᵢ[ℝ] M :=
    { toLinearEquiv := U.symm.toLinearEquiv.submoduleMap M'
      norm_map' := fun z ↦ U.symm.norm_map z }
  let P : X →L[ℝ] M :=
    eM.toLinearIsometry.toContinuousLinearMap.comp
      (P'.comp U.toLinearIsometry.toContinuousLinearMap)
  have hdim_amb : Module.finrank ℝ X = Module.finrank ℝ Y := U.toLinearEquiv.finrank_eq
  have hdim_M : Module.finrank ℝ M = Module.finrank ℝ M' := eM.toLinearEquiv.finrank_eq.symm
  have hP : ∀ z : M, P z = z := by
    rintro ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    change U.symm (P' (U (U.symm y))) = U.symm y
    rw [U.apply_symm_apply]
    exact congrArg U.symm (congrArg Subtype.val (hP' ⟨y, hy⟩))
  have hcP : c ≤ ‖P‖ := hX M (by omega) (by omega) P hP
  refine hcP.trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P') fun x ↦ ?_
  calc ‖P x‖ = ‖eM (P' (U x))‖ := rfl
    _ = ‖P' (U x)‖ := eM.norm_map _
    _ ≤ ‖P'‖ * ‖U x‖ := P'.le_opNorm _
    _ = ‖P'‖ * ‖x‖ := by rw [U.norm_map]

/-- **Isometric invariance of codimension-`k` shadiness.** A linear isometric equivalence
`U : X ≃ₗᵢ[ℝ] Y` preserves and reflects `PaperLib.NormedSpace.IsShadyInCodim`. -/
theorem isShadyInCodim_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U : X ≃ₗᵢ[ℝ] Y) {c : ℝ} {k : ℕ} :
    NormedSpace.IsShadyInCodim c k X ↔ NormedSpace.IsShadyInCodim c k Y :=
  ⟨isShadyInCodim_mp U, isShadyInCodim_mp U.symm⟩

end LinearIsometryEquiv

namespace NormedSpace

section DorGleitLazar

/-- **Dor–Gleit–Lazar fixed-point rigidity.** If a finite-dimensional space `X` over `𝕜 ∈ {ℝ, ℂ}`
contains no `1`-complemented subspace of dimension in `{d, ..., finrank X - 1}` (with `1 ≤ d` and
`d + 1 ≤ finrank X`), then there exists `δ > 0` such that every operator `T : X →L[𝕜] X` with
`d ≤ finrank (ker (T - 1))` and `1 ≤ ‖T - 1‖` satisfies `1 + δ ≤ ‖T‖`. -/
theorem exists_one_add_lt_norm_of_not_isOneComplemented {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {d : ℕ} (hd : 1 ≤ d)
    (hd_lt : d + 1 ≤ Module.finrank 𝕜 X)
    (hno : ∀ M : Submodule 𝕜 X, d ≤ Module.finrank 𝕜 M →
      Module.finrank 𝕜 M + 1 ≤ Module.finrank 𝕜 X → ¬ M.IsOneComplemented) :
    ∃ δ > 0, ∀ T : X →L[𝕜] X,
      d ≤ Module.finrank 𝕜 (LinearMap.ker (T - 1).toLinearMap) →
      1 ≤ ‖T - 1‖ → 1 + δ ≤ ‖T‖ := by
  classical
  have hX_nt : Nontrivial X := Module.nontrivial_of_finrank_pos (Nat.zero_lt_of_lt hd_lt)
  have hid_norm : ‖(1 : X →L[𝕜] X)‖ = 1 := ContinuousLinearMap.norm_id
  obtain ⟨c, hc_gt, hc_bound⟩ :=
    exists_one_lt_norm_projection_of_not_isOneComplemented
      {m : ℕ | d ≤ m ∧ m + 1 ≤ Module.finrank 𝕜 X} fun M ⟨hlo, hhi⟩ ↦ hno M hlo hhi
  by_contra! hcontra
  choose T hTker hTdiff hTnorm using fun m : ℕ ↦ hcontra (1 / ((m : ℝ) + 1)) (by positivity)
  let n : ℕ := Module.finrank 𝕜 X
  let E := EuclideanSpace 𝕜 (Fin n)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)).symm
  have hv_exists : ∀ m : ℕ, ∃ v : Fin d → E,
      Orthonormal 𝕜 v ∧
        ∀ j : Fin d, v j ∈ (LinearMap.ker (T m - 1).toLinearMap).map e.toLinearMap := by
    intro m
    let K_m : Submodule 𝕜 E := (LinearMap.ker (T m - 1).toLinearMap).map e.toLinearMap
    have hK_dim : d ≤ Module.finrank 𝕜 K_m := by
      have hmap : Module.finrank 𝕜 K_m = Module.finrank 𝕜 (LinearMap.ker (T m - 1).toLinearMap) :=
        (e.toLinearEquiv.submoduleMap (LinearMap.ker (T m - 1).toLinearMap)).finrank_eq.symm
      rw [hmap]
      exact hTker m
    let b := stdOrthonormalBasis 𝕜 K_m
    refine ⟨fun j ↦ (b (Fin.castLE hK_dim j) : E), ?_, fun j ↦ (b (Fin.castLE hK_dim j)).property⟩
    have hinj : Function.Injective (Fin.castLE hK_dim) := Fin.castLE_injective hK_dim
    have horth : Orthonormal 𝕜 (fun j : Fin d ↦ b (Fin.castLE hK_dim j)) :=
      b.orthonormal.comp (Fin.castLE hK_dim) hinj
    rw [orthonormal_iff_ite] at horth ⊢
    intro i j
    exact horth i j
  choose v hv_orth hv_mem using hv_exists
  have : ProperSpace (X →L[𝕜] X) := FiniteDimensional.proper_rclike 𝕜 (X →L[𝕜] X)
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  let S_op : Set (X →L[𝕜] X) := Metric.closedBall 0 2
  let S_vec : Set (Fin d → E) := Set.pi Set.univ fun _ ↦ Metric.sphere (0 : E) 1
  have hS_compact : IsCompact (S_op ×ˢ S_vec) :=
    (isCompact_closedBall (0 : X →L[𝕜] X) 2).prod
      (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1)
  have hseq_mem : ∀ m : ℕ, (T m, v m) ∈ S_op ×ˢ S_vec := by
    intro m
    refine ⟨?_, fun j _ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : 1 / ((m : ℝ) + 1) ≤ ‖(1 : X →L[𝕜] X)‖ := by
        rw [hid_norm]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact (hTnorm m).le.trans (by linarith [hid_norm])
    · rw [Metric.mem_sphere, dist_zero_right]
      exact (hv_orth m).1 j
  obtain ⟨⟨T₀, v₀⟩, _, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq hseq_mem
  have hT_tend : Tendsto (fun m ↦ T (φ m)) atTop (𝓝 T₀) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hv_tend : Tendsto (fun m ↦ v (φ m)) atTop (𝓝 v₀) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hT₀_norm : ‖T₀‖ ≤ 1 := by
    have hbd : ∀ m : ℕ, ‖T (φ m)‖ ≤ 1 + 1 / ((m : ℝ) + 1) := by
      intro m
      have hm_le : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
        gcongr
        exact hφ_mono.id_le m
      have hdiv : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm_le
      exact (hTnorm (φ m)).le.trans (by linarith)
    have hlim_rhs : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto' hT_tend.norm hlim_rhs hbd
  have hT₀_diff : 1 ≤ ‖T₀ - 1‖ := by
    have hlim : Tendsto (fun m ↦ ‖T (φ m) - 1‖) atTop (𝓝 ‖T₀ - 1‖) :=
      (hT_tend.sub tendsto_const_nhds).norm
    exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦ hTdiff (φ m))
  have hv₀_orth : Orthonormal 𝕜 v₀ := by
    rw [orthonormal_iff_ite]
    intro i j
    have hvi : Tendsto (fun m ↦ v (φ m) i) atTop (𝓝 (v₀ i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hv_tend
    have hvj : Tendsto (fun m ↦ v (φ m) j) atTop (𝓝 (v₀ j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hv_tend
    have hinner_tend : Tendsto (fun m ↦ ⟪v (φ m) i, v (φ m) j⟫_𝕜) atTop (𝓝 ⟪v₀ i, v₀ j⟫_𝕜) :=
      hvi.inner hvj
    have hinner_const : ∀ m : ℕ, ⟪v (φ m) i, v (φ m) j⟫_𝕜 = if i = j then 1 else 0 :=
      fun m ↦ (orthonormal_iff_ite.1 (hv_orth (φ m))) i j
    simp_rw [hinner_const] at hinner_tend
    exact (tendsto_const_nhds_iff.1 hinner_tend).symm
  let u₀ : Fin d → X := fun j ↦ e.symm (v₀ j)
  have hu₀_ker : ∀ j : Fin d, u₀ j ∈ LinearMap.ker (T₀ - 1).toLinearMap := by
    intro j
    let u_seq : ℕ → X := fun m ↦ e.symm (v (φ m) j)
    have hu_tend : Tendsto u_seq atTop (𝓝 (u₀ j)) :=
      e.symm.continuous.continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hv_tend)
    have hTu_eq : ∀ m : ℕ, T (φ m) (u_seq m) = u_seq m := by
      intro m
      obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 (hv_mem (φ m) j)
      have hux : u_seq m = x := by
        dsimp [u_seq]
        rw [← hxe]
        exact e.symm_apply_apply x
      rw [hux]
      rw [LinearMap.mem_ker] at hx
      change (T (φ m) - 1) x = 0 at hx
      rwa [sub_apply, one_apply_eq_self, sub_eq_zero] at hx
    have happly_cont : Continuous (fun p : (X →L[𝕜] X) × X ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hTu_tend : Tendsto (fun m ↦ T (φ m) (u_seq m)) atTop (𝓝 (T₀ (u₀ j))) :=
      (happly_cont.tendsto (T₀, u₀ j)).comp (hT_tend.prodMk_nhds hu_tend)
    have hTu_tend' : Tendsto (fun m ↦ T (φ m) (u_seq m)) atTop (𝓝 (u₀ j)) := by
      simp_rw [hTu_eq]
      exact hu_tend
    have hfix : T₀ (u₀ j) = u₀ j := tendsto_nhds_unique hTu_tend hTu_tend'
    rw [LinearMap.mem_ker]
    change (T₀ - 1) (u₀ j) = 0
    rw [sub_apply, one_apply_eq_self, hfix, sub_self]
  have hu₀_li : LinearIndependent 𝕜 u₀ := by
    change LinearIndependent 𝕜 (e.symm.toLinearEquiv.toLinearMap ∘ v₀)
    exact hv₀_orth.linearIndependent.map' e.symm.toLinearEquiv.toLinearMap
      e.symm.toLinearEquiv.ker
  have hker_dim : d ≤ Module.finrank 𝕜 (LinearMap.ker (T₀ - 1).toLinearMap) := by
    have hle : Submodule.span 𝕜 (Set.range u₀) ≤ LinearMap.ker (T₀ - 1).toLinearMap :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hu₀_ker)
    have hspan_dim : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range u₀)) = d := by
      rw [finrank_span_eq_card hu₀_li, Fintype.card_fin]
    exact hspan_dim ▸ Submodule.finrank_mono hle
  obtain ⟨P, hP_idem, hP_norm, hP_range, -, -⟩ :=
    ContinuousLinearMap.tendsto_cesaroMean_of_norm_le_one T₀ hT₀_norm
  have hker_1comp : (LinearMap.ker (T₀ - 1).toLinearMap).IsOneComplemented :=
    Submodule.isOneComplemented_iff_exists_isIdempotentElem.2 ⟨P, hP_idem, hP_range, hP_norm⟩
  have hker_nt : Nontrivial (LinearMap.ker (T₀ - 1).toLinearMap) :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le hd hker_dim)
  have hker_eq_amb :
      Module.finrank 𝕜 (LinearMap.ker (T₀ - 1).toLinearMap) = Module.finrank 𝕜 X := by
    by_contra hne
    have hlt : Module.finrank 𝕜 (LinearMap.ker (T₀ - 1).toLinearMap) + 1 ≤ Module.finrank 𝕜 X :=
      Nat.lt_of_le_of_ne (Submodule.finrank_le _) hne
    have hrpc_eq : (LinearMap.ker (T₀ - 1).toLinearMap).relativeProjectionConstant = 1 :=
      Submodule.IsOneComplemented.relativeProjectionConstant_eq_one hker_1comp
    have hrpc_ge :
        ENNReal.ofReal c ≤ (LinearMap.ker (T₀ - 1).toLinearMap).relativeProjectionConstant := by
      rw [Submodule.le_relativeProjectionConstant_iff]
      intro R hR
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hc_bound _ ⟨hker_dim, hlt⟩ R hR)
    rw [hrpc_eq] at hrpc_ge
    have hle1 : c ≤ 1 := by
      have hto := ENNReal.toReal_mono ENNReal.one_ne_top hrpc_ge
      rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_one.trans hc_gt.le)] at hto
    linarith
  have hker_top : LinearMap.ker (T₀ - 1).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq hker_eq_amb
  have hT₀_eq_one : T₀ - 1 = 0 := by
    ext x
    have hx : x ∈ LinearMap.ker (T₀ - 1).toLinearMap := hker_top ▸ Submodule.mem_top
    exact hx
  rw [hT₀_eq_one, norm_zero] at hT₀_diff
  linarith

/-- **Dor–Gleit–Lazar fixed-point rigidity for `k`-shady spaces.** For any `1 ≤ k`, `1 < c`, and
any finite-dimensional real normed space `X` satisfying `IsShadyInCodim c k X`, there exists `δ > 0`
such that every operator `T : X →L[ℝ] X` with
`(Module.finrank ℝ X : ℤ) - k ≤ Module.finrank ℝ (LinearMap.ker (T - 1).toLinearMap)` and
`1 ≤ ‖T - 1‖` obeys `1 + δ ≤ ‖T‖`. -/
theorem exists_one_add_lt_norm_of_isShadyInCodim {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hshady : IsShadyInCodim c k X) :
    ∃ δ > 0, ∀ T : X →L[ℝ] X,
      (Module.finrank ℝ X : ℤ) - k ≤ Module.finrank ℝ (LinearMap.ker (T - 1).toLinearMap) →
      1 ≤ ‖T - 1‖ → 1 + δ ≤ ‖T‖ := by
  by_cases hdim0 : Module.finrank ℝ X = 0
  · refine ⟨1, zero_lt_one, fun T _ hTdiff ↦ ?_⟩
    have : Subsingleton X := Module.finrank_zero_iff.1 hdim0
    have hT0 : T - 1 = 0 := Subsingleton.elim _ _
    rw [hT0, norm_zero] at hTdiff
    linarith
  · have hdim_pos : 1 ≤ Module.finrank ℝ X := Nat.pos_of_ne_zero hdim0
    by_cases hle : Module.finrank ℝ X ≤ k + 1
    · exact absurd hshady (not_isShadyInCodim_of_one_le_finrank_le_succ hk hc hdim_pos hle)
    · have hdim_ge : k + 2 ≤ Module.finrank ℝ X := by omega
      let d : ℕ := Module.finrank ℝ X - k
      have hd : 1 ≤ d := by omega
      have hd_lt : d + 1 ≤ Module.finrank ℝ X := by omega
      have hno : ∀ M : Submodule ℝ X, d ≤ Module.finrank ℝ M →
          Module.finrank ℝ M + 1 ≤ Module.finrank ℝ X → ¬ M.IsOneComplemented := by
        intro M hlo hhi
        exact hshady.not_isOneComplemented hc M (by omega) hhi
      obtain ⟨δ, hδ, hrig⟩ := exists_one_add_lt_norm_of_not_isOneComplemented hd hd_lt hno
      refine ⟨δ, hδ, fun T hker hdiff ↦ hrig T ?_ hdiff⟩
      omega

end DorGleitLazar

section PiLpTopSummands

/-- Every nonzero vector `x` in a finite `ℓ_∞`-direct sum `PiLp ⊤ V` belongs to a `1`-complemented
subspace `W` (hence `W.relativeProjectionConstant = 1`) that is linearly isometric to `V i` for
some coordinate `i`. -/
theorem exists_isOneComplemented_linearIsometryEquiv_piLp_top {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {x : PiLp ⊤ V} (hx : x ≠ 0) :
    ∃ (i : ι) (W : Submodule ℝ (PiLp ⊤ V)),
      x ∈ W ∧ W.IsOneComplemented ∧ W.relativeProjectionConstant = 1 ∧ Nonempty (W ≃ₗᵢ[ℝ] V i) := by
  classical
  have hι : Nonempty ι := by
    by_contra hEmpty
    have : IsEmpty ι := not_nonempty_iff.1 hEmpty
    exact hx (Subsingleton.elim x 0)
  obtain ⟨i, -, hi_max⟩ := Finset.univ.exists_max_image (fun k : ι ↦ ‖x k‖) Finset.univ_nonempty
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxi_norm_eq : ‖x i‖ = ‖x‖ := by
    rw [PiLp.norm_eq_ciSup]
    exact le_antisymm (le_ciSup (Finite.bddAbove_range (fun k : ι ↦ ‖x k‖)) i)
      (ciSup_le fun k ↦ hi_max k (Finset.mem_univ k))
  have hxi_pos : 0 < ‖x i‖ := hxi_norm_eq.symm ▸ hx_norm_pos
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℝ (x i) hxi_pos.ne'
  change f (x i) = ‖x i‖ at hf_val
  let U : ∀ k : ι, V i →ₗ[ℝ] V k := fun k ↦
    if h : k = i then h ▸ LinearMap.id else (‖x i‖⁻¹ • f.toLinearMap).smulRight (x k)
  let T_lin : V i →ₗ[ℝ] PiLp ⊤ V :=
    (WithLp.linearEquiv ⊤ ℝ (∀ k, V k)).symm.toLinearMap.comp (LinearMap.pi U)
  have hUk_eval : ∀ k : ι, ∀ v : V i, (T_lin v) k = U k v := fun _ _ ↦ rfl
  have hUi : ∀ v : V i, U i v = v := fun v ↦ by simp [U]
  have hUk_ne : ∀ {k : ι}, k ≠ i → ∀ v : V i, U k v = (‖x i‖⁻¹ * f v) • x k := by
    intro k hk v
    simp [U, hk]
  have hT_norm : ∀ v : V i, ‖T_lin v‖ = ‖v‖ := by
    intro v
    refine le_antisymm ?_ ?_
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun k ↦ ?_
      rw [hUk_eval]
      by_cases hki : k = i
      · subst hki
        rw [hUi]
      · rw [hUk_ne hki, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos hxi_pos]
        have hf_le : |f v| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs, hf_norm] using f.le_opNorm v
        have hxk_le : ‖x k‖ ≤ ‖x i‖ := hi_max k (Finset.mem_univ k)
        calc ‖x i‖⁻¹ * |f v| * ‖x k‖ ≤ ‖x i‖⁻¹ * ‖v‖ * ‖x i‖ := by
              gcongr
          _ = ‖v‖ := by
              rw [mul_right_comm, inv_mul_cancel₀ hxi_pos.ne', one_mul]
    · calc ‖v‖ = ‖(T_lin v) i‖ := by rw [hUk_eval, hUi]
        _ ≤ ‖T_lin v‖ := PiLp.norm_apply_le (T_lin v) i
  let T : V i →ₗᵢ[ℝ] PiLp ⊤ V :=
    { toLinearMap := T_lin
      norm_map' := hT_norm }
  let W : Submodule ℝ (PiLp ⊤ V) := LinearMap.range T.toLinearMap
  have hxW : x ∈ W := by
    refine ⟨x i, ?_⟩
    ext k
    change U k (x i) = x k
    by_cases hki : k = i
    · subst hki
      rw [hUi]
    · rw [hUk_ne hki, hf_val, inv_mul_cancel₀ hxi_pos.ne', one_smul]
  have hW_1comp : W.IsOneComplemented := by
    let π : PiLp ⊤ V →L[ℝ] V i := PiLp.proj ⊤ V i
    let e : V i ≃ₗᵢ[ℝ] W := T.equivRange
    let P : PiLp ⊤ V →L[ℝ] W := e.toLinearIsometry.toContinuousLinearMap.comp π
    refine Submodule.isOneComplemented_iff.2 ⟨P, fun y ↦ ?_, ?_⟩
    · obtain ⟨v, hv⟩ := y.property
      have hπy : π (y : PiLp ⊤ V) = v := by
        change (y : PiLp ⊤ V) i = v
        rw [← hv]
        exact hUi v
      have hev : e v = y := Subtype.ext hv
      change e (π (y : PiLp ⊤ V)) = y
      rw [hπy, hev]
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [one_mul]
      calc ‖P z‖ = ‖e (π z)‖ := rfl
        _ = ‖z i‖ := e.norm_map _
        _ ≤ ‖z‖ := PiLp.norm_apply_le z i
  have hW_nt : Nontrivial W := ⟨⟨0, ⟨x, hxW⟩, fun h0 ↦ hx (congrArg Subtype.val h0.symm)⟩⟩
  exact ⟨i, W, hxW, hW_1comp,
    Submodule.IsOneComplemented.relativeProjectionConstant_eq_one hW_1comp,
    ⟨T.equivRange.symm⟩⟩

/-- In a finite `ℓ_∞`-direct sum `PiLp ⊤ V`, if `j ≠ i` and `V j` is nontrivial, then the
canonical `i`-th summand `W ⊆ PiLp ⊤ V` is a proper (`W ≠ ⊤`), `1`-complemented subspace
linearly isometric to `V i`. -/
theorem exists_isOneComplemented_proper_summand_piLp_top {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (i : ι) {j : ι} (hij : j ≠ i) [Nontrivial (V j)] :
    ∃ W : Submodule ℝ (PiLp ⊤ V),
      W ≠ ⊤ ∧ W.IsOneComplemented ∧ Nonempty (W ≃ₗᵢ[ℝ] V i) := by
  classical
  have : Nonempty ι := ⟨i⟩
  let T_lin : V i →ₗ[ℝ] PiLp ⊤ V :=
    (WithLp.linearEquiv ⊤ ℝ (∀ k, V k)).symm.toLinearMap.comp (LinearMap.single ℝ V i)
  have hT_eval : ∀ v : V i, ∀ k : ι, T_lin v k = Pi.single i v k := fun _ _ ↦ rfl
  have hT_norm : ∀ v : V i, ‖T_lin v‖ = ‖v‖ := by
    intro v
    refine le_antisymm ?_ ?_
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun k ↦ ?_
      rw [hT_eval]
      by_cases hki : k = i
      · subst hki
        simp
      · simp [Pi.single_eq_of_ne hki]
    · calc ‖v‖ = ‖(T_lin v) i‖ := by rw [hT_eval, Pi.single_eq_same]
        _ ≤ ‖T_lin v‖ := PiLp.norm_apply_le (T_lin v) i
  let T : V i →ₗᵢ[ℝ] PiLp ⊤ V :=
    { toLinearMap := T_lin
      norm_map' := hT_norm }
  let W : Submodule ℝ (PiLp ⊤ V) := LinearMap.range T.toLinearMap
  have hW_ne_top : W ≠ ⊤ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : V j)
    let z : PiLp ⊤ V := PiLp.single ⊤ j y
    intro htop
    have hzW : z ∈ W := htop ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hzW
    have hzj := congrArg (fun u : PiLp ⊤ V ↦ u j) hv
    change Pi.single i v j = Pi.single j y j at hzj
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_same] at hzj
    exact hy hzj.symm
  have hW_1comp : W.IsOneComplemented := by
    let π : PiLp ⊤ V →L[ℝ] V i := PiLp.proj ⊤ V i
    let e : V i ≃ₗᵢ[ℝ] W := T.equivRange
    let P : PiLp ⊤ V →L[ℝ] W := e.toLinearIsometry.toContinuousLinearMap.comp π
    refine Submodule.isOneComplemented_iff.2 ⟨P, fun y ↦ ?_, ?_⟩
    · obtain ⟨v, hv⟩ := y.property
      have hπy : π (y : PiLp ⊤ V) = v := by
        change (y : PiLp ⊤ V) i = v
        rw [← hv]
        exact Pi.single_eq_same i v
      have hev : e v = y := Subtype.ext hv
      change e (π (y : PiLp ⊤ V)) = y
      rw [hπy, hev]
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [one_mul]
      calc ‖P z‖ = ‖e (π z)‖ := rfl
        _ = ‖z i‖ := e.norm_map _
        _ ≤ ‖z‖ := PiLp.norm_apply_le z i
  exact ⟨W, hW_ne_top, hW_1comp, ⟨T.equivRange.symm⟩⟩

end PiLpTopSummands

section CodimTransfer

/-- **Gleit–Lazar–Kobos codimension-`k` shadiness transfer.** Given finitely many
finite-dimensional real normed spaces `V i` (`i : ι`) each having `finrank ℝ (V i) ≥ k + 2` and
shady in codimension `k`, there exists a uniform constant `c > 1` (depending only on `k`, `ι`, `V`)
such that every finite-dimensional space `X` with `finrank ℝ X ≥ k + 2` in which every nonzero
vector lies in a `1`-complemented isometric copy of some `V i` is `c`-shady in codimension `k`. -/
theorem exists_isShadyInCodim_of_forall_isOneComplemented_isometry
    (k : ℕ) (hk : 1 ≤ k) {ι : Type*} [Finite ι] (V : ι → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (hdimV : ∀ i, k + 2 ≤ Module.finrank ℝ (V i))
    (hshadyV : ∀ i, ∃ c > 1, IsShadyInCodim c k (V i)) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
        k + 2 ≤ Module.finrank ℝ X →
          (∀ x : X, x ≠ 0 → ∃ (i : ι) (W : Submodule ℝ X),
            x ∈ W ∧ W.IsOneComplemented ∧ Nonempty (W ≃ₗᵢ[ℝ] V i)) →
          IsShadyInCodim c k X := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι_empty | hι_ne
  · refine ⟨2, one_lt_two, fun {X} _ _ _ hdimX hcover ↦ ?_⟩
    exfalso
    have hnt : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨i, -⟩ := hcover x hx
    exact hι_empty.false i
  · have hrig_all : ∀ i : ι, ∃ δ > 0, ∀ T : V i →L[ℝ] V i,
        (Module.finrank ℝ (V i) : ℤ) - k ≤ Module.finrank ℝ (LinearMap.ker (T - 1).toLinearMap) →
        1 ≤ ‖T - 1‖ → 1 + δ ≤ ‖T‖ := by
      intro i
      obtain ⟨cᵢ, hcᵢ, hshadyᵢ⟩ := hshadyV i
      exact exists_one_add_lt_norm_of_isShadyInCodim hk hcᵢ hshadyᵢ
    choose δ hδ_pos hδ_rig using hrig_all
    let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ_min_pos : 0 < δ_min := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hδ_pos i
    refine ⟨1 + δ_min, lt_add_of_pos_right 1 hδ_min_pos,
      fun {X} _ _ _ hdimX hcover Y hlo hhi P hP ↦ ?_⟩
    let P_op : X →L[ℝ] X := Y.subtypeL.comp P
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker P_op.toLinearMap) := by
      have hrng_le : Module.finrank ℝ (LinearMap.range P_op.toLinearMap) ≤ Module.finrank ℝ Y := by
        have hle : LinearMap.range P_op.toLinearMap ≤ Y := by
          rintro _ ⟨z, rfl⟩
          exact (P z).property
        exact Submodule.finrank_mono hle
      have hrk := LinearMap.finrank_range_add_finrank_ker P_op.toLinearMap
      omega
    have hker_nt : Nontrivial (LinearMap.ker P_op.toLinearMap) :=
      Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := exists_ne (0 : LinearMap.ker P_op.toLinearMap)
    have hx0 : x ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
    have hPx0 : P_op x = 0 := hx_ker
    obtain ⟨i, W, hxW, hW_1comp, ⟨U_W⟩⟩ := hcover x hx0
    let U : V i ≃ₗᵢ[ℝ] W := U_W.symm
    obtain ⟨Q, hQ, hQnorm⟩ := Submodule.isOneComplemented_iff.1 hW_1comp
    let T : V i →L[ℝ] V i :=
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        (Q.comp (P_op.comp (W.subtypeL.comp U.toLinearIsometry.toContinuousLinearMap)))
    have hT_le_P : ‖T‖ ≤ ‖P‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun v ↦ ?_
      calc ‖T v‖ = ‖U.symm (Q (P_op ((U v : W) : X)))‖ := rfl
        _ = ‖Q (P_op ((U v : W) : X))‖ := U.symm.norm_map _
        _ ≤ ‖Q‖ * ‖P_op ((U v : W) : X)‖ := Q.le_opNorm _
        _ ≤ 1 * ‖P ((U v : W) : X)‖ := by
            gcongr
            exact rfl.le
        _ = ‖P ((U v : W) : X)‖ := one_mul _
        _ ≤ ‖P‖ * ‖((U v : W) : X)‖ := P.le_opNorm _
        _ = ‖P‖ * ‖v‖ := by
            congr 1
            exact U.norm_map v
    have hT_diff : 1 ≤ ‖T - 1‖ := by
      let w : V i := U.symm ⟨x, hxW⟩
      have hw_ne : w ≠ 0 := by
        intro h0
        apply hx0
        have h1 : U w = ⟨x, hxW⟩ := U.apply_symm_apply ⟨x, hxW⟩
        rw [h0, map_zero] at h1
        exact congrArg Subtype.val h1.symm
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
      have hTw : T w = 0 := by
        have hUw : ((U w : W) : X) = x := congrArg Subtype.val (U.apply_symm_apply ⟨x, hxW⟩)
        change U.symm (Q (P_op ((U w : W) : X))) = 0
        rw [hUw, hPx0, map_zero, map_zero]
      have hdiff_w : ‖(T - 1) w‖ = ‖w‖ := by
        rw [sub_apply, one_apply_eq_self, hTw, zero_sub, norm_neg]
      have hle : ‖w‖ ≤ ‖T - 1‖ * ‖w‖ := by
        calc ‖w‖ = ‖(T - 1) w‖ := hdiff_w.symm
          _ ≤ ‖T - 1‖ * ‖w‖ := (T - 1).le_opNorm w
      exact (le_mul_iff_one_le_left hw_pos).1 hle
    have hT_ker : (Module.finrank ℝ (V i) : ℤ) - k ≤
        Module.finrank ℝ (LinearMap.ker (T - 1).toLinearMap) := by
      let Z : Submodule ℝ (V i) := (Y.submoduleOf W).map U.symm.toLinearEquiv.toLinearMap
      have hZ_le : Z ≤ LinearMap.ker (T - 1).toLinearMap := by
        rintro _ ⟨y, hy, rfl⟩
        rw [LinearMap.mem_ker]
        change (T - 1) (U.symm y) = 0
        rw [sub_apply, one_apply_eq_self, sub_eq_zero]
        have hyY : (y : X) ∈ Y := hy
        have hPy : P_op (y : X) = (y : X) := by
          change (P (y : X) : X) = (y : X)
          exact congrArg Subtype.val (hP ⟨y, hyY⟩)
        change U.symm (Q (P_op ((U (U.symm y) : W) : X))) = U.symm y
        rw [U.apply_symm_apply, hPy, hQ y]
      have hZ_dim : Module.finrank ℝ Z = Module.finrank ℝ (Y ⊓ W : Submodule ℝ X) := by
        have h1 : Module.finrank ℝ Z = Module.finrank ℝ (Y.submoduleOf W) :=
          (U.symm.toLinearEquiv.submoduleMap (Y.submoduleOf W)).finrank_eq.symm
        have hmap : (Y.submoduleOf W).map W.subtype = Y ⊓ W := by
          rw [Submodule.submoduleOf, Submodule.map_comap_eq, W.range_subtype, inf_comm]
        have h2 : Module.finrank ℝ (Y.submoduleOf W) =
            Module.finrank ℝ (Y ⊓ W : Submodule ℝ X) := by
          rw [← hmap]
          exact (Submodule.equivMapOfInjective W.subtype W.subtype_injective
            (Y.submoduleOf W)).finrank_eq
        exact h1.trans h2
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Y W
      have hsup_le : Module.finrank ℝ (Y ⊔ W : Submodule ℝ X) ≤ Module.finrank ℝ X :=
        Submodule.finrank_le _
      have hW_dim : Module.finrank ℝ W = Module.finrank ℝ (V i) := U.toLinearEquiv.finrank_eq.symm
      have hker_ge := Submodule.finrank_mono hZ_le
      have hVi_ge := hdimV i
      omega
    have hT_ge : 1 + δ i ≤ ‖T‖ := hδ_rig i T hT_ker hT_diff
    have hδ_le : δ_min ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    linarith

/-- Version of `PaperLib.NormedSpace.exists_isShadyInCodim_of_forall_isOneComplemented_isometry`
phrased using `W.relativeProjectionConstant = 1`. -/
theorem exists_isShadyInCodim_of_forall_relativeProjectionConstant_eq_one_isometry
    (k : ℕ) (hk : 1 ≤ k) {ι : Type*} [Finite ι] (V : ι → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (hdimV : ∀ i, k + 2 ≤ Module.finrank ℝ (V i))
    (hshadyV : ∀ i, ∃ c > 1, IsShadyInCodim c k (V i)) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
        k + 2 ≤ Module.finrank ℝ X →
          (∀ x : X, x ≠ 0 → ∃ (i : ι) (W : Submodule ℝ X),
            x ∈ W ∧ W.relativeProjectionConstant = 1 ∧ Nonempty (W ≃ₗᵢ[ℝ] V i)) →
          IsShadyInCodim c k X := by
  obtain ⟨c, hc, htransfer⟩ :=
    exists_isShadyInCodim_of_forall_isOneComplemented_isometry k hk V hdimV hshadyV
  refine ⟨c, hc, fun hdimX hcover ↦ htransfer hdimX fun x hx ↦ ?_⟩
  obtain ⟨i, W, hxW, hW_rpc, hW_iso⟩ := hcover x hx
  have hW_nt : Nontrivial W := ⟨⟨0, ⟨x, hxW⟩, fun h0 ↦ hx (congrArg Subtype.val h0.symm)⟩⟩
  exact ⟨i, W, hxW, (Submodule.isOneComplemented_iff_relativeProjectionConstant_eq_one W).2 hW_rpc,
    hW_iso⟩

end CodimTransfer

section Witnesses

/-- **Negative dimension-threshold witness.** `Fin 2 → ℝ` is never `c`-shady in codimension `k`
for any `c > 1` and `k ≥ 1`, illustrating sharpness of `k + 2 ≤ finrank ℝ X`. -/
theorem not_isShadyInCodim_fin_two {c : ℝ} (hc : 1 < c) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsShadyInCodim c k (Fin 2 → ℝ) := by
  refine not_isShadyInCodim_of_one_le_finrank_le_succ hk hc ?_ ?_ <;>
    simp ; omega

/-- **Negative codimension-`1` shadiness witness in dimension `3`.** `Fin 3 → ℝ` satisfies
`1 + 2 ≤ finrank ℝ (Fin 3 → ℝ)` yet fails `IsShadyInCodim c 1 (Fin 3 → ℝ)` for every `c > 1`,
since the coordinate hyperplane `{x | x 2 = 0}` is `1`-complemented. -/
theorem not_isShadyInCodim_fin_three {c : ℝ} (hc : 1 < c) :
    ¬ IsShadyInCodim c 1 (Fin 3 → ℝ) := by
  intro hshady
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (2 : Fin 3)
  let M : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker φ
  have hmem (x : Fin 3 → ℝ) : x ∈ M ↔ x 2 = 0 := Iff.rfl
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    exact ⟨![0, 0, r], rfl⟩
  have hdim_amb : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  have hdim_M : Module.finrank ℝ M = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, hdim_amb] at hrk
    change 1 + Module.finrank ℝ M = 3 at hrk
    omega
  let P_lin : (Fin 3 → ℝ) →ₗ[ℝ] M :=
    { toFun := fun x ↦ ⟨![x 0, x 1, 0], by rw [hmem]; rfl⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp)
      map_smul' := fun r x ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> simp) }
  let P : (Fin 3 → ℝ) →L[ℝ] M :=
    P_lin.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      change ‖![x 0, x 1, 0]‖ ≤ ‖x‖
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      fin_cases i
      · exact norm_le_pi_norm x 0
      · exact norm_le_pi_norm x 1
      · simp
  have hM_1comp : M.IsOneComplemented := by
    refine Submodule.isOneComplemented_iff.2 ⟨P, fun y ↦ Subtype.ext ?_, ?_⟩
    · ext i
      fin_cases i
      · rfl
      · rfl
      · exact ((hmem (y : Fin 3 → ℝ)).1 y.property).symm
    · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact hshady.not_isOneComplemented hc M (by omega) (by omega) hM_1comp

/-- **Proper `1`-complemented isometric summand witness.** In
`Fin 2 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)` (equipped with the `ℓ_∞` product norm), there exists a proper
`1`-complemented subspace `W ≠ ⊤` of dimension `3 < 6` with relative projection constant `1` that
is linearly isometric to `PiLp 1 (fun _ : Fin 3 ↦ ℝ)`. -/
theorem exists_isOneComplemented_proper_summand_piLp_top_fin_two :
    ∃ W : Submodule ℝ (Fin 2 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
      W ≠ ⊤ ∧ W.IsOneComplemented ∧ W.relativeProjectionConstant = 1 ∧
      Module.finrank ℝ W = 3 ∧
      Nonempty (W ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := by
  let V : Fin 2 → Type := fun _ ↦ PiLp 1 (fun _ : Fin 3 ↦ ℝ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨W₀, hW₀_top, hW₀_1c, ⟨e₀⟩⟩ :=
    exists_isOneComplemented_proper_summand_piLp_top V (0 : Fin 2) h10
  let U : PiLp ⊤ V ≃ₗᵢ[ℝ] (Fin 2 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := PiLp.equivₗᵢ V
  let W : Submodule ℝ (Fin 2 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
    W₀.map U.toLinearEquiv.toLinearMap
  have hW_top : W ≠ ⊤ := by
    intro htop
    apply hW₀_top
    ext x
    constructor
    · intro _
      exact Submodule.mem_top
    · intro _
      have hxW : U x ∈ W := htop ▸ Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hxW
      rwa [← U.injective hyx]
  have hW_1c : W.IsOneComplemented :=
    (LinearIsometryEquiv.isOneComplemented_map_iff W₀ U).2 hW₀_1c
  let eW₀ : W₀ ≃ₗᵢ[ℝ] W :=
    { toLinearEquiv := U.toLinearEquiv.submoduleMap W₀
      norm_map' := fun y ↦ U.norm_map y }
  let e : W ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ) := eW₀.symm.trans e₀
  have hdim_V : Module.finrank ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) = 3 := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin 3 → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have hdim_W : Module.finrank ℝ W = 3 := by
    rw [e.toLinearEquiv.finrank_eq, hdim_V]
  have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact ⟨W, hW_top, hW_1c,
    Submodule.IsOneComplemented.relativeProjectionConstant_eq_one hW_1c, hdim_W, ⟨e⟩⟩

end Witnesses

end NormedSpace

end PaperLib
