module

public import PaperLib.Analysis.BanachLocalTheory.MaximalProjection
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Maximal Projection Constants over `ℝ` and `ℂ` (`RCLike`)

This module generalizes the finite-dimensional `ℓ_∞(ℕ, 𝕜)` representation, cross-universe
isometric invariance, and monotone approximation theory of maximal relative and absolute
projection constants from `ℝ` to any scalar field `𝕜` with `[RCLike 𝕜]` (covering both `ℝ` and
`ℂ`), proved entirely under standard Lean axioms.

## Main declarations

- `NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_nat_top_of_rclike`,
  `LinearIsometryEquiv.projectionConstant_eq_of_finiteDimensional_rclike`: exact identification
  `λ_𝕜(E) = λ_𝕜(T(E), ℓ_∞(ℕ, 𝕜))` for every linear isometry `T : E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞`
  across arbitrary universes, and cross-universe isometric invariance of
  `NormedSpace.projectionConstant 𝕜` for finite-dimensional normed `𝕜`-vector spaces.
- `NormedSpace.maxRelProjConstOf`, `NormedSpace.maxRelProjConstOf_def`,
  `NormedSpace.maxProjConstOf`, `NormedSpace.maxProjConstOf_def`,
  `NormedSpace.maxProjConstOf_eq_sSup_of_one_le`: maximal relative projection constant
  `λ_𝕜(r, n)` over `r`-dimensional subspaces of `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` and maximal absolute
  projection constant `λ_𝕜(r)` over `r`-dimensional finite-dimensional normed `𝕜`-vector spaces.
- `NormedSpace.maxRelProjConstOf_real`, `NormedSpace.maxProjConstOf_real`: exact identification
  of the `𝕜 = ℝ` specialization with `NormedSpace.maxRelProjConst` and `NormedSpace.maxProjConst`.
- `Submodule.relativeProjectionConstant_toReal_le_maxRelProjConstOf`,
  `NormedSpace.projectionConstant_toReal_le_maxProjConstOf`,
  `NormedSpace.projectionConstant_toReal_le_maxProjConstOf_of_one_le`,
  `NormedSpace.maxRelProjConstOf_le_maxProjConstOf`, `NormedSpace.maxRelProjConstOf_mono`,
  `NormedSpace.isLUB_maxRelProjConstOf`, `NormedSpace.iSup_maxRelProjConstOf_eq_maxProjConstOf`:
  domination, monotonicity in the ambient dimension `n`, and the stabilization limit identity
  `⨆ n ≥ r, λ_𝕜(r, n) = λ_𝕜(r)`.
- `NormedSpace.maxProjConstOf_le_sqrt`, `NormedSpace.maxRelProjConstOf_self`,
  `NormedSpace.one_le_maxRelProjConstOf`, `NormedSpace.one_le_maxProjConstOf`,
  `NormedSpace.maxRelProjConstOf_one`, `NormedSpace.maxProjConstOf_one`:
  Kadec–Snobar upper bound `λ_𝕜(r) ≤ √r`, unit lower bounds, and exact evaluations
  `λ_𝕜(r, r) = 1`, `λ_𝕜(1, n) = 1`, `λ_𝕜(1) = 1`.
- `NormedSpace.maxRelProjConstOf_complex_one_two`,
  `NormedSpace.exists_subspace_piLp_top_fin_three_four_thirds_le`,
  `NormedSpace.four_thirds_le_maxRelProjConstOf_two_three`,
  `NormedSpace.one_lt_maxRelProjConstOf_complex_two_three`,
  `NormedSpace.one_lt_maxProjConstOf_complex_two`: concrete complex and general `RCLike`
  witnesses including `λ_ℂ(1, 2) = 1` and `4 / 3 ≤ λ_𝕜(2, 3) ≤ λ_𝕜(2)` (hence `1 < λ_ℂ(2, 3)`
  and `1 < λ_ℂ(2)`).

## References

* Beata Deregowska, Barbara Lewandowska, *From Sidelnikov-Welch bounds to projection constants*,
  arXiv:2609.29422 (2026) (source licensed under CC BY 4.0).
-/

public section

open Module Set
open scoped ENNReal NNReal

universe u v w

/-! ### Universal `ℓ_∞(ℕ, 𝕜)` representation and cross-universe isometric invariance -/

namespace NormedSpace

private theorem exists_linearIsometryEquiv_lp_nat_top_universe {𝕜 : Type u} [RCLike 𝕜] :
    ∃ (X : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X),
      Nonempty (lp (fun _ : ℕ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] X) := by
  let A := lp (fun _ : ℕ ↦ 𝕜) ∞
  let φ : A → (ℕ → ℝ × ℝ) := fun f n ↦ (RCLike.re (f n), RCLike.im (f n))
  have hφ : Function.Injective φ := by
    intro f g hfg
    refine lp.ext (funext fun n ↦ RCLike.ext ?_ ?_)
    · exact congrArg (fun h : ℕ → ℝ × ℝ ↦ (h n).1) hfg
    · exact congrArg (fun h : ℕ → ℝ × ℝ ↦ (h n).2) hfg
  let X : Type v := ULift.{v} (Set.range φ)
  let e : A ≃ X := (Equiv.ofInjective φ hφ).trans Equiv.ulift.symm
  let zeroX : Zero X := ⟨e 0⟩
  let addX : Add X := ⟨fun x y ↦ e (e.symm x + e.symm y)⟩
  let negX : Neg X := ⟨fun x ↦ e (-e.symm x)⟩
  let subX : Sub X := ⟨fun x y ↦ e (e.symm x - e.symm y)⟩
  let nsmulX : SMul ℕ X := ⟨fun n x ↦ e (n • e.symm x)⟩
  let zsmulX : SMul ℤ X := ⟨fun n x ↦ e (n • e.symm x)⟩
  let grpX : AddCommGroup X :=
    e.symm.injective.addCommGroup e.symm
      (by change e.symm (e 0) = 0; exact e.symm_apply_apply 0)
      (fun x y ↦ by change e.symm (e (e.symm x + e.symm y)) = _; exact e.symm_apply_apply _)
      (fun x ↦ by change e.symm (e (-e.symm x)) = _; exact e.symm_apply_apply _)
      (fun x y ↦ by change e.symm (e (e.symm x - e.symm y)) = _; exact e.symm_apply_apply _)
      (fun x n ↦ by change e.symm (e (n • e.symm x)) = _; exact e.symm_apply_apply _)
      (fun x n ↦ by change e.symm (e (n • e.symm x)) = _; exact e.symm_apply_apply _)
  let eAdd : X →+ A :=
    { toFun := e.symm
      map_zero' := by change e.symm (e 0) = 0; exact e.symm_apply_apply 0
      map_add' := fun x y ↦ by
        change e.symm (e (e.symm x + e.symm y)) = _
        exact e.symm_apply_apply _ }
  let nagX : NormedAddCommGroup X := NormedAddCommGroup.induced X A eAdd e.symm.injective
  let smulX : SMul 𝕜 X := ⟨fun c x ↦ e (c • e.symm x)⟩
  let modX : Module 𝕜 X :=
    e.symm.injective.module 𝕜 eAdd fun c x ↦ by
      change e.symm (e (c • e.symm x)) = _
      exact e.symm_apply_apply _
  let nsX : NormedSpace 𝕜 X :=
    { norm_smul_le := fun c x ↦ by
        change ‖e.symm (e (c • e.symm x))‖ ≤ ‖c‖ * ‖e.symm x‖
        rw [e.symm_apply_apply]
        exact norm_smul_le c (e.symm x) }
  let U : A ≃ₗᵢ[𝕜] X :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := fun x y ↦ by
        change e (x + y) = e (e.symm (e x) + e.symm (e y))
        simp
      map_smul' := fun c x ↦ by
        change e (c • x) = e (c • e.symm (e x))
        simp
      norm_map' := fun x ↦ by
        change ‖e.symm (e x)‖ = ‖x‖
        simp }
  exact ⟨X, nagX, nsX, ⟨U⟩⟩

/-- **Canonical `ℓ_∞(ℕ, 𝕜)` representation of the absolute projection constant.** For every
scalar field `𝕜` with `[RCLike 𝕜]`, every normed `𝕜`-vector space `E : Type v`, and every linear
isometry `T : E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞`, the absolute projection constant
`projectionConstant 𝕜 E` equals `(LinearMap.range T.toLinearMap).relativeProjectionConstant`. -/
theorem projectionConstant_eq_relativeProjectionConstant_lp_nat_top_of_rclike
    {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) :
    projectionConstant 𝕜 E = (LinearMap.range T.toLinearMap).relativeProjectionConstant := by
  let M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.range T.toLinearMap
  have hle : projectionConstant 𝕜 E ≤ M.relativeProjectionConstant := by
    rw [projectionConstant_le_iff]
    intro X _ _ j
    let Mj : Submodule 𝕜 X := LinearMap.range j.toLinearMap
    let eT : E ≃ₗᵢ[𝕜] M := T.equivRange
    let ej : E ≃ₗᵢ[𝕜] Mj := j.equivRange
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro R hR
    let Φ : Mj →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
      T.toContinuousLinearMap.comp ej.symm.toLinearIsometry.toContinuousLinearMap
    obtain ⟨Φ', hΦ'_ext, hΦ'_norm⟩ := Mj.exists_extension_lp_top Φ
    have hΦ_le : ‖Φ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [one_mul]
      change ‖T (ej.symm z)‖ ≤ ‖z‖
      rw [T.norm_map, ej.symm.norm_map]
    let P : X →L[𝕜] Mj :=
      ej.toLinearIsometry.toContinuousLinearMap.comp
        (eT.symm.toLinearIsometry.toContinuousLinearMap.comp (R.comp Φ'))
    have hP : ∀ z : Mj, P z = z := by
      intro z
      obtain ⟨e, he⟩ := ej.surjective z
      rw [← he]
      apply Subtype.ext
      change j (eT.symm (R (Φ' (ej e)))) = j e
      have hΦ'_e : Φ' (ej e) = T e := by
        rw [hΦ'_ext (ej e)]
        change T (ej.symm (ej e)) = T e
        rw [ej.symm_apply_apply]
      have hRe : R (T e) = eT e := hR (eT e)
      rw [hΦ'_e, hRe, eT.symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun x ↦ ?_
    calc ‖P x‖ = ‖ej (eT.symm (R (Φ' x)))‖ := rfl
      _ = ‖R (Φ' x)‖ := by rw [ej.norm_map, eT.symm.norm_map]
      _ ≤ ‖R‖ * ‖Φ' x‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖Φ'‖ * ‖x‖) := by gcongr; exact Φ'.le_opNorm x
      _ ≤ ‖R‖ * (1 * ‖x‖) := by gcongr; exact hΦ'_norm.le.trans hΦ_le
      _ = ‖R‖ * ‖x‖ := by rw [one_mul]
  have hge : M.relativeProjectionConstant ≤ projectionConstant 𝕜 E := by
    obtain ⟨X, _, _, ⟨U⟩⟩ := exists_linearIsometryEquiv_lp_nat_top_universe.{u, v} (𝕜 := 𝕜)
    let j : E →ₗᵢ[𝕜] X := U.toLinearIsometry.comp T
    have hrange : LinearMap.range j.toLinearMap = M.map U.toLinearEquiv.toLinearMap := by
      ext x
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, Submodule.mem_map,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, M]
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨T e, ⟨e, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
        exact ⟨e, rfl⟩
    calc M.relativeProjectionConstant
        = (M.map U.toLinearEquiv.toLinearMap).relativeProjectionConstant :=
          (Submodule.relativeProjectionConstant_map_linearIsometryEquiv M U).symm
      _ = (LinearMap.range j.toLinearMap).relativeProjectionConstant := by rw [hrange]
      _ ≤ projectionConstant 𝕜 E := relativeProjectionConstant_range_le_projectionConstant j
  exact le_antisymm hle hge

end NormedSpace

namespace LinearIsometryEquiv

/-- **Cross-universe isometric invariance of the absolute projection constant over `RCLike 𝕜`.**
Any linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` between normed `𝕜`-vector spaces with
`FiniteDimensional 𝕜 E` preserves `NormedSpace.projectionConstant 𝕜` across arbitrary universes
`v` and `w`. -/
theorem projectionConstant_eq_of_finiteDimensional_rclike {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.projectionConstant 𝕜 E = NormedSpace.projectionConstant 𝕜 F := by
  have : FiniteDimensional 𝕜 F := U.toLinearEquiv.finiteDimensional
  obtain ⟨T⟩ := FiniteDimensional.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) (E := F)
  have hrange : LinearMap.range (T.comp U.toLinearIsometry).toLinearMap =
      LinearMap.range T.toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨fun ⟨e, he⟩ ↦ ⟨U e, he⟩, fun ⟨f, hf⟩ ↦ ⟨U.symm f, by simpa using hf⟩⟩
  rw [NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_nat_top_of_rclike
      (T.comp U.toLinearIsometry),
    NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_nat_top_of_rclike T, hrange]

end LinearIsometryEquiv

/-! ### Maximal relative and absolute projection constants over `RCLike 𝕜` -/

namespace NormedSpace

/-- The **maximal relative projection constant** `λ_𝕜(r, n)` of `r`-dimensional subspaces of the
`n`-dimensional `ℓ_∞` space `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` over `𝕜` with `[RCLike 𝕜]`. -/
noncomputable def maxRelProjConstOf (𝕜 : Type u) [RCLike 𝕜] (r n : ℕ) : ℝ :=
  sSup ((fun Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) ↦
    Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank 𝕜 Y = r})

/-- Defining formula for `NormedSpace.maxRelProjConstOf`. -/
theorem maxRelProjConstOf_def (𝕜 : Type u) [RCLike 𝕜] (r n : ℕ) :
    maxRelProjConstOf 𝕜 r n =
      sSup ((fun Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) ↦
        Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank 𝕜 Y = r}) :=
  (rfl)

/-- The **maximal absolute projection constant** `λ_𝕜(r)` over all `r`-dimensional
finite-dimensional normed `𝕜`-vector spaces `E : Type u`. -/
noncomputable def maxProjConstOf (𝕜 : Type u) [RCLike 𝕜] (r : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E)
    (_ : FiniteDimensional 𝕜 E), Module.finrank 𝕜 E = r ∧ c = (projectionConstant 𝕜 E).toReal}

/-- Defining formula for `NormedSpace.maxProjConstOf`. -/
theorem maxProjConstOf_def (𝕜 : Type u) [RCLike 𝕜] (r : ℕ) :
    maxProjConstOf 𝕜 r =
      sSup {c : ℝ | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E)
        (_ : FiniteDimensional 𝕜 E),
        Module.finrank 𝕜 E = r ∧ c = (projectionConstant 𝕜 E).toReal} :=
  (rfl)

/-- When `1 ≤ r`, `Module.finrank 𝕜 E = r` implies `FiniteDimensional 𝕜 E`, so
`maxProjConstOf 𝕜 r` coincides with the supremum taken without an explicit `FiniteDimensional`
binder. -/
theorem maxProjConstOf_eq_sSup_of_one_le (𝕜 : Type u) [RCLike 𝕜] {r : ℕ} (hr : 1 ≤ r) :
    maxProjConstOf 𝕜 r =
      sSup {c : ℝ | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
        Module.finrank 𝕜 E = r ∧ c = (projectionConstant 𝕜 E).toReal} := by
  rw [maxProjConstOf_def]
  congr 1
  ext c
  constructor
  · rintro ⟨E, _, _, _, hdim, hc⟩
    exact ⟨E, inferInstance, inferInstance, hdim, hc⟩
  · rintro ⟨E, _, _, hdim, hc⟩
    have hfin : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (hr.trans_eq hdim.symm)
    exact ⟨E, inferInstance, inferInstance, hfin, hdim, hc⟩

/-- Bridge lemma: over `ℝ`, `maxRelProjConstOf ℝ r n` coincides with `maxRelProjConst r n`. -/
theorem maxRelProjConstOf_real (r n : ℕ) :
    maxRelProjConstOf ℝ r n = maxRelProjConst r n := by
  rw [maxRelProjConstOf_def, maxRelProjConst_def]

/-- Bridge lemma: over `ℝ`, `maxProjConstOf ℝ r` coincides with `maxProjConst r`. -/
theorem maxProjConstOf_real (r : ℕ) :
    maxProjConstOf ℝ r = maxProjConst r := by
  rw [maxProjConstOf_def, maxProjConst_def]

private theorem exists_submodule_piLp_top_finrank_eq_of_rclike (𝕜 : Type u) [RCLike 𝕜]
    {r n : ℕ} (hrn : r ≤ n) :
    ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)), Module.finrank 𝕜 Y = r := by
  let b := PiLp.basisFun ∞ 𝕜 (Fin n)
  let v : Fin r → PiLp ∞ (fun _ : Fin n ↦ 𝕜) := fun i ↦ b (Fin.castLE hrn i)
  have hv : LinearIndependent 𝕜 v :=
    b.linearIndependent.comp (Fin.castLE hrn) (Fin.castLE_injective hrn)
  refine ⟨Submodule.span 𝕜 (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv, Fintype.card_fin]

private theorem bddAbove_relProjConstOf (𝕜 : Type u) [RCLike 𝕜] (r n : ℕ) :
    BddAbove ((fun Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) ↦
      Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank 𝕜 Y = r}) := by
  refine ⟨√r, ?_⟩
  rintro _ ⟨Y, (hY : Module.finrank 𝕜 Y = r), rfl⟩
  have hle : Y.relativeProjectionConstant ≤ ENNReal.ofReal √r := by
    simpa [hY] using Y.relativeProjectionConstant_le_sqrt_finrank
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle

private theorem bddAbove_projConstOf (𝕜 : Type u) [RCLike 𝕜] (r : ℕ) :
    BddAbove {c : ℝ | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E)
      (_ : FiniteDimensional 𝕜 E),
      Module.finrank 𝕜 E = r ∧ c = (projectionConstant 𝕜 E).toReal} := by
  refine ⟨√r, ?_⟩
  rintro c ⟨E, _, _, _, hE, rfl⟩
  have hle : projectionConstant 𝕜 E ≤ ENNReal.ofReal √r := by
    simpa [hE] using projectionConstant_le_sqrt_finrank (𝕜 := 𝕜) E
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle

private theorem nonempty_projConstOf (𝕜 : Type u) [RCLike 𝕜] (r : ℕ) :
    {c : ℝ | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E)
      (_ : FiniteDimensional 𝕜 E), Module.finrank 𝕜 E = r ∧
      c = (projectionConstant 𝕜 E).toReal}.Nonempty := by
  refine ⟨(projectionConstant 𝕜 (PiLp ∞ (fun _ : Fin r ↦ 𝕜))).toReal,
    PiLp ∞ (fun _ : Fin r ↦ 𝕜), inferInstance, inferInstance, inferInstance, ?_, rfl⟩
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ 𝕜 (Fin r → 𝕜)), Module.finrank_fin_fun]

end NormedSpace

namespace Submodule

/-- Every `r`-dimensional subspace `Y ⊆ PiLp ∞ (fun _ : Fin n ↦ 𝕜)` satisfies
`Y.relativeProjectionConstant.toReal ≤ NormedSpace.maxRelProjConstOf 𝕜 r n`. -/
theorem relativeProjectionConstant_toReal_le_maxRelProjConstOf {𝕜 : Type u} [RCLike 𝕜]
    {r n : ℕ} (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜))) (hY : Module.finrank 𝕜 Y = r) :
    Y.relativeProjectionConstant.toReal ≤ NormedSpace.maxRelProjConstOf 𝕜 r n := by
  rw [NormedSpace.maxRelProjConstOf_def]
  exact le_csSup (NormedSpace.bddAbove_relProjConstOf 𝕜 r n) ⟨Y, hY, rfl⟩

end Submodule

namespace NormedSpace

/-- Every finite-dimensional normed `𝕜`-vector space `E : Type v` of dimension `r` (in any
universe `v`) satisfies `(projectionConstant 𝕜 E).toReal ≤ maxProjConstOf 𝕜 r`. -/
theorem projectionConstant_toReal_le_maxProjConstOf {𝕜 : Type u} [RCLike 𝕜] {r : ℕ}
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (hE : Module.finrank 𝕜 E = r) :
    (projectionConstant 𝕜 E).toReal ≤ maxProjConstOf 𝕜 r := by
  obtain ⟨T⟩ := FiniteDimensional.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) (E := E)
  let E₀ : Type u := LinearMap.range T.toLinearMap
  let e : E ≃ₗᵢ[𝕜] E₀ := T.equivRange
  have hfin₀ : FiniteDimensional 𝕜 E₀ := e.toLinearEquiv.finiteDimensional
  have hdim₀ : Module.finrank 𝕜 E₀ = r := by
    rw [← hE]
    exact e.symm.toLinearEquiv.finrank_eq
  have heq : projectionConstant 𝕜 E = projectionConstant 𝕜 E₀ :=
    e.projectionConstant_eq_of_finiteDimensional_rclike
  rw [heq, maxProjConstOf_def]
  exact le_csSup (bddAbove_projConstOf 𝕜 r)
    ⟨E₀, inferInstance, inferInstance, hfin₀, hdim₀, rfl⟩

/-- When `1 ≤ r`, `(projectionConstant 𝕜 E).toReal ≤ maxProjConstOf 𝕜 r` holds for every normed
`𝕜`-vector space `E : Type v` with `Module.finrank 𝕜 E = r` without an explicit
`FiniteDimensional` assumption. -/
theorem projectionConstant_toReal_le_maxProjConstOf_of_one_le {𝕜 : Type u} [RCLike 𝕜]
    {r : ℕ} (hr : 1 ≤ r) {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Module.finrank 𝕜 E = r) :
    (projectionConstant 𝕜 E).toReal ≤ maxProjConstOf 𝕜 r :=
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (hr.trans_eq hE.symm)
  projectionConstant_toReal_le_maxProjConstOf hE

/-- For `r ≤ n`, the maximal relative projection constant over `𝕜` is bounded above by the
maximal absolute projection constant: `maxRelProjConstOf 𝕜 r n ≤ maxProjConstOf 𝕜 r`. -/
theorem maxRelProjConstOf_le_maxProjConstOf {𝕜 : Type u} [RCLike 𝕜] {r n : ℕ} (hrn : r ≤ n) :
    maxRelProjConstOf 𝕜 r n ≤ maxProjConstOf 𝕜 r := by
  obtain ⟨Y₀, hY₀⟩ := exists_submodule_piLp_top_finrank_eq_of_rclike 𝕜 hrn
  rw [maxRelProjConstOf_def]
  refine csSup_le ⟨Y₀.relativeProjectionConstant.toReal, Y₀, hY₀, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  have hle : Y.relativeProjectionConstant ≤ projectionConstant 𝕜 Y :=
    Y.relativeProjectionConstant_le_projectionConstant
  have hfin : projectionConstant 𝕜 Y ≠ ⊤ :=
    (projectionConstant_lt_top_of_finiteDimensional (𝕜 := 𝕜) Y).ne
  exact (ENNReal.toReal_mono hfin hle).trans (projectionConstant_toReal_le_maxProjConstOf hY)

/-- Monotonicity of `maxRelProjConstOf 𝕜 r n` in the ambient dimension `n`: if `r ≤ n` and
`n ≤ m`, then `maxRelProjConstOf 𝕜 r n ≤ maxRelProjConstOf 𝕜 r m`. -/
theorem maxRelProjConstOf_mono {𝕜 : Type u} [RCLike 𝕜] {r n m : ℕ} (hrn : r ≤ n) (hnm : n ≤ m) :
    maxRelProjConstOf 𝕜 r n ≤ maxRelProjConstOf 𝕜 r m := by
  obtain ⟨Y₀, hY₀⟩ := exists_submodule_piLp_top_finrank_eq_of_rclike 𝕜 hrn
  rw [maxRelProjConstOf_def]
  refine csSup_le ⟨Y₀.relativeProjectionConstant.toReal, Y₀, hY₀, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  let ι : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜) :=
    LinearIsometry.piLpExtendByZero ∞ 𝕜 𝕜 (Fin.castLEEmb hnm)
  let Y' : Submodule 𝕜 (PiLp ∞ (fun _ : Fin m ↦ 𝕜)) := Y.map ι.toLinearMap
  let eY : Y ≃ₗᵢ[𝕜] Y' :=
    { toLinearEquiv := Y.equivMapOfInjective ι.toLinearMap ι.injective
      norm_map' := fun y ↦ ι.norm_map y }
  have hdim' : Module.finrank 𝕜 Y' = r := by
    rw [← hY]
    exact eY.symm.toLinearEquiv.finrank_eq
  have hrel_le : Y.relativeProjectionConstant ≤ Y'.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro Q hQ
    let P : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y :=
      eY.symm.toLinearIsometry.toContinuousLinearMap.comp (Q.comp ι.toContinuousLinearMap)
    have hP : ∀ y : Y, P y = y := by
      intro y
      change eY.symm (Q (ι y)) = y
      have hQy : Q (eY y : PiLp ∞ (fun _ : Fin m ↦ 𝕜)) = eY y := hQ (eY y)
      have hιy : ι (y : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) = (eY y : PiLp ∞ (fun _ : Fin m ↦ 𝕜)) := rfl
      rw [hιy, hQy, eY.symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
    calc ‖P x‖ = ‖eY.symm (Q (ι x))‖ := rfl
      _ = ‖Q (ι x)‖ := eY.symm.norm_map _
      _ ≤ ‖Q‖ * ‖ι x‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖x‖ := by rw [ι.norm_map]
  have hfin' : Y'.relativeProjectionConstant ≠ ⊤ :=
    (Y'.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.toReal_mono hfin' hrel_le).trans
    (Y'.relativeProjectionConstant_toReal_le_maxRelProjConstOf hdim')

private theorem exists_fin_coord_truncation_distortion_of_rclike (𝕜 : Type u) [RCLike 𝕜]
    (r : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (T : E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ (n : ℕ) (πL : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)),
      r ≤ n ∧ ‖πL‖ ≤ 1 ∧
      (∀ x : E, ‖πL (T x)‖ ≤ ‖x‖) ∧
      (∀ x : E, (1 - δ) * ‖x‖ ≤ ‖πL (T x)‖) := by
  have hProp : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hK : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  let U : ℕ → Set E := fun k ↦ {y : E | 1 - δ < ‖T y k‖}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := by
    intro k
    have hcont : Continuous fun y : E ↦ ‖T y k‖ :=
      ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ k).comp T.toContinuousLinearMap).continuous.norm
    exact isOpen_lt continuous_const hcont
  have hU_cover : Metric.sphere (0 : E) 1 ⊆ ⋃ k : ℕ, U k := by
    intro y hy
    have hy_norm : ‖T y‖ = 1 := by
      rw [T.norm_map]
      exact mem_sphere_zero_iff_norm.1 hy
    have hlt : 1 - δ < ⨆ k : ℕ, ‖T y k‖ := by
      rw [← lp.norm_eq_ciSup, hy_norm]
      linarith
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
    exact mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU_open hU_cover
  let n : ℕ := max r (F.sup id + 1)
  have hrn : r ≤ n := le_max_left _ _
  let π : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
    { toFun := fun u ↦ WithLp.toLp ∞ (fun i : Fin n ↦ u i.val)
      map_add' := fun u v ↦ by ext i; rfl
      map_smul' := fun c u ↦ by ext i; rfl }
  have hπ_norm : ∀ u : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖π u‖ ≤ ‖u‖ := by
    intro u
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin n) with _ | _
    · simp [norm_nonneg u]
    · exact ciSup_le fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero u i.val
  let πL : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
    π.mkContinuous 1 fun u ↦ by simpa using hπ_norm u
  have hπL_norm : ‖πL‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hTn_upper : ∀ x : E, ‖πL (T x)‖ ≤ ‖x‖ := fun x ↦
    (hπ_norm (T x)).trans_eq (T.norm_map x)
  have hTn_lower : ∀ x : E, (1 - δ) * ‖x‖ ≤ ‖πL (T x)‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    let s : 𝕜 := (RCLike.ofReal ‖x‖⁻¹ : 𝕜)
    have hs_norm : ‖s‖ = ‖x‖⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hx_pos.le)]
    let y : E := s • x
    have hy_sphere : y ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, hs_norm, inv_mul_cancel₀ hx_pos.ne']
    have hy_mem := hF hy_sphere
    simp only [mem_iUnion, exists_prop] at hy_mem
    obtain ⟨k, hkF, hkU⟩ := hy_mem
    have hk_lt : k < n :=
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hkF)).trans_le (le_max_right _ _)
    have hk_le : 1 - δ < ‖πL (T y)‖ := by
      have h1 : 1 - δ < ‖T y k‖ := hkU
      have h2 : ‖T y k‖ = ‖πL (T y) ⟨k, hk_lt⟩‖ := rfl
      have h3 : ‖πL (T y) ⟨k, hk_lt⟩‖ ≤ ‖πL (T y)‖ := PiLp.norm_apply_le (πL (T y)) ⟨k, hk_lt⟩
      exact h1.trans_le (h2.symm ▸ h3)
    have hTn_y : ‖πL (T y)‖ = ‖x‖⁻¹ * ‖πL (T x)‖ := by
      change ‖πL (T (s • x))‖ = ‖x‖⁻¹ * ‖πL (T x)‖
      rw [T.map_smul, map_smul, norm_smul, hs_norm]
    rw [hTn_y, lt_inv_mul_iff₀ hx_pos, mul_comm] at hk_le
    exact hk_le.le
  exact ⟨n, πL, hrn, hπL_norm, hTn_upper, hTn_lower⟩

private theorem exists_submodule_piLp_top_projectionConstant_le_add_of_rclike
    (𝕜 : Type u) [RCLike 𝕜] {r : ℕ} (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (hE : Module.finrank 𝕜 E = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜))),
      r ≤ n ∧ Module.finrank 𝕜 Y = r ∧
      (projectionConstant 𝕜 E).toReal ≤ Y.relativeProjectionConstant.toReal + ε := by
  obtain ⟨T⟩ := FiniteDimensional.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) (E := E)
  have hpc_eq : projectionConstant 𝕜 E =
      (LinearMap.range T.toLinearMap).relativeProjectionConstant :=
    projectionConstant_eq_relativeProjectionConstant_lp_nat_top_of_rclike T
  set δ : ℝ := min (1 / 2) (ε / (2 * √r + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_one : δ < 1 := hδ_half.trans_lt (by norm_num)
  have hone_sub_pos : 0 < 1 - δ := sub_pos.2 hδ_lt_one
  obtain ⟨n, πL, hrn, hπL_norm, hTn_upper, hTn_lower⟩ :=
    exists_fin_coord_truncation_distortion_of_rclike 𝕜 r E T hδ_pos
  let Tn : E →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) := πL.comp T.toContinuousLinearMap
  have hTn_inj : Function.Injective Tn := by
    refine (injective_iff_map_eq_zero Tn).2 fun x hx ↦ norm_eq_zero.1 ?_
    have h1 := hTn_lower x
    change (1 - δ) * ‖x‖ ≤ ‖Tn x‖ at h1
    rw [hx, norm_zero] at h1
    nlinarith [norm_nonneg x]
  let Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) := LinearMap.range Tn.toLinearMap
  let e0 : E ≃ₗ[𝕜] Y := LinearEquiv.ofInjective Tn.toLinearMap hTn_inj
  have he0_norm : ∀ x : E, ‖e0 x‖ = ‖Tn x‖ := fun x ↦ rfl
  let e : E ≃L[𝕜] Y := e0.toContinuousLinearEquivOfBounds 1 (1 - δ)⁻¹
    (fun x ↦ by rw [he0_norm, one_mul]; exact hTn_upper x)
    (fun y ↦ by
      obtain ⟨x, rfl⟩ := e0.surjective y
      rw [e0.symm_apply_apply, he0_norm, le_inv_mul_iff₀ hone_sub_pos]
      exact hTn_lower x)
  have he_symm_norm : ‖(e.symm : Y →L[𝕜] E)‖ ≤ (1 - δ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hone_sub_pos.le) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := e0.surjective y
    change ‖e0.symm (e0 x)‖ ≤ (1 - δ)⁻¹ * ‖Tn x‖
    rw [e0.symm_apply_apply, le_inv_mul_iff₀ hone_sub_pos]
    exact hTn_lower x
  have hdimY : Module.finrank 𝕜 Y = r := by
    rw [← hE]
    exact e0.symm.finrank_eq
  have hpc_le : (LinearMap.range T.toLinearMap).relativeProjectionConstant ≤
      ENNReal.ofReal (1 - δ)⁻¹ * Y.relativeProjectionConstant := by
    have hprod_ne_zero : ENNReal.ofReal (1 - δ)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.2 (inv_pos.2 hone_sub_pos)).ne'
    have hprod_ne_top : ENNReal.ofReal (1 - δ)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hprod_ne_zero) (Or.inl hprod_ne_top),
      Submodule.le_relativeProjectionConstant_iff]
    intro Q hQ
    rw [ENNReal.div_le_iff_le_mul (Or.inl hprod_ne_zero) (Or.inl hprod_ne_top), mul_comm]
    let eT : E ≃ₗᵢ[𝕜] LinearMap.range T.toLinearMap := T.equivRange
    let P : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] LinearMap.range T.toLinearMap :=
      eT.toLinearIsometry.toContinuousLinearMap.comp
        ((e.symm : Y →L[𝕜] E).comp (Q.comp πL))
    have hP : ∀ z : LinearMap.range T.toLinearMap, P z = z := by
      rintro z
      obtain ⟨x, hx⟩ := eT.surjective z
      rw [← hx]
      apply Subtype.ext
      change T (e.symm (Q (πL (T x)))) = T x
      have hπTx : πL (T x) = (e x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) := rfl
      have hQe : Q (e x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) = e x := hQ (e x)
      rw [hπTx, hQe, e.symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 hone_sub_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    calc ‖P u‖ = ‖eT (e.symm (Q (πL u)))‖ := rfl
      _ = ‖e.symm (Q (πL u))‖ := eT.norm_map _
      _ ≤ ‖(e.symm : Y →L[𝕜] E)‖ * ‖Q (πL u)‖ := (e.symm : Y →L[𝕜] E).le_opNorm _
      _ ≤ (1 - δ)⁻¹ * (‖Q‖ * ‖πL u‖) := by
        gcongr
        exact Q.le_opNorm _
      _ ≤ (1 - δ)⁻¹ * (‖Q‖ * (1 * ‖u‖)) := by
        gcongr
        exact (πL.le_opNorm u).trans (mul_le_mul_of_nonneg_right hπL_norm (norm_nonneg u))
      _ = (1 - δ)⁻¹ * ‖Q‖ * ‖u‖ := by ring
  have hY_fin : Y.relativeProjectionConstant ≠ ⊤ :=
    (Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  have hY_le_sqrt : Y.relativeProjectionConstant.toReal ≤ √r := by
    have hle : Y.relativeProjectionConstant ≤ ENNReal.ofReal √r := by
      simpa [hdimY] using Y.relativeProjectionConstant_le_sqrt_finrank
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle
  have hpc_real : (projectionConstant 𝕜 E).toReal ≤
      (1 - δ)⁻¹ * Y.relativeProjectionConstant.toReal := by
    rw [hpc_eq]
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY_fin) hpc_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hone_sub_pos.le)] at htoReal
  have hgap : (1 - δ)⁻¹ * Y.relativeProjectionConstant.toReal ≤
      Y.relativeProjectionConstant.toReal + ε := by
    have h1 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp [hone_sub_pos.ne']; ring
    have h2 : δ / (1 - δ) ≤ 2 * δ := by
      rw [div_le_iff₀ hone_sub_pos]
      nlinarith [hδ_pos, hδ_half]
    have h3 : 2 * δ * √r ≤ ε := by
      have hle : δ ≤ ε / (2 * √r + 1) := min_le_right _ _
      calc 2 * δ * √r ≤ 2 * (ε / (2 * √r + 1)) * √r := by gcongr
        _ = ε * ((2 * √r) / (2 * √r + 1)) := by ring
        _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
        _ = ε := mul_one ε
    have hinv_ge : 1 ≤ (1 - δ)⁻¹ :=
      one_le_inv_iff₀.2 ⟨hone_sub_pos, sub_le_self 1 hδ_pos.le⟩
    have hY_nn : 0 ≤ Y.relativeProjectionConstant.toReal := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hY_le_sqrt (sub_nonneg.2 hinv_ge)]
  exact ⟨n, Y, hrn, hdimY, hpc_real.trans hgap⟩

/-- **Monotone limit characterization of `maxProjConstOf`.** For every `[RCLike 𝕜]` and `r ≥ 1`,
`maxProjConstOf 𝕜 r` is the least upper bound of `{maxRelProjConstOf 𝕜 r n | n ≥ r}`. -/
theorem isLUB_maxRelProjConstOf (𝕜 : Type u) [RCLike 𝕜] {r : ℕ} (hr : 1 ≤ r) :
    IsLUB ((fun n : {n : ℕ // r ≤ n} ↦ maxRelProjConstOf 𝕜 r n.val) '' Set.univ)
      (maxProjConstOf 𝕜 r) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨n, hn⟩, -, rfl⟩
    exact maxRelProjConstOf_le_maxProjConstOf hn
  · intro b hb
    rw [maxProjConstOf_eq_sSup_of_one_le 𝕜 hr]
    refine csSup_le ?_ ?_
    · obtain ⟨c, E, _, _, _, hdim, rfl⟩ := nonempty_projConstOf 𝕜 r
      exact ⟨_, E, inferInstance, inferInstance, hdim, rfl⟩
    · rintro _ ⟨E, _, _, hE, rfl⟩
      have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (hr.trans_eq hE.symm)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨n, Y, hrn, hdimY, hle⟩ :=
        exists_submodule_piLp_top_projectionConstant_le_add_of_rclike 𝕜 E hE (half_pos hε)
      have hY_le_b : Y.relativeProjectionConstant.toReal ≤ b :=
        (Y.relativeProjectionConstant_toReal_le_maxRelProjConstOf hdimY).trans
          (hb ⟨⟨n, hrn⟩, mem_univ _, rfl⟩)
      linarith

/-- For every `[RCLike 𝕜]` and `r ≥ 1`, `maxProjConstOf 𝕜 r` is the supremum of
`maxRelProjConstOf 𝕜 r n` over `n ≥ r`. -/
theorem iSup_maxRelProjConstOf_eq_maxProjConstOf (𝕜 : Type u) [RCLike 𝕜] {r : ℕ} (hr : 1 ≤ r) :
    (⨆ n : {n : ℕ // r ≤ n}, maxRelProjConstOf 𝕜 r n.val) = maxProjConstOf 𝕜 r := by
  have hLUB := isLUB_maxRelProjConstOf 𝕜 hr
  rw [Set.image_univ] at hLUB
  exact hLUB.iSup_eq

/-- **Kadec–Snobar universal bound on `maxProjConstOf`.** For every `[RCLike 𝕜]` and `r : ℕ`,
`maxProjConstOf 𝕜 r ≤ √r`. -/
theorem maxProjConstOf_le_sqrt (𝕜 : Type u) [RCLike 𝕜] (r : ℕ) :
    maxProjConstOf 𝕜 r ≤ √r := by
  rw [maxProjConstOf_def]
  refine csSup_le (nonempty_projConstOf 𝕜 r) ?_
  rintro c ⟨E, _, _, _, hE, rfl⟩
  have hle : projectionConstant 𝕜 E ≤ ENNReal.ofReal √r := by
    simpa [hE] using projectionConstant_le_sqrt_finrank (𝕜 := 𝕜) E
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle

/-- Every `r`-dimensional subspace of `PiLp ∞ (fun _ : Fin r ↦ 𝕜)` is the whole space, so
`maxRelProjConstOf 𝕜 r r = 1` for `r ≥ 1`. -/
theorem maxRelProjConstOf_self (𝕜 : Type u) [RCLike 𝕜] {r : ℕ} (hr : 1 ≤ r) :
    maxRelProjConstOf 𝕜 r r = 1 := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.1 hr
  have hnt : Nontrivial (PiLp ∞ (fun _ : Fin r ↦ 𝕜)) := by
    refine ⟨0, WithLp.toLp ∞ (fun _ ↦ (1 : 𝕜)), fun h ↦ ?_⟩
    have hi := congrArg (fun u : PiLp ∞ (fun _ : Fin r ↦ 𝕜) ↦ u ⟨0, hr⟩) h
    exact zero_ne_one hi
  have hdim_amb : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin r ↦ 𝕜)) = r := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ 𝕜 (Fin r → 𝕜)), Module.finrank_fin_fun]
  rw [maxRelProjConstOf_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le
        ⟨(⊤ : Submodule 𝕜 (PiLp ∞ (fun _ : Fin r ↦ 𝕜))).relativeProjectionConstant.toReal,
          ⊤, by simp [hdim_amb], rfl⟩ ?_
    rintro _ ⟨Y, (hY : Module.finrank 𝕜 Y = r), rfl⟩
    have htop : Y = ⊤ := Submodule.eq_top_of_finrank_eq (hY.trans hdim_amb.symm)
    dsimp only
    rw [htop, Submodule.relativeProjectionConstant_top]
    simp
  · refine le_csSup (bddAbove_relProjConstOf 𝕜 r r) ⟨⊤, by simp [hdim_amb], ?_⟩
    dsimp only
    rw [Submodule.relativeProjectionConstant_top]
    simp

/-- Unit lower bound `1 ≤ maxRelProjConstOf 𝕜 r n` for `1 ≤ r ≤ n`. -/
theorem one_le_maxRelProjConstOf (𝕜 : Type u) [RCLike 𝕜] {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    1 ≤ maxRelProjConstOf 𝕜 r n := by
  calc (1 : ℝ) = maxRelProjConstOf 𝕜 r r := (maxRelProjConstOf_self 𝕜 hr).symm
    _ ≤ maxRelProjConstOf 𝕜 r n := maxRelProjConstOf_mono le_rfl hrn

/-- Unit lower bound `1 ≤ maxProjConstOf 𝕜 r` for `1 ≤ r`. -/
theorem one_le_maxProjConstOf (𝕜 : Type u) [RCLike 𝕜] {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ maxProjConstOf 𝕜 r :=
  (one_le_maxRelProjConstOf 𝕜 hr le_rfl).trans (maxRelProjConstOf_le_maxProjConstOf le_rfl)

/-- Exact evaluation `maxRelProjConstOf 𝕜 1 n = 1` for every `n ≥ 1`. -/
@[simp]
theorem maxRelProjConstOf_one (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    maxRelProjConstOf 𝕜 1 n = 1 := by
  refine le_antisymm ?_ (one_le_maxRelProjConstOf 𝕜 le_rfl hn)
  exact (maxRelProjConstOf_le_maxProjConstOf hn).trans
    ((maxProjConstOf_le_sqrt 𝕜 1).trans_eq (by simp))

/-- Exact evaluation `maxProjConstOf 𝕜 1 = 1`. -/
@[simp]
theorem maxProjConstOf_one (𝕜 : Type u) [RCLike 𝕜] : maxProjConstOf 𝕜 1 = 1 :=
  le_antisymm ((maxProjConstOf_le_sqrt 𝕜 1).trans_eq (by simp)) (one_le_maxProjConstOf 𝕜 le_rfl)

/-! ### Concrete complex and `RCLike` witnesses -/

/-- Concrete complex witness: `maxRelProjConstOf ℂ 1 2 = 1`. -/
theorem maxRelProjConstOf_complex_one_two : maxRelProjConstOf ℂ 1 2 = 1 :=
  maxRelProjConstOf_one ℂ (by decide : 1 ≤ 2)

/-- Concrete lower-bound witness over any `[RCLike 𝕜]`: in `PiLp ∞ (fun _ : Fin 3 ↦ 𝕜)`, the
two-dimensional zero-sum hyperplane `Y = ker (x₀ + x₁ + x₂)` satisfies `Module.finrank 𝕜 Y = 2`
and `4 / 3 ≤ Y.relativeProjectionConstant.toReal`. -/
theorem exists_subspace_piLp_top_fin_three_four_thirds_le (𝕜 : Type u) [RCLike 𝕜] :
    ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin 3 ↦ 𝕜)),
      Module.finrank 𝕜 Y = 2 ∧ (4 / 3 : ℝ) ≤ Y.relativeProjectionConstant.toReal := by
  let φ_base : (Fin 3 → 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by dsimp; ring
      map_smul' := fun r x ↦ by dsimp; ring }
  let φ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) →ₗ[𝕜] 𝕜 :=
    φ_base.comp (WithLp.linearEquiv ∞ 𝕜 (Fin 3 → 𝕜)).toLinearMap
  let Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin 3 ↦ 𝕜)) := LinearMap.ker φ
  have hmem (u : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜)) : u ∈ Y ↔ u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 :=
    Iff.rfl
  have hrange_top : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨WithLp.toLp ∞ ![r, 0, 0], ?_⟩
    change r + 0 + 0 = r
    ring
  have hdimY : Module.finrank 𝕜 Y = 2 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hdim_amb : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin 3 ↦ 𝕜)) = 3 := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ 𝕜 (Fin 3 → 𝕜)), Module.finrank_fin_fun]
    rw [hrange_top, finrank_top, Module.finrank_self, hdim_amb] at hrank
    change Module.finrank 𝕜 (LinearMap.ker φ) = 2
    omega
  have hge_enorm : ENNReal.ofReal (4 / 3 : ℝ) ≤ Y.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    let v₀ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) := WithLp.toLp ∞ ![(1 : 𝕜), 1, -1]
    let v₁ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) := WithLp.toLp ∞ ![(1 : 𝕜), -1, 1]
    let v₂ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) := WithLp.toLp ∞ ![(-1 : 𝕜), 1, 1]
    have hv₀ : ‖v₀‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [v₀])
        (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [v₀]))
    have hv₁ : ‖v₁‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [v₁])
        (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [v₁]))
    have hv₂ : ‖v₂‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [v₂])
        (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [v₂]))
    have hdiff01 : v₀ - v₁ ∈ Y := by
      rw [hmem]; change (1 - 1 : 𝕜) + (1 - (-1)) + (-1 - 1) = 0; ring
    have hdiff02 : v₀ - v₂ ∈ Y := by
      rw [hmem]; change (1 - (-1) : 𝕜) + (1 - 1) + (-1 - 1) = 0; ring
    have hP01 : (P v₀).val - (P v₁).val = v₀ - v₁ := by
      have h := congrArg Subtype.val (hP ⟨v₀ - v₁, hdiff01⟩)
      rwa [map_sub, Submodule.coe_sub] at h
    have hP02 : (P v₀).val - (P v₂).val = v₀ - v₂ := by
      have h := congrArg Subtype.val (hP ⟨v₀ - v₂, hdiff02⟩)
      rwa [map_sub, Submodule.coe_sub] at h
    set u₀ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) := (P v₀).val
    set u₁ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) := (P v₁).val
    set u₂ : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) := (P v₂).val
    set a : ℝ := RCLike.re (u₀.ofLp 0)
    set b : ℝ := RCLike.re (u₀.ofLp 1)
    set c : ℝ := RCLike.re (u₀.ofLp 2)
    have habc : a + b + c = 0 := by
      have hsum : u₀.ofLp 0 + u₀.ofLp 1 + u₀.ofLp 2 = 0 := (hmem u₀).1 (P v₀).property
      simpa [a, b, c, map_add, map_zero] using congrArg (RCLike.re (K := 𝕜)) hsum
    have hu₁1 : RCLike.re (u₁.ofLp 1) = b - 2 := by
      have h := congrArg (fun z : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) ↦ RCLike.re (z.ofLp 1)) hP01
      change RCLike.re (u₀.ofLp 1 - u₁.ofLp 1) = RCLike.re ((1 : 𝕜) - (-1 : 𝕜)) at h
      rw [map_sub, map_sub, map_neg, RCLike.one_re] at h; linarith
    have hu₂0 : RCLike.re (u₂.ofLp 0) = a - 2 := by
      have h := congrArg (fun z : PiLp ∞ (fun _ : Fin 3 ↦ 𝕜) ↦ RCLike.re (z.ofLp 0)) hP02
      change RCLike.re (u₀.ofLp 0 - u₂.ofLp 0) = RCLike.re ((1 : 𝕜) - (-1 : 𝕜)) at h
      rw [map_sub, map_sub, map_neg, RCLike.one_re] at h; linarith
    have hc_le : -c ≤ ‖u₀‖ :=
      (neg_le_abs c).trans ((RCLike.abs_re_le_norm (u₀.ofLp 2)).trans (PiLp.norm_apply_le u₀ 2))
    have hb_le : 2 - b ≤ ‖u₁‖ := by
      have h1 := (RCLike.abs_re_le_norm (u₁.ofLp 1)).trans (PiLp.norm_apply_le u₁ 1)
      rw [hu₁1] at h1; linarith [neg_le_abs (b - 2)]
    have ha_le : 2 - a ≤ ‖u₂‖ := by
      have h1 := (RCLike.abs_re_le_norm (u₂.ofLp 0)).trans (PiLp.norm_apply_le u₂ 0)
      rw [hu₂0] at h1; linarith [neg_le_abs (a - 2)]
    have h0 : ‖u₀‖ ≤ ‖P‖ := by simpa [u₀, hv₀, Submodule.norm_coe] using P.le_opNorm v₀
    have h1 : ‖u₁‖ ≤ ‖P‖ := by simpa [u₁, hv₁, Submodule.norm_coe] using P.le_opNorm v₁
    have h2 : ‖u₂‖ ≤ ‖P‖ := by simpa [u₂, hv₂, Submodule.norm_coe] using P.le_opNorm v₂
    have hP_ge : (4 / 3 : ℝ) ≤ ‖P‖ := by linarith
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hP_ge
  have hY_fin : Y.relativeProjectionConstant ≠ ⊤ :=
    (Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  have hge_real : (4 / 3 : ℝ) ≤ Y.relativeProjectionConstant.toReal := by
    have h := ENNReal.toReal_mono hY_fin hge_enorm
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  exact ⟨Y, hdimY, hge_real⟩

/-- Lower bound `4 / 3 ≤ maxRelProjConstOf 𝕜 2 3` for every `[RCLike 𝕜]`. -/
theorem four_thirds_le_maxRelProjConstOf_two_three (𝕜 : Type u) [RCLike 𝕜] :
    (4 / 3 : ℝ) ≤ maxRelProjConstOf 𝕜 2 3 := by
  obtain ⟨Y, hdim, hge⟩ := exists_subspace_piLp_top_fin_three_four_thirds_le 𝕜
  exact hge.trans (Y.relativeProjectionConstant_toReal_le_maxRelProjConstOf hdim)

/-- Concrete complex nontriviality witness: `1 < maxRelProjConstOf ℂ 2 3`. -/
theorem one_lt_maxRelProjConstOf_complex_two_three : 1 < maxRelProjConstOf ℂ 2 3 :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4 / 3)
    (four_thirds_le_maxRelProjConstOf_two_three ℂ)

/-- Concrete complex nontriviality witness: `1 < maxProjConstOf ℂ 2`. -/
theorem one_lt_maxProjConstOf_complex_two : 1 < maxProjConstOf ℂ 2 :=
  one_lt_maxRelProjConstOf_complex_two_three.trans_le
    (maxRelProjConstOf_le_maxProjConstOf (by decide : 2 ≤ 3))

end NormedSpace
