module

public import PaperLib.AlgebraicGeometry.BridgelandStability.RotationQuasimorphism
public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.OneManifoldRigidity
public import TauCeti.GroupTheory.TriangleGroup.Hyperbolic
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Universal Cover of `PSL(2, ℝ)` as Smooth Degree-One Circle Lifts

This module constructs the canonical universal covering group `Dynamics.UniversalCoverPSL2` of
$\mathrm{PSL}(2, \mathbb{R})$ inside `Units CircleDeg1Lift` as the image of
`Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift`, proves that its phase maps are smooth
diffeomorphisms of $\mathbb{R}$, establishes the central short exact sequence
$$1 \longrightarrow \mathbb{Z} \longrightarrow \widetilde{\mathrm{PSL}}(2, \mathbb{R})
  \longrightarrow \mathrm{PSL}(2, \mathbb{R}) \longrightarrow 1$$
together with the faithful orientation-preserving projective circle action of
$\mathrm{PSL}(2, \mathbb{R})$ on `UnitAddCircle`, and deduces algebraic rigidity properties
needed for line actions (simplicity of the quotient, triviality of homomorphisms to $\mathbb{Z}$
and $\mathbb{Z}^\times$, and existence of a finitely generated non-indicable subgroup via a
lifted $(2, 3, 7)$ hyperbolic triangle group).

## Main declarations

- `Complex.UniversalCoverGL2Pos.contDiff_phaseMap`,
  `Complex.UniversalCoverGL2Pos.phaseDiffeomorph`,
  `Complex.UniversalCoverGL2Pos.phaseDiffeomorphHom`: smoothness ($C^\infty$) of the lifted phase
  map of every `g : Complex.UniversalCoverGL2Pos`.
- `Dynamics.UniversalCoverPSL2`, `Dynamics.UniversalCoverPSL2.translate`,
  `Dynamics.UniversalCoverPSL2.centralShift`,
  `Dynamics.UniversalCoverPSL2.toDiffeomorphHom`,
  `Dynamics.UniversalCoverPSL2.toHomeomorphHom`: the universal cover
  $\widetilde{\mathrm{PSL}}(2, \mathbb{R}) \le \mathrm{Units}\;\mathrm{CircleDeg1Lift}$ with its
  one-parameter translation subgroup, central deck shift $x \mapsto x + 1$, and faithful smooth
  action on $\mathbb{R}$.
- `Dynamics.UniversalCoverPSL2.toPSL2`,
  `Dynamics.UniversalCoverPSL2.surjective_toPSL2`,
  `Dynamics.UniversalCoverPSL2.ker_toPSL2`,
  `Matrix.ProjectiveSpecialLinearGroup.circleActionHom`,
  `Matrix.ProjectiveSpecialLinearGroup.injective_circleActionHom`,
  `Matrix.ProjectiveSpecialLinearGroup.isOrientationPreserving_circleActionHom`:
  the covering projection $\widetilde{\mathrm{PSL}}(2, \mathbb{R}) \twoheadrightarrow
  \mathrm{PSL}(2, \mathbb{R})$ and the canonical orientation-preserving action of
  $\mathrm{PSL}(2, \mathbb{R})$ on `UnitAddCircle`.
- `Dynamics.UniversalCoverPSL2.isSimpleGroup_psl2Real`,
  `Dynamics.UniversalCoverPSL2.hom_int_eq_one`,
  `Dynamics.UniversalCoverPSL2.mem_orientationPreservingSubgroup_of_hom`,
  `Dynamics.UniversalCoverPSL2.exists_fg_nonIndicable_subgroup`,
  `Dynamics.UniversalCoverPSL2.nonabelian_witness`:
  simplicity, automatic orientation preservation of homomorphisms into $\mathrm{Homeo}(\mathbb{R})$,
  triviality of $\mathrm{Hom}(\widetilde{\mathrm{PSL}}(2, \mathbb{R}), \mathbb{Z})$, and a
  finitely generated non-indicable subgroup lifted from the $(2, 3, 7)$ hyperbolic triangle group.

## References

* Shengkui Ye, Yanxin Zhao, *The group of quasi-isometries of the real line cannot act
  effectively on the line*, arXiv:2202.04911 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix Set
open scoped ContDiff Manifold MatrixGroups Topology

namespace Complex.UniversalCoverGL2Pos

private lemma contDiffAt_phaseMap (g : UniversalCoverGL2Pos) (φ₀ : ℝ) :
    ContDiffAt ℝ ∞ g.phaseMap φ₀ := by
  let L : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap g.linEquiv.toLinearMap
  let u : ℝ → ℂ := fun φ ↦ L (Complex.exp (Real.pi * φ * Complex.I)) *
    Complex.exp (-(Real.pi * g.phaseMap φ₀ * Complex.I))
  have hu_cd : ContDiff ℝ ∞ u := by
    have hlin : ContDiff ℝ ∞ (fun φ : ℝ ↦ (Real.pi : ℂ) * (φ : ℂ) * Complex.I) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
    have hexpC : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
    have hexp : ContDiff ℝ ∞ (fun φ : ℝ ↦ Complex.exp (Real.pi * φ * Complex.I)) :=
      (hexpC.restrict_scalars ℝ).comp hlin
    exact (L.contDiff.comp hexp).mul contDiff_const
  have hu_eq : ∀ φ : ℝ, ∃ r : ℝ, 0 < r ∧
      u φ = (r : ℂ) * Complex.exp (((g.phaseMap φ - g.phaseMap φ₀) * Real.pi : ℝ) * Complex.I) := by
    intro φ
    obtain ⟨r, hr, hφ⟩ := g.exists_pos_linEquiv_exp φ
    refine ⟨r, hr, ?_⟩
    dsimp only [u, L]
    rw [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap, hφ, mul_assoc, ←
        Complex.exp_add]
    congr 2; push_cast; ring
  have hu0_slit : u φ₀ ∈ Complex.slitPlane := by
    obtain ⟨r, hr, h0⟩ := hu_eq φ₀
    rw [sub_self, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    rw [h0, Complex.mem_slitPlane_iff]
    exact Or.inl (by simpa using hr)
  have hclogC : ContDiffAt ℂ ∞ Complex.log (u φ₀) :=
    (_root_.analyticAt_clog hu0_slit).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun φ ↦ (Complex.log (u φ)).im / Real.pi + g.phaseMap φ₀) φ₀ :=
    ((Complex.imCLM.contDiff.contDiffAt.comp φ₀
      ((hclogC.restrict_scalars ℝ).comp φ₀ hu_cd.contDiffAt)).div_const Real.pi).add
      contDiffAt_const
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : φ₀ - 1 < φ₀) (by linarith : φ₀ < φ₀ + 1)] with φ hφ
  obtain ⟨r, hr, hφ_eq⟩ := hu_eq φ
  have hlt_low : -1 < g.phaseMap φ - g.phaseMap φ₀ := by
    have h1 := g.strictMono_phaseMap hφ.1
    rw [g.phaseMap_sub_one] at h1
    linarith
  have hlt_high : g.phaseMap φ - g.phaseMap φ₀ < 1 := by
    have h2 := g.strictMono_phaseMap hφ.2
    rw [g.phaseMap_add_one] at h2
    linarith
  have hθ : (g.phaseMap φ - g.phaseMap φ₀) * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [Complex.log_im, hφ_eq, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hr hθ,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, sub_add_cancel]

/-- The lifted phase map `g.phaseMap : ℝ → ℝ` of every `g : UniversalCoverGL2Pos` is smooth
($C^\infty$). -/
theorem contDiff_phaseMap (g : UniversalCoverGL2Pos) : ContDiff ℝ ∞ g.phaseMap :=
  contDiff_iff_contDiffAt.mpr fun φ₀ ↦ g.contDiffAt_phaseMap φ₀

/-- The lifted phase map of `g : UniversalCoverGL2Pos` as a smooth diffeomorphism of `ℝ`. -/
noncomputable def phaseDiffeomorph (g : UniversalCoverGL2Pos) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := g.phaseHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.mpr g.contDiff_phaseMap
  contMDiff_invFun := contMDiff_iff_contDiff.mpr g⁻¹.contDiff_phaseMap

/-- Definitional unfolding of `Complex.UniversalCoverGL2Pos.phaseDiffeomorph`. -/
theorem phaseDiffeomorph_def (g : UniversalCoverGL2Pos) :
    g.phaseDiffeomorph =
      { toEquiv := g.phaseHomeomorph.toEquiv
        contMDiff_toFun := contMDiff_iff_contDiff.mpr g.contDiff_phaseMap
        contMDiff_invFun := contMDiff_iff_contDiff.mpr g⁻¹.contDiff_phaseMap } := rfl

/-- Evaluation of `g.phaseDiffeomorph` agrees with `g.phaseMap`. -/
@[simp, grind =] theorem phaseDiffeomorph_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseDiffeomorph φ = g.phaseMap φ := rfl

/-- Evaluation of `g.phaseDiffeomorph.symm` agrees with `g⁻¹.phaseMap`. -/
@[simp, grind =] theorem phaseDiffeomorph_symm_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseDiffeomorph.symm φ = g⁻¹.phaseMap φ := rfl

/-- Smooth group homomorphism `UniversalCoverGL2Pos →* Diff^∞(ℝ)`. -/
noncomputable def phaseDiffeomorphHom :
    UniversalCoverGL2Pos →* (ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) where
  toFun := phaseDiffeomorph
  map_one' := by ext φ; rfl
  map_mul' g₁ g₂ := by ext φ; rfl

/-- Definitional unfolding of `Complex.UniversalCoverGL2Pos.phaseDiffeomorphHom`. -/
theorem phaseDiffeomorphHom_def (g : UniversalCoverGL2Pos) :
    phaseDiffeomorphHom g = g.phaseDiffeomorph := rfl

/-- Evaluation of `phaseDiffeomorphHom`. -/
@[simp, grind =] theorem phaseDiffeomorphHom_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    phaseDiffeomorphHom g φ = g.phaseMap φ := rfl

end Complex.UniversalCoverGL2Pos

namespace Dynamics

/-- The universal covering group $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ realized canonically as
the subgroup of `Units CircleDeg1Lift` given by the image of
`Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift`. -/
noncomputable def UniversalCoverPSL2 : Subgroup (Units CircleDeg1Lift) :=
  MonoidHom.range Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift

/-- Definitional unfolding of `Dynamics.UniversalCoverPSL2`. -/
theorem universalCoverPSL2_def :
    UniversalCoverPSL2 = MonoidHom.range Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift := rfl

/-- Membership characterization for `Dynamics.UniversalCoverPSL2`. -/
@[simp, grind =] theorem mem_universalCoverPSL2_iff {u : Units CircleDeg1Lift} :
    u ∈ UniversalCoverPSL2 ↔
      ∃ g : Complex.UniversalCoverGL2Pos,
        Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift g = u := Iff.rfl

namespace UniversalCoverPSL2

/-- Canonical surjective homomorphism `Complex.UniversalCoverGL2Pos →* UniversalCoverPSL2`. -/
noncomputable def ofGL2Cover : Complex.UniversalCoverGL2Pos →* UniversalCoverPSL2 :=
  Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift.rangeRestrict

/-- Coercion of `ofGL2Cover g` to `Units CircleDeg1Lift`. -/
@[simp, grind =] theorem coe_ofGL2Cover (g : Complex.UniversalCoverGL2Pos) :
    ((ofGL2Cover g : UniversalCoverPSL2) : Units CircleDeg1Lift) =
      Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift g := rfl

/-- `ofGL2Cover` is surjective onto `UniversalCoverPSL2`. -/
theorem surjective_ofGL2Cover : Surjective ofGL2Cover :=
  MonoidHom.rangeRestrict_surjective _

/-- Rigid translation $x \mapsto x + a$ inside `UniversalCoverPSL2`, coming from `rotate a`. -/
noncomputable def translate : Multiplicative ℝ →* UniversalCoverPSL2 where
  toFun a := ofGL2Cover (Complex.UniversalCoverGL2Pos.rotate (Multiplicative.toAdd a))
  map_one' := by
    apply Subtype.ext
    simp [show Multiplicative.toAdd (1 : Multiplicative ℝ) = 0 from rfl]
  map_mul' a b := by
    apply Subtype.ext
    simp only [coe_ofGL2Cover, ← map_mul, toAdd_mul, Complex.UniversalCoverGL2Pos.rotate_add]

/-- Definitional unfolding of `UniversalCoverPSL2.translate`. -/
theorem translate_def (a : Multiplicative ℝ) :
    translate a = ofGL2Cover (Complex.UniversalCoverGL2Pos.rotate (Multiplicative.toAdd a)) := rfl

/-- Pointwise evaluation of `translate (Multiplicative.ofAdd a)`. -/
theorem translate_ofAdd_apply (a x : ℝ) :
    ((translate (Multiplicative.ofAdd a) : Units CircleDeg1Lift) : CircleDeg1Lift) x = x + a := by
  simp [translate_def, add_comm]

/-- Coercion of `translate` into `Units CircleDeg1Lift` agrees with `CircleDeg1Lift.translate`. -/
@[simp, grind =] theorem coe_translate (a : Multiplicative ℝ) :
    (translate a : Units CircleDeg1Lift) = CircleDeg1Lift.translate a := by
  apply Units.ext; ext x
  simp [translate_def, Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_rotate]

/-- `UniversalCoverPSL2.translate` is injective. -/
theorem injective_translate : Injective translate := by
  intro a b hab
  have h0 : ((translate (Multiplicative.ofAdd (Multiplicative.toAdd a)) : Units CircleDeg1Lift) :
      CircleDeg1Lift) 0 =
      ((translate (Multiplicative.ofAdd (Multiplicative.toAdd b)) : Units CircleDeg1Lift) :
      CircleDeg1Lift) 0 := by
    change ((translate a : Units CircleDeg1Lift) : CircleDeg1Lift) 0 =
      ((translate b : Units CircleDeg1Lift) : CircleDeg1Lift) 0
    rw [hab]
  rw [translate_ofAdd_apply, translate_ofAdd_apply, zero_add, zero_add] at h0
  exact Multiplicative.toAdd.injective h0

/-- The central generator $\tau(x) = x + 1$ of `UniversalCoverPSL2`. -/
noncomputable def centralShift : UniversalCoverPSL2 :=
  translate (Multiplicative.ofAdd (1 : ℝ))

/-- Definitional unfolding of `UniversalCoverPSL2.centralShift`. -/
theorem centralShift_def : centralShift = translate (Multiplicative.ofAdd (1 : ℝ)) := rfl

/-- Pointwise evaluation of `centralShift`: `x ↦ x + 1`. -/
@[simp, grind =] theorem centralShift_apply (x : ℝ) :
    ((centralShift : Units CircleDeg1Lift) : CircleDeg1Lift) x = x + 1 :=
  translate_ofAdd_apply 1 x

/-- Integer powers of `centralShift` act by `x ↦ x + k`. -/
theorem centralShift_zpow_apply (k : ℤ) (x : ℝ) :
    (((centralShift ^ k : UniversalCoverPSL2) : Units CircleDeg1Lift) : CircleDeg1Lift) x =
      x + k := by
  have h1 : centralShift ^ k = translate (Multiplicative.ofAdd (k : ℝ)) := by
    rw [centralShift_def, ← map_zpow]
    congr 1
    exact Multiplicative.toAdd.injective (by simp)
  rw [h1, translate_ofAdd_apply]

/-- `centralShift` lies in the center of `UniversalCoverPSL2`. -/
theorem centralShift_mem_center : centralShift ∈ Subgroup.center UniversalCoverPSL2 := by
  rw [Subgroup.mem_center_iff]
  intro γ
  apply Subtype.ext; apply Units.ext; ext x
  simp only [Subgroup.coe_mul, Units.val_mul, CircleDeg1Lift.mul_apply, centralShift_apply,
    CircleDeg1Lift.map_add_one]

/-- Every element of `UniversalCoverPSL2` is smooth as a self-map of `ℝ`. -/
theorem contDiff_coe (γ : UniversalCoverPSL2) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x) := by
  obtain ⟨g, hg⟩ := γ.property
  have hfun : (fun x : ℝ ↦ ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x) = g.phaseMap := by
    funext x
    have := congr_arg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) x) hg.symm
    exact this
  rw [hfun]
  exact g.contDiff_phaseMap

/-- Canonical faithful smooth embedding $\widetilde{\mathrm{PSL}}(2, \mathbb{R}) \hookrightarrow
\mathrm{Diff}^\infty(\mathbb{R})$. -/
noncomputable def toDiffeomorphHom :
    UniversalCoverPSL2 →* (ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) where
  toFun γ :=
    { toFun := fun x ↦ ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x
      invFun := fun x ↦ (((γ⁻¹ : UniversalCoverPSL2) : Units CircleDeg1Lift) : CircleDeg1Lift) x
      left_inv := fun x ↦ by
        change (((γ⁻¹ * γ : UniversalCoverPSL2) : Units CircleDeg1Lift) : CircleDeg1Lift) x = x
        rw [inv_mul_cancel]; rfl
      right_inv := fun x ↦ by
        change (((γ * γ⁻¹ : UniversalCoverPSL2) : Units CircleDeg1Lift) : CircleDeg1Lift) x = x
        rw [mul_inv_cancel]; rfl
      contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_coe γ)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_coe γ⁻¹) }
  map_one' := by ext x; rfl
  map_mul' γ₁ γ₂ := by ext x; rfl

/-- Evaluation of `toDiffeomorphHom`. -/
@[simp, grind =] theorem toDiffeomorphHom_apply (γ : UniversalCoverPSL2) (x : ℝ) :
    toDiffeomorphHom γ x = ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x := rfl

/-- `toDiffeomorphHom` is injective. -/
theorem injective_toDiffeomorphHom : Injective toDiffeomorphHom := by
  intro γ₁ γ₂ h
  apply Subtype.ext; apply Units.ext; ext x
  exact congr_arg (fun f : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ ↦ f x) h

/-- Every diffeomorphism in the image of `toDiffeomorphHom` commutes with unit translation. -/
theorem toDiffeomorphHom_add_one (γ : UniversalCoverPSL2) (x : ℝ) :
    toDiffeomorphHom γ (x + 1) = toDiffeomorphHom γ x + 1 :=
  ((γ : Units CircleDeg1Lift) : CircleDeg1Lift).map_add_one x

/-- Canonical faithful homeomorphism embedding $\widetilde{\mathrm{PSL}}(2, \mathbb{R})
\hookrightarrow \mathrm{Homeo}(\mathbb{R})$. -/
noncomputable def toHomeomorphHom : UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ) where
  toFun γ := (toDiffeomorphHom γ).toHomeomorph
  map_one' := by ext x; rfl
  map_mul' γ₁ γ₂ := by ext x; rfl

/-- Evaluation of `toHomeomorphHom`. -/
@[simp, grind =] theorem toHomeomorphHom_apply (γ : UniversalCoverPSL2) (x : ℝ) :
    toHomeomorphHom γ x = ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x := rfl

/-- `toHomeomorphHom` is injective. -/
theorem injective_toHomeomorphHom : Injective toHomeomorphHom := by
  intro γ₁ γ₂ h
  apply Subtype.ext; apply Units.ext; ext x
  exact congr_arg (fun f : ℝ ≃ₜ ℝ ↦ f x) h

/-- Every element of `UniversalCoverPSL2` acts strictly monotonically on `ℝ`. -/
theorem strictMono_toHomeomorphHom (γ : UniversalCoverPSL2) : StrictMono (toHomeomorphHom γ) := by
  obtain ⟨g, hg⟩ := γ.property
  have hfun : (toHomeomorphHom γ : ℝ → ℝ) = g.phaseMap := by
    funext x
    change ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x = g.phaseMap x
    rw [← hg]; rfl
  rw [hfun]
  exact g.strictMono_phaseMap

/-- Every `toHomeomorphHom γ` lies in `PaperLib.Homeomorph.orientationPreservingSubgroup ℝ`. -/
theorem toHomeomorphHom_mem_orientationPreserving (γ : UniversalCoverPSL2) :
    toHomeomorphHom γ ∈ PaperLib.Homeomorph.orientationPreservingSubgroup ℝ :=
  PaperLib.Homeomorph.mem_orientationPreservingSubgroup_iff.mpr (strictMono_toHomeomorphHom γ)

/-! ### Covering projection `UniversalCoverPSL2 →* PSL(2, ℝ)` and circle action -/

/-- Normalize an orientation-preserving `ℝ`-linear automorphism of `ℂ` to a matrix in `SL(2, ℝ)`
expressed in the canonical basis `{1, I}`. -/
noncomputable def linEquivToSL2 (T : ℂ ≃ₗ[ℝ] ℂ)
    (hdet : 0 < Complex.realDet T.toLinearMap) : SL(2, ℝ) :=
  let s : ℝ := Real.sqrt (Complex.realDet T.toLinearMap)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI T.toLinearMap
  ⟨M, by
    have hs_sq : s ^ 2 = Complex.realDet T.toLinearMap := Real.sq_sqrt hdet.le
    rw [Matrix.det_smul, Fintype.card_fin, LinearMap.det_toMatrix,
      Complex.linearMap_det_eq_realDet, inv_pow, hs_sq, inv_mul_cancel₀ hdet.ne']⟩

private lemma linEquivToSL2_mul (T₁ T₂ : ℂ ≃ₗ[ℝ] ℂ)
    (h₁ : 0 < Complex.realDet T₁.toLinearMap) (h₂ : 0 < Complex.realDet T₂.toLinearMap) :
    linEquivToSL2 (T₂.trans T₁) (by
      change 0 < Complex.realDet (T₁.toLinearMap.comp T₂.toLinearMap)
      rw [Complex.realDet_comp]; exact mul_pos h₁ h₂) =
      linEquivToSL2 T₁ h₁ * linEquivToSL2 T₂ h₂ := by
  apply Subtype.ext
  change (Real.sqrt (Complex.realDet (T₁.toLinearMap.comp T₂.toLinearMap)))⁻¹ •
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (T₁.toLinearMap.comp T₂.toLinearMap) =
    ((Real.sqrt (Complex.realDet T₁.toLinearMap))⁻¹ •
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI T₁.toLinearMap) *
    ((Real.sqrt (Complex.realDet T₂.toLinearMap))⁻¹ •
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI T₂.toLinearMap)
  rw [Complex.realDet_comp, Real.sqrt_mul h₁.le, mul_inv,
    LinearMap.toMatrix_comp Complex.basisOneI Complex.basisOneI Complex.basisOneI,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private noncomputable def sl2ToLinEquiv (A : SL(2, ℝ)) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin Complex.basisOneI Complex.basisOneI (A : Matrix (Fin 2) (Fin 2) ℝ))
    (Matrix.toLin Complex.basisOneI Complex.basisOneI
      ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
    (by
      rw [← Matrix.toLin_mul (v₁ := Complex.basisOneI) (v₂ := Complex.basisOneI)
        (v₃ := Complex.basisOneI)]
      have hmul : (A : Matrix (Fin 2) (Fin 2) ℝ) *
          ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
        (Matrix.SpecialLinearGroup.coe_mul A A⁻¹).symm.trans (by rw [mul_inv_cancel]; rfl)
      rw [hmul, Matrix.toLin_one])
    (by
      rw [← Matrix.toLin_mul (v₁ := Complex.basisOneI) (v₂ := Complex.basisOneI)
        (v₃ := Complex.basisOneI)]
      have hmul : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
        (Matrix.SpecialLinearGroup.coe_mul A⁻¹ A).symm.trans (by rw [inv_mul_cancel]; rfl)
      rw [hmul, Matrix.toLin_one])

private lemma realDet_sl2ToLinEquiv (A : SL(2, ℝ)) :
    Complex.realDet (sl2ToLinEquiv A).toLinearMap = 1 := by
  rw [← Complex.linearMap_det_eq_realDet]
  change LinearMap.det (Matrix.toLin Complex.basisOneI Complex.basisOneI (A : Matrix _ _ ℝ)) = 1
  rw [LinearMap.det_toLin]
  exact A.prop

private lemma linEquivToSL2_sl2ToLinEquiv (A : SL(2, ℝ)) :
    linEquivToSL2 (sl2ToLinEquiv A) (by rw [realDet_sl2ToLinEquiv]; exact zero_lt_one) = A := by
  apply Subtype.ext
  change (Real.sqrt (Complex.realDet (sl2ToLinEquiv A).toLinearMap))⁻¹ •
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (sl2ToLinEquiv A).toLinearMap =
    (A : Matrix (Fin 2) (Fin 2) ℝ)
  rw [realDet_sl2ToLinEquiv, Real.sqrt_one, inv_one, one_smul]
  change LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (Matrix.toLin Complex.basisOneI Complex.basisOneI (A : Matrix _ _ ℝ)) = _
  rw [LinearMap.toMatrix_toLin]

/-- Canonical projection `Complex.UniversalCoverGL2Pos →* PSL(2, ℝ)`. -/
noncomputable def gl2CoverToPSL2 : Complex.UniversalCoverGL2Pos →* PSL(2, ℝ) where
  toFun g := (linEquivToSL2 g.linEquiv g.realDet_pos : PSL(2, ℝ))
  map_one' := by
    change (linEquivToSL2 (LinearEquiv.refl ℝ ℂ) _ : PSL(2, ℝ)) = 1
    have h1 : linEquivToSL2 (LinearEquiv.refl ℝ ℂ)
        (Complex.UniversalCoverGL2Pos.realDet_pos 1) = 1 := by
      apply Subtype.ext
      change (Real.sqrt (Complex.realDet LinearMap.id))⁻¹ •
          LinearMap.toMatrix Complex.basisOneI Complex.basisOneI LinearMap.id = 1
      rw [Complex.realDet_id, Real.sqrt_one, inv_one, one_smul, LinearMap.toMatrix_id]
    rw [h1, QuotientGroup.mk_one]
  map_mul' g₁ g₂ := by
    change (linEquivToSL2 (g₂.linEquiv.trans g₁.linEquiv) _ : PSL(2, ℝ)) = _
    rw [linEquivToSL2_mul g₁.linEquiv g₂.linEquiv g₁.realDet_pos g₂.realDet_pos,
      QuotientGroup.mk_mul]

private lemma gl2CoverToPSL2_scaledRotate (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    gl2CoverToPSL2 (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc) =
      (Matrix.SpecialLinearGroup.rotation (-(Real.pi * θ)) : PSL(2, ℝ)) := by
  change (linEquivToSL2 (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv _ :
      PSL(2, ℝ)) = _
  congr 1
  apply Subtype.ext
  have h1 : (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv 1 =
      ((c * Real.cos (Real.pi * θ) : ℝ) : ℂ) +
        ((c * Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.UniversalCoverGL2Pos.scaledRotate_linEquiv_apply, mul_one,
      show Real.pi * (θ : ℂ) * Complex.I = ((Real.pi * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hI : (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv Complex.I =
      ((-(c * Real.sin (Real.pi * θ)) : ℝ) : ℂ) +
        ((c * Real.cos (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.UniversalCoverGL2Pos.scaledRotate_linEquiv_apply,
      show Real.pi * (θ : ℂ) * Complex.I = ((Real.pi * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (c : ℂ) * ((Real.cos (Real.pi * θ) : ℂ) + (Real.sin (Real.pi * θ) : ℂ) * Complex.I) *
          Complex.I
      _ = (c : ℂ) * (Real.cos (Real.pi * θ) : ℂ) * Complex.I +
            (c : ℂ) * (Real.sin (Real.pi * θ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((-(c * Real.sin (Real.pi * θ)) : ℝ) : ℂ) +
            ((c * Real.cos (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
          rw [hI2]; push_cast; ring
  have h1re : ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv 1).re =
      c * Real.cos (Real.pi * θ) := by
    rw [h1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  have h1im : ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv 1).im =
      c * Real.sin (Real.pi * θ) := by
    rw [h1]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    ring
  have hIre : ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv Complex.I).re =
      -(c * Real.sin (Real.pi * θ)) := by
    rw [hI]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  have hIim : ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv Complex.I).im =
      c * Real.cos (Real.pi * θ) := by
    rw [hI]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    ring
  have hdet : Complex.realDet
      (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv.toLinearMap = c ^ 2 := by
    rw [Complex.realDet_def]
    change ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv 1).re *
        ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv Complex.I).im -
      ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv 1).im *
        ((Complex.UniversalCoverGL2Pos.scaledRotate θ c hc).linEquiv Complex.I).re = c ^ 2
    rw [h1re, h1im, hIre, hIim]
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * θ)
    nlinarith
  change (Real.sqrt (Complex.realDet _))⁻¹ •
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI _ =
    (Matrix.SpecialLinearGroup.rotation (-(Real.pi * θ)) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [hdet, Real.sqrt_sq hc.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply,
      LinearEquiv.coe_toLinearMap, Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      h1re, h1im, hIre, hIim, Real.cos_neg, Real.sin_neg] <;>
    field_simp [hc.ne']

/-- If `g : Complex.UniversalCoverGL2Pos` acts trivially on phases, then `gl2CoverToPSL2 g = 1`. -/
theorem gl2CoverToPSL2_eq_one_of_toUnits (g : Complex.UniversalCoverGL2Pos)
    (h : Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift g = 1) :
    gl2CoverToPSL2 g = 1 := by
  obtain ⟨c, hc, rfl⟩ := (Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_eq_one_iff g).mp h
  rw [gl2CoverToPSL2_scaledRotate]
  simp [Matrix.SpecialLinearGroup.rotation_zero]

/-- The canonical covering projection $\widetilde{\mathrm{PSL}}(2, \mathbb{R}) \to
\mathrm{PSL}(2, \mathbb{R})$. -/
noncomputable def toPSL2 : UniversalCoverPSL2 →* PSL(2, ℝ) where
  toFun γ := gl2CoverToPSL2 (Classical.choose γ.property)
  map_one' := gl2CoverToPSL2_eq_one_of_toUnits _ (Classical.choose_spec
      (1 : UniversalCoverPSL2).property)
  map_mul' γ₁ γ₂ := by
    have h1 := Classical.choose_spec γ₁.property
    have h2 := Classical.choose_spec γ₂.property
    have h12 := Classical.choose_spec (γ₁ * γ₂).property
    have hker : Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift
        ((Classical.choose (γ₁ * γ₂).property) *
          (Classical.choose γ₁.property * Classical.choose γ₂.property)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, h1, h2, h12, Subgroup.coe_mul, mul_inv_cancel]
    have hq := gl2CoverToPSL2_eq_one_of_toUnits _ hker
    rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at hq
    exact hq

/-- Compatibility of `toPSL2` with `ofGL2Cover`. -/
@[simp, grind =] theorem toPSL2_ofGL2Cover (g : Complex.UniversalCoverGL2Pos) :
    toPSL2 (ofGL2Cover g) = gl2CoverToPSL2 g := by
  have hspec := Classical.choose_spec (ofGL2Cover g).property
  have hker : Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift
      (Classical.choose (ofGL2Cover g).property * g⁻¹) = 1 := by
    rw [map_mul, map_inv, hspec, coe_ofGL2Cover, mul_inv_cancel]
  have hq := gl2CoverToPSL2_eq_one_of_toUnits _ hker
  rw [map_mul, map_inv, mul_inv_eq_one] at hq
  exact hq

/-- The covering projection `toPSL2 : UniversalCoverPSL2 →* PSL(2, ℝ)` is surjective. -/
theorem surjective_toPSL2 : Surjective toPSL2 := by
  intro q
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, hg⟩ := Complex.UniversalCoverGL2Pos.exists_lift_of_realDet_pos
    (sl2ToLinEquiv A) (by rw [realDet_sl2ToLinEquiv]; exact zero_lt_one)
  refine ⟨ofGL2Cover g, ?_⟩
  rw [toPSL2_ofGL2Cover]
  change (linEquivToSL2 g.linEquiv g.realDet_pos : PSL(2, ℝ)) = (A : PSL(2, ℝ))
  congr 1
  have hlin : linEquivToSL2 g.linEquiv g.realDet_pos =
      linEquivToSL2 (sl2ToLinEquiv A) (by rw [realDet_sl2ToLinEquiv]; exact zero_lt_one) := by
    apply Subtype.ext
    simp only [linEquivToSL2, hg]
  rw [hlin, linEquivToSL2_sl2ToLinEquiv]

private lemma gl2CoverToPSL2_eq_one_iff (g : Complex.UniversalCoverGL2Pos) :
    gl2CoverToPSL2 g = 1 ↔
      ∃ (k : ℤ) (c : ℝ) (hc : 0 < c), g = Complex.UniversalCoverGL2Pos.scaledRotate k c hc := by
  constructor
  · intro hg
    have hmk : (linEquivToSL2 g.linEquiv g.realDet_pos : PSL(2, ℝ)) =
        ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := hg
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hmk
    set s : ℝ := Real.sqrt (Complex.realDet g.linEquiv.toLinearMap)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr g.realDet_pos
    have hcirc : CircleDeg1Lift.toUnitAddCircleHomeo
        (Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift g) = 1 := by
      rcases hmk with hpos | hneg
      · have hmat : s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
            g.linEquiv.toLinearMap = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
          (congr_arg Subtype.val hpos).symm
        have hT : g.linEquiv.toLinearMap = s • LinearMap.id := by
          apply (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI).injective
          rw [map_smul, LinearMap.toMatrix_id]
          calc LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap
            _ = s • (s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
                  g.linEquiv.toLinearMap) := by
                rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
            _ = s • 1 := by rw [hmat]
        have hlin_eq : g.linEquiv =
            (Complex.UniversalCoverGL2Pos.scaledRotate ((0 : ℤ) : ℝ) s hs_pos).linEquiv := by
          ext z
          have hz := LinearMap.congr_fun hT z
          simpa [Complex.UniversalCoverGL2Pos.scaledRotate_linEquiv_apply,
            Complex.real_smul] using hz
        open Complex.UniversalCoverGL2Pos in
        rw [toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_of_linEquiv_eq hlin_eq]
        exact (Complex.UniversalCoverGL2Pos.toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_one_iff
          _).mpr ⟨0, s, hs_pos, rfl⟩
      · have hmat : s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
            g.linEquiv.toLinearMap = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          have h := (congr_arg Subtype.val hneg).symm
          have hneg' :
              -((linEquivToSL2 g.linEquiv g.realDet_pos : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := h
          calc s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap
            _ = (linEquivToSL2 g.linEquiv g.realDet_pos : Matrix (Fin 2) (Fin 2) ℝ) := rfl
            _ = -(-(linEquivToSL2 g.linEquiv g.realDet_pos : Matrix (Fin 2) (Fin 2) ℝ)) :=
                (neg_neg _).symm
            _ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hneg']
        have hT : g.linEquiv.toLinearMap = (-s) • LinearMap.id := by
          apply (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI).injective
          rw [map_smul, LinearMap.toMatrix_id]
          calc LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap
            _ = s • (s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
                  g.linEquiv.toLinearMap) := by
                rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
            _ = (-s) • 1 := by rw [hmat, smul_neg, neg_smul]
        have hlin_eq : g.linEquiv =
            (Complex.UniversalCoverGL2Pos.scaledRotate ((1 : ℤ) : ℝ) s hs_pos).linEquiv := by
          ext z
          have hz := LinearMap.congr_fun hT z
          rw [Complex.UniversalCoverGL2Pos.scaledRotate_linEquiv_apply]
          simp only [Int.cast_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
          simpa [Complex.real_smul] using hz
        open Complex.UniversalCoverGL2Pos in
        rw [toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_of_linEquiv_eq hlin_eq]
        exact (Complex.UniversalCoverGL2Pos.toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_one_iff
          _).mpr ⟨1, s, hs_pos, rfl⟩
    exact (Complex.UniversalCoverGL2Pos.toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_one_iff
      g).mp hcirc
  · rintro ⟨k, c, hc, rfl⟩
    rw [gl2CoverToPSL2_scaledRotate]
    have hrot : Matrix.SpecialLinearGroup.rotation (-(Real.pi * (k : ℝ))) =
        if Even k then (1 : SL(2, ℝ)) else (-1 : SL(2, ℝ)) := by
      apply Subtype.ext
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_rotation]
      have hsin : Real.sin (-(Real.pi * (k : ℝ))) = 0 := by
        rw [Real.sin_neg, mul_comm, Real.sin_int_mul_pi, neg_zero]
      have hcos : Real.cos (-(Real.pi * (k : ℝ))) = (-1 : ℝ) ^ k := by
        rw [Real.cos_neg, mul_comm, Real.cos_int_mul_pi]
      split_ifs with hev
      · have h1 : (-1 : ℝ) ^ k = 1 := hev.neg_one_zpow
        fin_cases i <;> fin_cases j <;> simp [hsin, hcos, h1]
      · have h1 : (-1 : ℝ) ^ k = -1 := by
          rcases Int.even_or_odd k with he | ho
          · exact absurd he hev
          · exact ho.neg_one_zpow
        fin_cases i <;> fin_cases j <;> simp [hsin, hcos, h1]
    rw [hrot]
    split_ifs
    · exact QuotientGroup.mk_one _
    · rw [Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]

/-- The kernel of `toPSL2 : UniversalCoverPSL2 →* PSL(2, ℝ)` is the cyclic central subgroup
`Subgroup.zpowers centralShift`. -/
theorem ker_toPSL2 : toPSL2.ker = Subgroup.zpowers centralShift := by
  ext γ
  obtain ⟨g, rfl⟩ := surjective_ofGL2Cover γ
  rw [MonoidHom.mem_ker, toPSL2_ofGL2Cover, gl2CoverToPSL2_eq_one_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, c, hc, rfl⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext; apply Units.ext; ext x
    rw [centralShift_zpow_apply, coe_ofGL2Cover,
      Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_apply,
      Complex.UniversalCoverGL2Pos.scaledRotate_phaseMap_apply]
  · rintro ⟨k, hk⟩
    have hshift : Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift
        (g * (Complex.UniversalCoverGL2Pos.rotate (k : ℝ))⁻¹) = 1 := by
      rw [map_mul, map_inv, Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_rotate]
      have hg : Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift g =
          CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)) := by
        have h1 : (ofGL2Cover g : Units CircleDeg1Lift) =
            ((centralShift ^ k : UniversalCoverPSL2) : Units CircleDeg1Lift) := by
          rw [← hk]
        rw [coe_ofGL2Cover] at h1
        rw [h1]
        apply Units.ext; ext x
        rw [centralShift_zpow_apply, CircleDeg1Lift.translate_apply, add_comm]
      rw [hg, mul_inv_cancel]
    obtain ⟨c, hc, hsc⟩ :=
      (Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_eq_one_iff _).mp hshift
    refine ⟨k, c, hc, ?_⟩
    have hg_eq : g = Complex.UniversalCoverGL2Pos.scaledRotate 0 c hc *
        Complex.UniversalCoverGL2Pos.rotate (k : ℝ) := eq_mul_of_mul_inv_eq hsc
    rw [hg_eq, Complex.UniversalCoverGL2Pos.rotate_def,
      Complex.UniversalCoverGL2Pos.scaledRotate_mul_scaledRotate]
    simp

/-- The circle projection `CircleDeg1Lift.toUnitAddCircleHomeo` restricted to `UniversalCoverPSL2`
has the exact same kernel `Subgroup.zpowers centralShift` as `toPSL2`. -/
theorem ker_toUnitAddCircleHomeo_restrict :
    (CircleDeg1Lift.toUnitAddCircleHomeo.comp UniversalCoverPSL2.subtype).ker =
      Subgroup.zpowers centralShift := by
  ext γ
  obtain ⟨g, rfl⟩ := surjective_ofGL2Cover γ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, coe_ofGL2Cover,
    Complex.UniversalCoverGL2Pos.toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_one_iff,
    ← gl2CoverToPSL2_eq_one_iff, ← toPSL2_ofGL2Cover, ← MonoidHom.mem_ker, ker_toPSL2]

/-- `toPSL2` sends `translate (Multiplicative.ofAdd θ)` to the projective rotation by `-π θ`. -/
theorem toPSL2_translate (θ : ℝ) :
    toPSL2 (translate (Multiplicative.ofAdd θ)) =
      (Matrix.SpecialLinearGroup.rotation (-(Real.pi * θ)) : PSL(2, ℝ)) := by
  rw [translate_def, toPSL2_ofGL2Cover, Complex.UniversalCoverGL2Pos.rotate_def]
  exact gl2CoverToPSL2_scaledRotate θ zero_lt_one

end UniversalCoverPSL2

end Dynamics

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The canonical faithful orientation-preserving circle action
`PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)` descended from `Dynamics.UniversalCoverPSL2`. -/
noncomputable def circleActionHom : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle) :=
  (QuotientGroup.lift _ (CircleDeg1Lift.toUnitAddCircleHomeo.comp
      Dynamics.UniversalCoverPSL2.subtype) (by
    intro γ hγ
    rw [Dynamics.UniversalCoverPSL2.ker_toPSL2,
      ← Dynamics.UniversalCoverPSL2.ker_toUnitAddCircleHomeo_restrict] at hγ
    exact hγ)).comp
    (QuotientGroup.quotientKerEquivOfSurjective Dynamics.UniversalCoverPSL2.toPSL2
      Dynamics.UniversalCoverPSL2.surjective_toPSL2).symm.toMonoidHom

/-- Compatibility of `circleActionHom` with `UniversalCoverPSL2.toPSL2` and
`CircleDeg1Lift.toUnitAddCircleHomeo`. -/
@[simp, grind =] theorem circleActionHom_toPSL2 (γ : Dynamics.UniversalCoverPSL2) :
    circleActionHom (Dynamics.UniversalCoverPSL2.toPSL2 γ) =
      CircleDeg1Lift.toUnitAddCircleHomeo (γ : Units CircleDeg1Lift) := by
  dsimp only [circleActionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hq : (QuotientGroup.quotientKerEquivOfSurjective Dynamics.UniversalCoverPSL2.toPSL2
      Dynamics.UniversalCoverPSL2.surjective_toPSL2).symm
      (Dynamics.UniversalCoverPSL2.toPSL2 γ) = QuotientGroup.mk γ := by
    apply (QuotientGroup.quotientKerEquivOfSurjective Dynamics.UniversalCoverPSL2.toPSL2
      Dynamics.UniversalCoverPSL2.surjective_toPSL2).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hq]
  rfl

/-- `Matrix.ProjectiveSpecialLinearGroup.circleActionHom` is injective. -/
theorem injective_circleActionHom : Injective circleActionHom := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨γ, rfl⟩ := Dynamics.UniversalCoverPSL2.surjective_toPSL2 q
  rw [circleActionHom_toPSL2] at hq
  have hmem : γ ∈ (CircleDeg1Lift.toUnitAddCircleHomeo.comp
      Dynamics.UniversalCoverPSL2.subtype).ker := hq
  rw [Dynamics.UniversalCoverPSL2.ker_toUnitAddCircleHomeo_restrict,
    ← Dynamics.UniversalCoverPSL2.ker_toPSL2] at hmem
  exact hmem

/-- Every element in the image of `circleActionHom` is an orientation-preserving circle
homeomorphism of `UnitAddCircle`. -/
theorem isOrientationPreserving_circleActionHom (q : PSL(2, ℝ)) :
    Dynamics.IsOrientationPreservingCircleHomeo (circleActionHom q) := by
  obtain ⟨γ, rfl⟩ := Dynamics.UniversalCoverPSL2.surjective_toPSL2 q
  rw [circleActionHom_toPSL2]
  exact CircleDeg1Lift.isOrientationPreservingCircleHomeo_toUnitAddCircleHomeo _

/-- On `rotation (-(π θ))`, `circleActionHom` acts as rotation by `θ` on `UnitAddCircle`. -/
theorem circleActionHom_rotation (θ : ℝ) (x : ℝ) :
    circleActionHom (Matrix.SpecialLinearGroup.rotation (-(Real.pi * θ)) : PSL(2, ℝ))
      (x : UnitAddCircle) = ((x + θ : ℝ) : UnitAddCircle) := by
  rw [← Dynamics.UniversalCoverPSL2.toPSL2_translate θ, circleActionHom_toPSL2,
    CircleDeg1Lift.toUnitAddCircleHomeo_coe, Dynamics.UniversalCoverPSL2.translate_ofAdd_apply]

end Matrix.ProjectiveSpecialLinearGroup

namespace Dynamics.UniversalCoverPSL2

/-- `PSL(2, ℝ)` is a simple group. -/
theorem isSimpleGroup_psl2Real : IsSimpleGroup PSL(2, ℝ) :=
  Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one (a := (2 : ℝ))
    (by norm_num) (by norm_num)

private lemma psl2Real_nonabelian :
    ∃ u r : PSL(2, ℝ), u * r ≠ r * u := by
  let u : PSL(2, ℝ) := Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1
  let r : PSL(2, ℝ) := (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : PSL(2, ℝ))
  refine ⟨u, r, fun heq ↦ ?_⟩
  have hact := congr_arg (fun q : PSL(2, ℝ) ↦ q • (OnePoint.infty : OnePoint ℝ)) heq
  have hur : (u * r) • (OnePoint.infty : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul]
    have hr : r • (OnePoint.infty : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
      rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
      simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hr, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_coe]
    norm_num
  have hru : (r * u) • (OnePoint.infty : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
    rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hur, hru] at hact
  exact (by norm_num : (1 : ℝ) ≠ 0) (OnePoint.coe_eq_coe.mp hact)

private lemma hom_psl2Real_eq_one_of_comm {A : Type*} [CommGroup A] (φ : PSL(2, ℝ) →* A) :
    φ = 1 := by
  have _ : IsSimpleGroup PSL(2, ℝ) := isSimpleGroup_psl2Real
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
  · exfalso
    have hinj : Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    obtain ⟨u, r, hne⟩ := psl2Real_nonabelian
    exact hne (hinj (by rw [map_mul, map_mul, mul_comm]))
  · apply MonoidHom.ext; intro q
    have hmem : q ∈ φ.ker := htop ▸ Subgroup.mem_top q
    exact MonoidHom.mem_ker.mp hmem

/-- Every homomorphism `UniversalCoverPSL2 →* Multiplicative ℤ` is trivial. -/
theorem hom_int_eq_one (f : UniversalCoverPSL2 →* Multiplicative ℤ) : f = 1 := by
  have htr : ∀ a : Multiplicative ℝ, f (translate a) = 1 := by
    intro a
    set m : ℤ := Multiplicative.toAdd (f (translate a))
    have hdiv : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ m := by
      intro n hn
      let b : Multiplicative ℝ := Multiplicative.ofAdd (Multiplicative.toAdd a / (n : ℝ))
      have hbn : b ^ n = a := Multiplicative.toAdd.injective (by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp [b, mul_div_cancel₀ _ hnR])
      have hfbn : f (translate b) ^ n = f (translate a) := by
        rw [← map_pow, ← map_pow, hbn]
      have hadd := congr_arg Multiplicative.toAdd hfbn
      simp only [toAdd_pow, nsmul_eq_mul] at hadd
      exact ⟨Multiplicative.toAdd (f (translate b)), hadd.symm⟩
    have hm0 : m = 0 := by
      by_contra hm
      have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
      have hdvd := hdiv (m.natAbs + 1) (by omega)
      have hle : m.natAbs + 1 ≤ m.natAbs :=
        Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
      omega
    exact Multiplicative.toAdd.injective (by simpa [m] using hm0)
  have hker : toPSL2.ker ≤ f.ker := by
    rw [ker_toPSL2, Subgroup.zpowers_le]
    exact htr (Multiplicative.ofAdd (1 : ℝ))
  let φ : PSL(2, ℝ) →* Multiplicative ℤ :=
    (QuotientGroup.lift _ f hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective toPSL2 surjective_toPSL2).symm.toMonoidHom
  have hφ1 : φ = 1 := hom_psl2Real_eq_one_of_comm φ
  ext γ
  have hγ : φ (toPSL2 γ) = f γ := by
    dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hq : (QuotientGroup.quotientKerEquivOfSurjective toPSL2 surjective_toPSL2).symm
        (toPSL2 γ) = QuotientGroup.mk γ := by
      apply (QuotientGroup.quotientKerEquivOfSurjective toPSL2 surjective_toPSL2).injective
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [hq]; rfl
  rw [← hγ, hφ1]; rfl

/-- Every homomorphism `UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ)` lands inside the orientation-preserving
subgroup `PaperLib.Homeomorph.orientationPreservingSubgroup ℝ`. -/
theorem mem_orientationPreservingSubgroup_of_hom (φ : UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ))
    (γ : UniversalCoverPSL2) :
    φ γ ∈ PaperLib.Homeomorph.orientationPreservingSubgroup ℝ := by
  let sgn : UniversalCoverPSL2 →* ℤˣ := (PaperLib.Homeomorph.orientationSignHom ℝ).comp φ
  have htr : ∀ a : Multiplicative ℝ, sgn (translate a) = 1 := by
    intro a
    let b : Multiplicative ℝ := Multiplicative.ofAdd (Multiplicative.toAdd a / 2)
    have hb2 : b ^ 2 = a := Multiplicative.toAdd.injective (by simp [b]; ring)
    rw [← hb2, map_pow, map_pow, Int.units_sq]
  have hker : toPSL2.ker ≤ sgn.ker := by
    rw [ker_toPSL2, Subgroup.zpowers_le]
    exact htr (Multiplicative.ofAdd (1 : ℝ))
  let ψ : PSL(2, ℝ) →* ℤˣ :=
    (QuotientGroup.lift _ sgn hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective toPSL2 surjective_toPSL2).symm.toMonoidHom
  have hψ1 : ψ = 1 := hom_psl2Real_eq_one_of_comm ψ
  have hsgn : sgn γ = 1 := by
    have hγ : ψ (toPSL2 γ) = sgn γ := by
      dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hq : (QuotientGroup.quotientKerEquivOfSurjective toPSL2 surjective_toPSL2).symm
          (toPSL2 γ) = QuotientGroup.mk γ := by
        apply (QuotientGroup.quotientKerEquivOfSurjective toPSL2 surjective_toPSL2).injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      rw [hq]; rfl
    rw [← hγ, hψ1]; rfl
  exact PaperLib.Homeomorph.mem_orientationPreservingSubgroup_iff.mpr
    ((PaperLib.Homeomorph.orientationSignHom_eq_one_iff (X := ℝ) (f := φ γ)).mp hsgn)

/-- `UniversalCoverPSL2` contains a nontrivial finitely generated subgroup admitting no nontrivial
homomorphism to `ℤ` (obtained by lifting the $(2, 3, 7)$ hyperbolic triangle group). -/
theorem exists_fg_nonIndicable_subgroup :
    ∃ K : Subgroup UniversalCoverPSL2,
      K.FG ∧ Nontrivial K ∧ ∀ f : K →* Multiplicative ℤ, f = 1 := by
  have hsum : (Real.pi / 2) + (Real.pi / 3) + (Real.pi / 7) < Real.pi := by
    nlinarith [Real.pi_pos]
  obtain ⟨t, _, hcosh⟩ := TauCeti.exists_pos_cosh_mul_sin_mul_sin_eq
    (α := Real.pi / 2) (β := Real.pi / 3) (γ := Real.pi / 7)
    (by positivity) (by positivity) (by positivity) hsum
  have hcosh' : Real.cosh t * (Real.sin (Real.pi / ((2 : ℕ) : ℝ)) *
      Real.sin (Real.pi / ((3 : ℕ) : ℝ))) =
      Real.cos (Real.pi / ((2 : ℕ) : ℝ)) * Real.cos (Real.pi / ((3 : ℕ) : ℝ)) +
        Real.cos (Real.pi / ((7 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_ofNat] using hcosh
  let ρ := TauCeti.TriangleGroup.pslRep (a := 2) (b := 3) (c := 7) t
    (by omega) (by omega) (by omega) hcosh'
  obtain ⟨gx, hgx⟩ := surjective_toPSL2 (ρ (TauCeti.TriangleGroup.x 2 3 7))
  obtain ⟨gy, hgy⟩ := surjective_toPSL2 (ρ (TauCeti.TriangleGroup.y 2 3 7))
  classical
  let s : Finset UniversalCoverPSL2 := {gx, gy, centralShift}
  let K : Subgroup UniversalCoverPSL2 := Subgroup.closure (s : Set UniversalCoverPSL2)
  have hKfg : K.FG := (Subgroup.fg_iff K).mpr ⟨(s : Set UniversalCoverPSL2), rfl, s.finite_toSet⟩
  have hKnontriv : Nontrivial K := by
    refine ⟨⟨centralShift, Subgroup.subset_closure (by simp [s])⟩, 1, ?_⟩
    intro heq
    have h0 := congr_arg (fun γ : K ↦ ((γ.val : Units CircleDeg1Lift) : CircleDeg1Lift) 0) heq
    change (0 : ℝ) + 1 = 0 at h0
    linarith
  refine ⟨K, hKfg, hKnontriv, fun f ↦ ?_⟩
  let xK : K := ⟨gx, Subgroup.subset_closure (by simp [s])⟩
  let yK : K := ⟨gy, Subgroup.subset_closure (by simp [s])⟩
  let τK : K := ⟨centralShift, Subgroup.subset_closure (by simp [s])⟩
  have hx2 : gx ^ 2 ∈ Subgroup.zpowers centralShift := by
    rw [← ker_toPSL2, MonoidHom.mem_ker, map_pow, hgx, ← map_pow,
      TauCeti.TriangleGroup.x_pow, map_one]
  have hy3 : gy ^ 3 ∈ Subgroup.zpowers centralShift := by
    rw [← ker_toPSL2, MonoidHom.mem_ker, map_pow, hgy, ← map_pow,
      TauCeti.TriangleGroup.y_pow, map_one]
  have hxy7 : (gy * gx) ^ 7 ∈ Subgroup.zpowers centralShift := by
    rw [← ker_toPSL2, MonoidHom.mem_ker, map_pow, map_mul, hgy, hgx]
    have hz := TauCeti.TriangleGroup.pslRep_z (a := 2) (b := 3) (c := 7) t
      (by omega) (by omega) (by omega) hcosh'
    have hz7 : (ρ (TauCeti.TriangleGroup.z 2 3 7)) ^ 7 = 1 := by
      rw [← map_pow, TauCeti.TriangleGroup.z_pow, map_one]
    have hρx := TauCeti.TriangleGroup.pslRep_x (a := 2) (b := 3) (c := 7) t
      (by omega) (by omega) (by omega) hcosh'
    have hρy := TauCeti.TriangleGroup.pslRep_y (a := 2) (b := 3) (c := 7) t
      (by omega) (by omega) (by omega) hcosh'
    rw [hρx, hρy]
    rw [hz, inv_pow, inv_eq_one] at hz7
    exact hz7
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hx2
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hy3
  obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp hxy7
  have hne_rel : 21 * a + 14 * b ≠ 6 * c := by
    intro hrel
    have ha_even : 2 ∣ a := by omega
    obtain ⟨k, rfl⟩ := ha_even
    have hsq : (gx * centralShift ^ (-k)) ^ 2 = 1 := by
      have hcomm : Commute gx (centralShift ^ (-k)) :=
        (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center _)
          centralShift_mem_center (-k)) gx)
      rw [hcomm.mul_pow, ← ha, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add]
      have hexp : 2 * k + -k * (2 : ℕ) = 0 := by omega
      rw [hexp, zpow_zero]
    have h1 : gx * centralShift ^ (-k) = 1 := by
      apply injective_toHomeomorphHom
      rw [map_one]
      exact (PaperLib.Homeomorph.pow_eq_one_iff_of_mem_orientationPreservingSubgroup
        (toHomeomorphHom_mem_orientationPreserving _) (by norm_num : (2 : ℕ) ≠ 0)).mp
        (by rw [← map_pow, hsq, map_one])
    have hgx1 : toPSL2 gx = 1 := by
      have hmem : gx ∈ toPSL2.ker := by
        rw [ker_toPSL2, Subgroup.mem_zpowers_iff]
        refine ⟨k, ?_⟩
        have hinv : gx = (centralShift ^ (-k))⁻¹ := eq_inv_of_mul_eq_one_left h1
        rw [hinv, _root_.zpow_neg, inv_inv]
      exact hmem
    rw [hgx, TauCeti.TriangleGroup.pslRep_x] at hgx1
    have hmk : (Matrix.SpecialLinearGroup.conjRotation (Real.pi / ((2 : ℕ) : ℝ)) 0 : PSL(2, ℝ)) =
        ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := hgx1
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hmk
    have htr0 : ((Matrix.SpecialLinearGroup.conjRotation (Real.pi / ((2 : ℕ) : ℝ)) 0 : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_conjRotation]
      simp [Real.cos_pi_div_two]
    rcases hmk with hpos | hneg
    · have h00 := congr_arg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hpos
      rw [htr0] at h00
      simp at h00
    · have h00 := congr_arg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hneg
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, htr0] at h00
      simp at h00
  set X : ℤ := Multiplicative.toAdd (f xK)
  set Y : ℤ := Multiplicative.toAdd (f yK)
  set T : ℤ := Multiplicative.toAdd (f τK)
  have hrel1 : 2 * X = a * T := by
    have hK : xK ^ 2 = τK ^ a := Subtype.ext (by simpa [xK, τK] using ha.symm)
    have hf := congr_arg (fun u ↦ Multiplicative.toAdd (f u)) hK
    simp only [map_pow, map_zpow, toAdd_pow, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul,
      Nat.cast_ofNat] at hf
    exact hf
  have hrel2 : 3 * Y = b * T := by
    have hK : yK ^ 3 = τK ^ b := Subtype.ext (by simpa [yK, τK] using hb.symm)
    have hf := congr_arg (fun u ↦ Multiplicative.toAdd (f u)) hK
    simp only [map_pow, map_zpow, toAdd_pow, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul,
      Nat.cast_ofNat] at hf
    exact hf
  have hrel3 : 7 * (Y + X) = c * T := by
    have hK : (yK * xK) ^ 7 = τK ^ c := Subtype.ext (by simpa [xK, yK, τK] using hc.symm)
    have hf := congr_arg (fun u ↦ Multiplicative.toAdd (f u)) hK
    simp only [map_pow, map_mul, map_zpow, toAdd_pow, toAdd_mul, toAdd_zpow, nsmul_eq_mul,
      zsmul_eq_mul, Nat.cast_ofNat] at hf
    exact hf
  have hT0 : T = 0 := by
    have hprod : (21 * a + 14 * b - 6 * c) * T = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne_rel)
  have hX0 : X = 0 := by rw [hT0, mul_zero] at hrel1; omega
  have hY0 : Y = 0 := by rw [hT0, mul_zero] at hrel2; omega
  have hle : K ≤ (MonoidHom.ker f).map K.subtype := by
    change Subgroup.closure (s : Set UniversalCoverPSL2) ≤ _
    rw [Subgroup.closure_le]
    intro γ hγ
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl | rfl
    · exact ⟨xK, Multiplicative.toAdd.injective (by simpa [X] using hX0), rfl⟩
    · exact ⟨yK, Multiplicative.toAdd.injective (by simpa [Y] using hY0), rfl⟩
    · exact ⟨τK, Multiplicative.toAdd.injective (by simpa [T] using hT0), rfl⟩
  ext ⟨γ, hγ⟩
  obtain ⟨⟨γ', hγ'⟩, hker, hval⟩ := hle hγ
  have heq : (⟨γ, hγ⟩ : K) = ⟨γ', hγ'⟩ := Subtype.ext hval.symm
  rw [heq]
  exact hker

/-- Concrete non-abelian witness in `UniversalCoverPSL2`: `toPSL2` maps two elements to
non-commuting elements of `PSL(2, ℝ)`, hence `UniversalCoverPSL2` is non-abelian. -/
theorem nonabelian_witness :
    ∃ γ₁ γ₂ : UniversalCoverPSL2, γ₁ * γ₂ ≠ γ₂ * γ₁ := by
  obtain ⟨u, r, hne⟩ := psl2Real_nonabelian
  obtain ⟨γ₁, hγ₁⟩ := surjective_toPSL2 u
  obtain ⟨γ₂, hγ₂⟩ := surjective_toPSL2 r
  refine ⟨γ₁, γ₂, fun hcomm ↦ hne ?_⟩
  rw [← hγ₁, ← hγ₂, ← map_mul, ← map_mul, hcomm]

end Dynamics.UniversalCoverPSL2
