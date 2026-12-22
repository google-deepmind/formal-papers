/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert.Kernels
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.ShiftConjugation

/-!
# Hilbert Hardy Space $H^2(\mathbb{C}_+)$: Multipliers, Toeplitz Operators, and Model Spaces

This module re-exports the Cayley transform (`HalfPlaneHilbert.Basic`) and reproducing/derivative
kernels (`HalfPlaneHilbert.Kernels`) on `Hardy.HalfPlaneHardy`, and develops:

1. The $L^\infty$ Cayley isometric star-algebra isomorphism `Hardy.cayleyLinfEquiv`, half-plane
   multipliers `Hardy.halfPlaneMultiplierAlgebra`, inner multipliers
   `Hardy.IsHalfPlaneInnerMultiplier`, Toeplitz operators `Hardy.halfPlaneToeplitz`, and model
   spaces `Hardy.halfPlaneModelSpace`, intertwined with `TauCeti.HardySpace`.
2. The exponential inner multiplier `Hardy.halfPlaneExpInner` ($y \mapsto e^{-i \delta y}$),
   its disc singular inner counterpart `Hardy.diskExpInner`
   ($z \mapsto \exp(-\delta (1 - z)/(1 + z))$), and `Hardy.halfPlaneCayleyInner`
   ($y \mapsto (1 - i y)/(1 + i y)$).
3. Positive and negative witnesses on nontrivial carriers.

## Main declarations

- $L^\infty$ Cayley isomorphism, multipliers, Toeplitz operators, and model spaces:
  `Hardy.cayleyLinfEquiv`, `Hardy.cayleyLinfEquiv_ae`, `Hardy.cayleyLinfEquiv_symm_ae`,
  `Hardy.cayleyLinfEquiv_mul`, `Hardy.cayleyLinfEquiv_star`, `Hardy.cayleyLinfEquiv_one`,
  `Hardy.cayleyL2Equiv_smul`, `Hardy.halfPlaneMultiplierAlgebra`,
  `Hardy.IsHalfPlaneInnerMultiplier`, `Hardy.halfPlaneToeplitz`,
  `Hardy.halfPlaneModelSpace`, `Hardy.adjoint_halfPlaneToeplitz`,
  `Hardy.norm_halfPlaneToeplitz`,
  `Hardy.isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier`.
- Exponential and Cayley inner multipliers:
  `Hardy.halfPlaneExpInner`, `Hardy.diskExpInner`,
  `Hardy.isHalfPlaneInnerMultiplier_halfPlaneExpInner`,
  `Hardy.halfPlaneFunction_halfPlaneToeplitz_halfPlaneExpInner`,
  `Hardy.cayleyLinfEquiv_symm_halfPlaneExpInner`, `Hardy.halfPlaneCayleyInner`,
  `Hardy.cayleyLinfEquiv_symm_halfPlaneCayleyInner`.
- Positive and negative witnesses:
  `Hardy.nontrivial_halfPlaneHardy`, `Hardy.halfPlaneRationalPower_zero_ne_zero`,
  `Hardy.exists_not_mem_halfPlaneHardySubmodule`,
  `Hardy.not_isHalfPlaneInnerMultiplier_zero`,
  `Hardy.not_isHalfPlaneInnerMultiplier_halfPlaneExpInner_neg`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Real

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private def radialSeqM (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeqM_pos (n : ℕ) : 0 < radialSeqM n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeqM]; linarith

private lemma radialSeqM_lt_one (n : ℕ) : radialSeqM n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeqM : Tendsto radialSeqM atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-! ### $L^\infty$ Cayley Isomorphism, Multipliers, Toeplitz Operators, and Model Spaces -/

section MultipliersAndModelSpaces

private lemma eLpNormEssSup_comp_cayleyRealToCircle (f : UnitAddCircle → ℂ) :
    eLpNormEssSup (fun y : ℝ ↦ f (cayleyRealToCircle y)) (volume : Measure ℝ) =
      eLpNormEssSup f μT :=
  le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (ae_comp_cayleyRealToCircle_iff.mpr
    ae_le_eLpNormEssSup)) (eLpNormEssSup_le_of_ae_eNorm_bound
    (ae_comp_cayleyRealToCircle_iff.mp ae_le_eLpNormEssSup))

private lemma aestronglyMeasurable_comp_cayleyRealToCircle' {f : UnitAddCircle → ℂ}
    (hf : AEStronglyMeasurable f μT) :
    AEStronglyMeasurable (fun y : ℝ ↦ f (cayleyRealToCircle y)) (volume : Measure ℝ) :=
  let ⟨f₀, hf₀, hfeq⟩ := hf
  ⟨fun y ↦ f₀ (cayleyRealToCircle y), hf₀.comp_measurable measurable_cayleyRealToCircle,
    ae_comp_cayleyRealToCircle_iff.mpr hfeq⟩

private lemma aestronglyMeasurable_comp_cayleyBoundaryToReal' {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun t : UnitAddCircle ↦ g (cayleyBoundaryToReal t)) μT :=
  let ⟨g₀, hg₀, hgeq⟩ := hg
  ⟨fun t ↦ g₀ (cayleyBoundaryToReal t), hg₀.comp_measurable measurable_cayleyBoundaryToReal,
    ae_comp_cayleyBoundaryToReal_iff.mpr hgeq⟩

private lemma memLp_top_comp_cayleyRealToCircle (a : LinfT) :
    MemLp (fun y : ℝ ↦ a (cayleyRealToCircle y)) ∞ (volume : Measure ℝ) := by
  have hm := aestronglyMeasurable_comp_cayleyRealToCircle' (Lp.aestronglyMeasurable a)
  rw [memLp_exponent_top hm, eLpNormEssSup_comp_cayleyRealToCircle,
    ← eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
  exact Lp.eLpNorm_lt_top a

private lemma memLp_top_comp_cayleyBoundaryToReal (b : LinfR) :
    MemLp (fun t : UnitAddCircle ↦ b (cayleyBoundaryToReal t)) ∞ μT := by
  have hm := aestronglyMeasurable_comp_cayleyBoundaryToReal' (Lp.aestronglyMeasurable b)
  rw [memLp_exponent_top hm, ← eLpNormEssSup_comp_cayleyRealToCircle]
  simp only [cayleyBoundaryToReal_cayleyRealToCircle]
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
  exact Lp.eLpNorm_lt_top b

private def cayleyLinfFwd (a : LinfT) : LinfR := (memLp_top_comp_cayleyRealToCircle a).toLp _

private def cayleyLinfInv (b : LinfR) : LinfT := (memLp_top_comp_cayleyBoundaryToReal b).toLp _

private lemma cayleyLinfFwd_ae (a : LinfT) :
    (cayleyLinfFwd a : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ a (cayleyRealToCircle y) :=
  (memLp_top_comp_cayleyRealToCircle a).coeFn_toLp

private lemma cayleyLinfInv_ae (b : LinfR) :
    (cayleyLinfInv b : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t : UnitAddCircle ↦ b (cayleyBoundaryToReal t) :=
  (memLp_top_comp_cayleyBoundaryToReal b).coeFn_toLp

/-- The Cayley $L^\infty$ isometric isomorphism
$L^\infty(\mathbb{T}, m) \simeq_{\ell_i} L^\infty(\mathbb{R}, \mathrm{d}y)$ given almost
everywhere by pullback along `cayleyRealToCircle` and `cayleyBoundaryToReal`. -/
def cayleyLinfEquiv :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ ∞ (volume : Measure ℝ) where
  toFun := cayleyLinfFwd
  invFun := cayleyLinfInv
  map_add' a₁ a₂ := Lp.ext (by
    filter_upwards [cayleyLinfFwd_ae (a₁ + a₂), Lp.coeFn_add (cayleyLinfFwd a₁) (cayleyLinfFwd a₂),
      cayleyLinfFwd_ae a₁, cayleyLinfFwd_ae a₂,
      ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_add a₁ a₂)] with y h12 hadd h1 h2 hc
    simp only [h12, hadd, Pi.add_apply, h1, h2, hc])
  map_smul' c a := Lp.ext (by
    filter_upwards [cayleyLinfFwd_ae (c • a), Lp.coeFn_smul c (cayleyLinfFwd a), cayleyLinfFwd_ae a,
      ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_smul c a)] with y hca hsm ha hc
    simp only [hca, hsm, RingHom.id_apply, Pi.smul_apply, ha, hc])
  left_inv a := Lp.ext (by
    filter_upwards [cayleyLinfInv_ae (cayleyLinfFwd a),
      ae_comp_cayleyBoundaryToReal_iff.mpr (cayleyLinfFwd_ae a),
      ae_ne_half_haarAddCircle] with t ht hfwd hne
    rw [ht, hfwd, cayleyRealToCircle_cayleyBoundaryToReal hne])
  right_inv b := Lp.ext (by
    filter_upwards [cayleyLinfFwd_ae (cayleyLinfInv b),
      ae_comp_cayleyRealToCircle_iff.mpr (cayleyLinfInv_ae b)] with y hy hinv
    rw [hy, hinv, cayleyBoundaryToReal_cayleyRealToCircle])
  norm_map' a := by
    change ‖cayleyLinfFwd a‖ = ‖a‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
      eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
      eLpNormEssSup_congr_ae (cayleyLinfFwd_ae a), eLpNormEssSup_comp_cayleyRealToCircle]

/-- Almost-everywhere formula for `Hardy.cayleyLinfEquiv`. -/
theorem cayleyLinfEquiv_ae (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (cayleyLinfEquiv a : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ a (cayleyRealToCircle y) :=
  cayleyLinfFwd_ae a

/-- Almost-everywhere formula for `Hardy.cayleyLinfEquiv.symm`. -/
theorem cayleyLinfEquiv_symm_ae (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    (cayleyLinfEquiv.symm b : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ b (cayleyBoundaryToReal t) :=
  cayleyLinfInv_ae b

/-- `cayleyLinfEquiv` preserves $L^\infty$ multiplication. -/
@[simp] theorem cayleyLinfEquiv_mul (a₁ a₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    cayleyLinfEquiv (a₁ * a₂) = cayleyLinfEquiv a₁ * cayleyLinfEquiv a₂ := Lp.ext (by
  filter_upwards [cayleyLinfEquiv_ae (a₁ * a₂),
    Lp.coeFn_mul (cayleyLinfEquiv a₁) (cayleyLinfEquiv a₂),
    cayleyLinfEquiv_ae a₁, cayleyLinfEquiv_ae a₂,
    ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_mul a₁ a₂)] with y h12 hmul h1 h2 hc
  simp only [h12, hmul, Pi.mul_apply, h1, h2, hc])

/-- `cayleyLinfEquiv` preserves the star involution. -/
@[simp] theorem cayleyLinfEquiv_star (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    cayleyLinfEquiv (star a) = star (cayleyLinfEquiv a) := Lp.ext (by
  filter_upwards [cayleyLinfEquiv_ae (star a), Lp.coeFn_star (cayleyLinfEquiv a),
    cayleyLinfEquiv_ae a, ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_star a)] with y hs hst ha hc
  simp only [hs, hst, Pi.star_apply, ha, hc])

/-- `cayleyLinfEquiv` preserves the multiplicative unit $1$. -/
@[simp] theorem cayleyLinfEquiv_one :
    cayleyLinfEquiv (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      (1 : Lp ℂ ∞ (volume : Measure ℝ)) := Lp.ext (by
  filter_upwards [cayleyLinfEquiv_ae 1, Lp.coeFn_one (E := ℂ) (μ := volume),
    ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_one (E := ℂ) (μ := μT))] with y h1 ho hc
  simp only [h1, ho, hc, Pi.one_apply])

/-- `cayleyLinfEquiv.symm` preserves $L^\infty$ multiplication. -/
@[simp] theorem cayleyLinfEquiv_symm_mul (b₁ b₂ : Lp ℂ ∞ (volume : Measure ℝ)) :
    cayleyLinfEquiv.symm (b₁ * b₂) = cayleyLinfEquiv.symm b₁ * cayleyLinfEquiv.symm b₂ := by
  apply cayleyLinfEquiv.injective
  simp only [cayleyLinfEquiv_mul, LinearIsometryEquiv.apply_symm_apply]

/-- `cayleyLinfEquiv.symm` preserves the star involution. -/
@[simp] theorem cayleyLinfEquiv_symm_star (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    cayleyLinfEquiv.symm (star b) = star (cayleyLinfEquiv.symm b) := by
  apply cayleyLinfEquiv.injective
  simp only [cayleyLinfEquiv_star, LinearIsometryEquiv.apply_symm_apply]

/-- `cayleyLinfEquiv.symm` preserves $1$. -/
@[simp] theorem cayleyLinfEquiv_symm_one :
    cayleyLinfEquiv.symm (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
      (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  apply cayleyLinfEquiv.injective
  simp only [cayleyLinfEquiv_one, LinearIsometryEquiv.apply_symm_apply]

/-- `cayleyL2Equiv` intertwines $L^\infty$ multiplication on the circle and the real line. -/
theorem cayleyL2Equiv_smul (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    cayleyL2Equiv (a • h) = cayleyLinfEquiv a • cayleyL2Equiv h := Lp.ext (by
  filter_upwards [cayleyL2Equiv_ae (a • h),
    Lp.coeFn_lpSMul (r := 2) (cayleyLinfEquiv a) (cayleyL2Equiv h),
    cayleyLinfEquiv_ae a, cayleyL2Equiv_ae h,
    ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_lpSMul (r := 2) a h)] with y h1 h2 ha hh hc
  rw [h1, h2]
  change (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
      ((a • h) (cayleyRealToCircle y)) = (cayleyLinfEquiv a y) • (cayleyL2Equiv h y)
  rw [hc]
  change (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
      (a (cayleyRealToCircle y) • h (cayleyRealToCircle y)) =
    (cayleyLinfEquiv a y) • (cayleyL2Equiv h y)
  rw [ha, hh, smul_eq_mul, smul_eq_mul]; ring)

/-- `cayleyL2Equiv` intertwines `Lp.multiplicationOperator`. -/
theorem cayleyL2Equiv_multiplicationOperator (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    cayleyL2Equiv (Lp.multiplicationOperator a h) =
      Lp.multiplicationOperator (cayleyLinfEquiv a) (cayleyL2Equiv h) := by
  rw [Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, cayleyL2Equiv_smul]

/-- The half-plane $H^\infty(\mathbb{C}_+)$ multiplier algebra: essentially bounded symbols on
$\mathbb{R}$ whose multiplication operators preserve `Hardy.halfPlaneHardySubmodule`. -/
def halfPlaneMultiplierAlgebra : Subalgebra ℂ (Lp ℂ ∞ (volume : Measure ℝ)) where
  carrier := {b | Set.MapsTo (Lp.multiplicationOperator (E := ℂ) b)
    (halfPlaneHardySubmodule : Set L2R) (halfPlaneHardySubmodule : Set L2R)}
  add_mem' ha hb f hf := by
    change Lp.multiplicationOperator (_ + _) f ∈ halfPlaneHardySubmodule
    rw [Lp.multiplicationOperator_add]
    exact halfPlaneHardySubmodule.add_mem (ha hf) (hb hf)
  mul_mem' ha hb f hf := by
    rw [← Lp.multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.comp_apply]
    exact ha (hb hf)
  algebraMap_mem' c f hf := by
    change Lp.multiplicationOperator (algebraMap ℂ (Lp ℂ ∞ (volume : Measure ℝ)) c) f ∈
      halfPlaneHardySubmodule
    rw [Lp.multiplicationOperator_algebraMap]
    exact halfPlaneHardySubmodule.smul_mem c hf

/-- Membership in `Hardy.halfPlaneMultiplierAlgebra` is equivalent to membership of the Cayley
pullback in `TauCeti.hardyMultiplierAlgebra`. -/
@[simp, grind =]
theorem mem_halfPlaneMultiplierAlgebra_iff (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    b ∈ halfPlaneMultiplierAlgebra ↔ cayleyLinfEquiv.symm b ∈ hardyMultiplierAlgebra := by
  have hL : b ∈ halfPlaneMultiplierAlgebra ↔ Set.MapsTo (Lp.multiplicationOperator (E := ℂ) b)
      (halfPlaneHardySubmodule : Set L2R) (halfPlaneHardySubmodule : Set L2R) := Iff.rfl
  have hR : cayleyLinfEquiv.symm b ∈ hardyMultiplierAlgebra ↔
      Set.MapsTo (Lp.multiplicationOperator (E := ℂ) (cayleyLinfEquiv.symm b))
        (hardySubmodule : Set L2T) (hardySubmodule : Set L2T) := by
    rw [mem_hardyMultiplierAlgebra_iff, ← mapsTo_multiplicationOperator_hardySubmodule_iff]
  rw [hL, hR]
  constructor
  · intro hb h hh
    have hmem := hb ((cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff h).mpr hh)
    have hcomm := cayleyL2Equiv_multiplicationOperator (cayleyLinfEquiv.symm b) h
    rw [LinearIsometryEquiv.apply_symm_apply] at hcomm
    rw [← hcomm] at hmem
    exact (cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff _).mp hmem
  · intro hb g hg
    have hmem := hb ((mem_halfPlaneHardySubmodule_iff g).mp hg)
    have hcomm :=
      cayleyL2Equiv_multiplicationOperator (cayleyLinfEquiv.symm b) (cayleyL2Equiv.symm g)
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at hcomm
    rw [← hcomm]
    exact (cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff _).mpr hmem

/-- `halfPlaneMultiplierAlgebra` is a closed subalgebra of $L^\infty(\mathbb{R})$. -/
theorem isClosed_halfPlaneMultiplierAlgebra :
    IsClosed (halfPlaneMultiplierAlgebra : Set (Lp ℂ ∞ (volume : Measure ℝ))) := by
  have hpre : (halfPlaneMultiplierAlgebra : Set LinfR) =
      cayleyLinfEquiv.symm ⁻¹' (hardyMultiplierAlgebra : Set LinfT) := by
    ext b; exact mem_halfPlaneMultiplierAlgebra_iff b
  rw [hpre]
  exact isClosed_hardyMultiplierAlgebra.preimage cayleyLinfEquiv.symm.continuous

/-- `Hardy.halfPlaneMultiplierAlgebra` is complete. -/
instance instCompleteSpaceHalfPlaneMultiplierAlgebra :
    CompleteSpace halfPlaneMultiplierAlgebra :=
  isClosed_halfPlaneMultiplierAlgebra.completeSpace_coe

/-- An essentially bounded symbol $b \in L^\infty(\mathbb{R})$ is a *half-plane inner multiplier*
if $b \in H^\infty(\mathbb{C}_+)$ and $\|b(y)\| = 1$ for almost every $y \in \mathbb{R}$. -/
def IsHalfPlaneInnerMultiplier (b : Lp ℂ ∞ (volume : Measure ℝ)) : Prop :=
  b ∈ halfPlaneMultiplierAlgebra ∧ ∀ᵐ y : ℝ ∂volume, ‖b y‖ = 1

/-- Explicit definitional formula for `Hardy.IsHalfPlaneInnerMultiplier`. -/
theorem isHalfPlaneInnerMultiplier_def (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    IsHalfPlaneInnerMultiplier b =
      (b ∈ halfPlaneMultiplierAlgebra ∧ ∀ᵐ y : ℝ ∂volume, ‖b y‖ = 1) := by rfl

/-- `IsHalfPlaneInnerMultiplier` corresponds exactly to `IsInnerMultiplier` via
`cayleyLinfEquiv.symm`. -/
@[simp, grind =]
theorem isHalfPlaneInnerMultiplier_iff (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    IsHalfPlaneInnerMultiplier b ↔ IsInnerMultiplier (cayleyLinfEquiv.symm b) := by
  rw [isHalfPlaneInnerMultiplier_def, isInnerMultiplier_iff, mem_halfPlaneMultiplierAlgebra_iff]
  refine and_congr_right fun _ ↦ ?_
  have hae : (∀ᵐ t : UnitAddCircle ∂μT, ‖(cayleyLinfEquiv.symm b) t‖ = 1) ↔
      ∀ᵐ t : UnitAddCircle ∂μT, ‖b (cayleyBoundaryToReal t)‖ = 1 :=
    eventually_congr ((cayleyLinfEquiv_symm_ae b).mono fun _ ht ↦ by rw [ht])
  rw [hae]
  exact (ae_comp_cayleyBoundaryToReal_iff (Q := fun y ↦ ‖b y‖ = 1)).symm

/-- The half-plane Toeplitz operator $T_b : H^2(\mathbb{C}_+) \to H^2(\mathbb{C}_+)$ associated
to an essentially bounded symbol $b \in L^\infty(\mathbb{R})$. -/
def halfPlaneToeplitz (b : Lp ℂ ∞ (volume : Measure ℝ)) : HalfPlaneHardy →L[ℂ] HalfPlaneHardy :=
  halfPlaneHardySubmodule.orthogonalProjectionOnto ∘L Lp.multiplicationOperator b ∘L
    halfPlaneHardySubmodule.subtypeL

/-- Explicit definitional formula for `Hardy.halfPlaneToeplitz`. -/
theorem halfPlaneToeplitz_def (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    halfPlaneToeplitz b = halfPlaneHardySubmodule.orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator b ∘L halfPlaneHardySubmodule.subtypeL := by rfl

/-- `cayleyHardyEquiv` intertwines `TauCeti.toeplitz` and `Hardy.halfPlaneToeplitz`. -/
theorem halfPlaneToeplitz_cayleyHardyEquiv (b : Lp ℂ ∞ (volume : Measure ℝ)) (h : HardySpace) :
    halfPlaneToeplitz b (cayleyHardyEquiv h) =
      cayleyHardyEquiv (toeplitz (cayleyLinfEquiv.symm b) h) := by
  rw [halfPlaneToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, coe_cayleyHardyEquiv]
  have hcomm := cayleyL2Equiv_multiplicationOperator (cayleyLinfEquiv.symm b) h
  rw [LinearIsometryEquiv.apply_symm_apply] at hcomm
  rw [← hcomm, orthogonalProjectionOnto_halfPlaneHardySubmodule_cayleyL2Equiv, toeplitz_apply]
  rfl

/-- Conjugation form of Toeplitz intertwining. -/
theorem halfPlaneToeplitz_apply (b : Lp ℂ ∞ (volume : Measure ℝ)) (g : HalfPlaneHardy) :
    halfPlaneToeplitz b g =
      cayleyHardyEquiv (toeplitz (cayleyLinfEquiv.symm b) (cayleyHardyEquiv.symm g)) := by
  have h := halfPlaneToeplitz_cayleyHardyEquiv b (cayleyHardyEquiv.symm g)
  rwa [LinearIsometryEquiv.apply_symm_apply] at h

/-- For an analytic symbol $b \in H^\infty(\mathbb{C}_+)$, `halfPlaneToeplitz b` acts as
pointwise multiplication in `L²(ℝ)`. -/
theorem coe_halfPlaneToeplitz_of_mem {b : Lp ℂ ∞ (volume : Measure ℝ)}
    (hb : b ∈ halfPlaneMultiplierAlgebra) (g : HalfPlaneHardy) :
    (halfPlaneToeplitz b g : Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.multiplicationOperator b (g : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [halfPlaneToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ← Submodule.starProjection_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (hb g.property)

/-- For an analytic symbol $b \in H^\infty(\mathbb{C}_+)$, `halfPlaneToeplitz b` multiplies
`halfPlaneFunction` by the holomorphic disc multiplier `(toeplitz (V⁻¹ b) e₀)((1 - s)/(1 + s))`. -/
theorem halfPlaneFunction_halfPlaneToeplitz_of_mem {b : Lp ℂ ∞ (volume : Measure ℝ)}
    (hb : b ∈ halfPlaneMultiplierAlgebra) (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz b g).halfPlaneFunction s =
      (toeplitz (cayleyLinfEquiv.symm b) (hardyBasis 0)).diskFunction (cayleyHalfPlaneToDisk s) *
        g.halfPlaneFunction s := by
  rw [halfPlaneToeplitz_apply, HalfPlaneHardy.halfPlaneFunction_cayleyHardyEquiv,
    diskFunction_toeplitz_apply ((mem_halfPlaneMultiplierAlgebra_iff b).mp hb) _
      (norm_cayleyHalfPlaneToDisk_lt_one hs),
    HalfPlaneHardy.halfPlaneFunction_def]
  ring

/-- The adjoint of `halfPlaneToeplitz b` is `halfPlaneToeplitz (star b)`. -/
@[simp]
theorem adjoint_halfPlaneToeplitz (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    ContinuousLinearMap.adjoint (halfPlaneToeplitz b) = halfPlaneToeplitz (star b) := by
  rw [halfPlaneToeplitz_def, halfPlaneToeplitz_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, Lp.adjoint_multiplicationOperator,
    ContinuousLinearMap.comp_assoc]

/-- The operator norm of `halfPlaneToeplitz b` equals `‖b‖`. -/
theorem norm_halfPlaneToeplitz (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    ‖halfPlaneToeplitz b‖ = ‖b‖ := by
  have h : ‖halfPlaneToeplitz b‖ = ‖toeplitz (cayleyLinfEquiv.symm b)‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_)
    · rw [halfPlaneToeplitz_apply, cayleyHardyEquiv.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [cayleyHardyEquiv.symm.norm_map])
    · rw [← cayleyHardyEquiv.norm_map, ← halfPlaneToeplitz_cayleyHardyEquiv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [cayleyHardyEquiv.norm_map])
  rw [h, norm_toeplitz, cayleyLinfEquiv.symm.norm_map]

/-- If $b$ is a half-plane inner multiplier, then `halfPlaneToeplitz b` is an isometry. -/
theorem isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier
    {b : Lp ℂ ∞ (volume : Measure ℝ)} (hb : IsHalfPlaneInnerMultiplier b) :
    Isometry (halfPlaneToeplitz b) :=
  AddMonoidHomClass.isometry_of_norm (halfPlaneToeplitz b) fun g ↦ by
    rw [halfPlaneToeplitz_apply, cayleyHardyEquiv.norm_map,
      norm_toeplitz_apply_eq_of_isInnerMultiplier ((isHalfPlaneInnerMultiplier_iff b).mp hb),
      cayleyHardyEquiv.symm.norm_map]

/-- The half-plane model space $K_b = (\mathrm{ran}\,T_b)^\perp \subseteq H^2(\mathbb{C}_+)$
associated to $b \in L^\infty(\mathbb{R})$. -/
def halfPlaneModelSpace (b : Lp ℂ ∞ (volume : Measure ℝ)) : Submodule ℂ HalfPlaneHardy :=
  (LinearMap.range (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy))ᗮ

/-- Explicit definitional formula for `Hardy.halfPlaneModelSpace`. -/
theorem halfPlaneModelSpace_def (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    halfPlaneModelSpace b =
      (LinearMap.range (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy))ᗮ := by rfl

/-- Membership in `Hardy.halfPlaneModelSpace b` is equivalent to membership of the Cayley
pullback in `Hardy.modelSpace (cayleyLinfEquiv.symm b)`. -/
@[simp, grind =]
theorem mem_halfPlaneModelSpace_iff (b : Lp ℂ ∞ (volume : Measure ℝ)) (g : HalfPlaneHardy) :
    g ∈ halfPlaneModelSpace b ↔ cayleyHardyEquiv.symm g ∈ modelSpace (cayleyLinfEquiv.symm b) := by
  rw [halfPlaneModelSpace_def, Submodule.mem_orthogonal, mem_modelSpace_iff]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hg h
    have h1 := hg (cayleyHardyEquiv h)
    rwa [halfPlaneToeplitz_cayleyHardyEquiv, ← cayleyHardyEquiv.apply_symm_apply g,
      cayleyHardyEquiv.inner_map_map] at h1
  · intro hg f
    rw [halfPlaneToeplitz_apply, ← cayleyHardyEquiv.apply_symm_apply g,
      cayleyHardyEquiv.inner_map_map]
    exact hg (cayleyHardyEquiv.symm f)

/-- `halfPlaneModelSpace b` is the image of `modelSpace (cayleyLinfEquiv.symm b)` under
`cayleyHardyEquiv`. -/
theorem halfPlaneModelSpace_eq_map (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    halfPlaneModelSpace b =
      Submodule.map cayleyHardyEquiv.toLinearMap (modelSpace (cayleyLinfEquiv.symm b)) := by
  ext g; rw [mem_halfPlaneModelSpace_iff, Submodule.mem_map]
  exact ⟨fun hg ↦ ⟨cayleyHardyEquiv.symm g, hg, cayleyHardyEquiv.apply_symm_apply g⟩,
    fun ⟨h, hh, heq⟩ ↦ by rw [← heq]; simpa using hh⟩

/-- Every half-plane model space is closed in `Hardy.HalfPlaneHardy`. -/
theorem isClosed_halfPlaneModelSpace (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    IsClosed (halfPlaneModelSpace b : Set HalfPlaneHardy) :=
  Submodule.isClosed_orthogonal _

/-- Every half-plane model space is complete. -/
instance instCompleteSpaceHalfPlaneModelSpace (b : Lp ℂ ∞ (volume : Measure ℝ)) :
    CompleteSpace (halfPlaneModelSpace b) :=
  (isClosed_halfPlaneModelSpace b).completeSpace_coe

end MultipliersAndModelSpaces

/-! ### Exponential and Cayley Inner Multipliers -/

section ConcreteInnerMultipliers

private lemma memLp_halfPlaneExpInnerFn (δ : ℝ) :
    MemLp (fun y : ℝ ↦ Complex.exp (-Complex.I * (δ : ℂ) * (y : ℂ))) ∞ (volume : Measure ℝ) := by
  have hcont : Continuous fun y : ℝ ↦ Complex.exp (-Complex.I * (δ : ℂ) * (y : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ ?_)
  rw [Complex.norm_exp, show (-Complex.I * (δ : ℂ) * (y : ℂ)).re = 0 by simp, Real.exp_zero]

/-- The exponential boundary symbol $y \mapsto e^{-i \delta y}$ in $L^\infty(\mathbb{R})$. For
$\delta \ge 0$ it is a half-plane inner multiplier acting on $\mathbb{C}_+$ as multiplication by
$e^{-\delta s}$. -/
def halfPlaneExpInner (δ : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_halfPlaneExpInnerFn δ).toLp _

/-- Almost-everywhere boundary formula for `Hardy.halfPlaneExpInner`. -/
theorem ae_halfPlaneExpInner (δ : ℝ) :
    (halfPlaneExpInner δ : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ Complex.exp (-Complex.I * (δ : ℂ) * (y : ℂ)) :=
  (memLp_halfPlaneExpInnerFn δ).coeFn_toLp

/-- `halfPlaneExpInner 0 = 1`. -/
@[simp] theorem halfPlaneExpInner_zero :
    halfPlaneExpInner 0 = (1 : Lp ℂ ∞ (volume : Measure ℝ)) := Lp.ext (by
  filter_upwards [ae_halfPlaneExpInner 0, Lp.coeFn_one (E := ℂ) (μ := volume)] with y hy ho
  simp [hy, ho])

/-- `halfPlaneExpInner` satisfies the semigroup law in $L^\infty(\mathbb{R})$. -/
theorem halfPlaneExpInner_add (δ₁ δ₂ : ℝ) :
    halfPlaneExpInner (δ₁ + δ₂) = halfPlaneExpInner δ₁ * halfPlaneExpInner δ₂ := Lp.ext (by
  filter_upwards [ae_halfPlaneExpInner (δ₁ + δ₂),
    Lp.coeFn_mul (halfPlaneExpInner δ₁) (halfPlaneExpInner δ₂),
    ae_halfPlaneExpInner δ₁, ae_halfPlaneExpInner δ₂] with y h12 hm h1 h2
  rw [h12, hm, Pi.mul_apply, h1, h2, ← Complex.exp_add]
  congr 1; push_cast; ring)

private def diskExpInnerFn (δ : ℝ) (t : UnitAddCircle) : ℂ :=
  if t = ((1 / 2 : ℝ) : UnitAddCircle) then 1
  else Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane (toC t))

private lemma norm_diskExpInnerFn (δ : ℝ) (t : UnitAddCircle) : ‖diskExpInnerFn δ t‖ = 1 := by
  dsimp only [diskExpInnerFn]; split_ifs with ht
  · exact norm_one
  · rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_cayleyDiskToHalfPlane,
      Circle.norm_coe, one_pow, sub_self, zero_div, mul_zero, Real.exp_zero]

private lemma memLp_diskExpInnerFn (δ : ℝ) : MemLp (diskExpInnerFn δ) ∞ μT := by
  have hmeas : Measurable (diskExpInnerFn δ) := by
    have hfn : diskExpInnerFn δ = fun t : UnitAddCircle ↦
        if t = ((1 / 2 : ℝ) : UnitAddCircle) then (1 : ℂ)
        else Complex.exp (-(δ : ℂ) * ((1 - toC t) / (1 + toC t))) := by
      funext t; simp [diskExpInnerFn, cayleyDiskToHalfPlane_def]
    rw [hfn]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        ((measurable_const.sub cont_toC.measurable).div
          (measurable_const.add cont_toC.measurable))))
  exact memLp_top_of_bound hmeas.aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ (norm_diskExpInnerFn δ t).le)

/-- The disc singular inner multiplier $z \mapsto \exp(-\delta (1 - z)/(1 + z))$ on
`UnitAddCircle` with point mass at $-1$ ($t = 1/2$), corresponding to `halfPlaneExpInner δ`
under `cayleyLinfEquiv.symm`. -/
def diskExpInner (δ : ℝ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_diskExpInnerFn δ).toLp (diskExpInnerFn δ)

/-- Almost-everywhere boundary formula for `Hardy.diskExpInner`. -/
theorem ae_diskExpInner (δ : ℝ) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, t ≠ ((1 / 2 : ℝ) : UnitAddCircle) →
      diskExpInner δ t =
        Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane (AddCircle.toCircle t : ℂ)) := by
  filter_upwards [(memLp_diskExpInnerFn δ).coeFn_toLp] with t ht hne
  rw [diskExpInner, ht, diskExpInnerFn, ite_eq_right hne]

/-- Under `cayleyLinfEquiv.symm`, `halfPlaneExpInner δ` corresponds to `diskExpInner δ`. -/
@[simp] theorem cayleyLinfEquiv_symm_halfPlaneExpInner (δ : ℝ) :
    cayleyLinfEquiv.symm (halfPlaneExpInner δ) = diskExpInner δ := Lp.ext (by
  filter_upwards [cayleyLinfEquiv_symm_ae (halfPlaneExpInner δ), ae_diskExpInner δ,
    ae_comp_cayleyBoundaryToReal_iff.mpr (ae_halfPlaneExpInner δ),
    ae_ne_half_haarAddCircle] with t hsymm hdisk hexp hne
  rw [hsymm, hexp, hdisk hne, cayleyDiskToHalfPlane_toCircle hne]; congr 1; ring)

/-- For $\delta \ge 0$, `diskExpInner δ` is an inner multiplier on the disc whose disc function is
$z \mapsto \exp(-\delta (1 - z)/(1 + z))$. -/
theorem diskExpInner_spec {δ : ℝ} (hδ : 0 ≤ δ) :
    IsInnerMultiplier (diskExpInner δ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (diskExpInner δ) (hardyBasis 0)).diskFunction z =
          Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane z) := by
  have hspec := mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := 1)
    (((differentiableOn_const _).mul differentiableOn_cayleyDiskToHalfPlane).cexp)
    (fun z hz ↦ by
      change ‖Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane z)‖ ≤ 1
      have hmul : (-(δ : ℂ) * cayleyDiskToHalfPlane z).re = -δ * (cayleyDiskToHalfPlane z).re := by
        rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
      rw [Complex.norm_exp, hmul, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ)
        (Complex.mem_openRightHalfPlane_iff.mp
          (cayleyDiskToHalfPlane_mem_openRightHalfPlane hz)).le)
    radialSeqM_pos radialSeqM_lt_one tendsto_radialSeqM (by
      filter_upwards [ae_diskExpInner δ, ae_ne_half_haarAddCircle] with t ht hne
      rw [ht hne]
      have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane z))
          (toC t) := by
        simp_rw [cayleyDiskToHalfPlane_def]
        exact ContinuousAt.cexp (continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.add continuousAt_id) (one_add_toCircle_ne_zero hne)))
      exact hcont.tendsto.comp (by
        simpa using
          ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeqM).mul_const _))
  refine ⟨(isInnerMultiplier_iff (θ := diskExpInner δ)).mpr ⟨hspec.1, ?_⟩, hspec.2⟩
  filter_upwards [(memLp_diskExpInnerFn δ).coeFn_toLp] with t ht
  rw [diskExpInner, ht, norm_diskExpInnerFn]

/-- For $\delta \ge 0$, `halfPlaneExpInner δ` is a half-plane inner multiplier. -/
theorem isHalfPlaneInnerMultiplier_halfPlaneExpInner {δ : ℝ} (hδ : 0 ≤ δ) :
    IsHalfPlaneInnerMultiplier (halfPlaneExpInner δ) := by
  rw [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_halfPlaneExpInner]
  exact (diskExpInner_spec hδ).1

/-- For $\delta \ge 0$, the Toeplitz operator of `halfPlaneExpInner δ` multiplies
`halfPlaneFunction` by $e^{-\delta s}$ on $\mathbb{C}_+$. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneExpInner {δ : ℝ} (hδ : 0 ≤ δ)
    (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneExpInner δ) g).halfPlaneFunction s =
      Complex.exp (-(δ : ℂ) * s) * g.halfPlaneFunction s := by
  have hspec := diskExpInner_spec hδ
  rw [halfPlaneFunction_halfPlaneToeplitz_of_mem
      ((isHalfPlaneInnerMultiplier_halfPlaneExpInner hδ).1) g hs,
    cayleyLinfEquiv_symm_halfPlaneExpInner,
    hspec.2 _ (cayleyHalfPlaneToDisk_mem_ball (Complex.mem_openRightHalfPlane_iff.mpr hs)),
    cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk (one_add_ne_zero_of_re_pos hs)]

private lemma memLp_halfPlaneCayleyInnerFn :
    MemLp (fun y : ℝ ↦ cayleyHalfPlaneToDisk (Complex.I * (y : ℂ))) ∞ (volume : Measure ℝ) := by
  have hcont : Continuous fun y : ℝ ↦ cayleyHalfPlaneToDisk (Complex.I * (y : ℂ)) := by
    simp_rw [cayleyHalfPlaneToDisk_def]
    exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).div
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      one_add_I_mul_ne_zero
  exact memLp_top_of_bound hcont.aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ (norm_cayleyHalfPlaneToDisk_I_mul y).le)

/-- The Cayley inner multiplier $y \mapsto (1 - i y)/(1 + i y)$ in $L^\infty(\mathbb{R})$,
corresponding under `cayleyLinfEquiv.symm` to the first Fourier mode `fourierLp ∞ 1`. -/
def halfPlaneCayleyInner : Lp ℂ ∞ (volume : Measure ℝ) := memLp_halfPlaneCayleyInnerFn.toLp _

/-- Almost-everywhere boundary formula for `Hardy.halfPlaneCayleyInner`. -/
theorem ae_halfPlaneCayleyInner :
    (halfPlaneCayleyInner : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)) := by
  filter_upwards [memLp_halfPlaneCayleyInnerFn.coeFn_toLp] with y hy
  simpa [halfPlaneCayleyInner, cayleyHalfPlaneToDisk_def] using hy

/-- Under `cayleyLinfEquiv.symm`, `halfPlaneCayleyInner` corresponds to `fourierLp (T := 1) ∞ 1`. -/
@[simp] theorem cayleyLinfEquiv_symm_halfPlaneCayleyInner :
    cayleyLinfEquiv.symm halfPlaneCayleyInner = AddCircle.fourierLp (T := 1) ∞ 1 := Lp.ext (by
  filter_upwards [cayleyLinfEquiv_symm_ae halfPlaneCayleyInner,
    ae_comp_cayleyBoundaryToReal_iff.mpr ae_halfPlaneCayleyInner,
    AddCircle.coeFn_fourierLp (T := 1) ∞ 1, ae_ne_half_haarAddCircle] with t hsymm hcay hfour hne
  rw [hsymm, hcay, hfour, AddCircle.fourier_apply, one_zsmul]
  have hto : (AddCircle.toCircle t : ℂ) =
      cayleyHalfPlaneToDisk (Complex.I * (cayleyBoundaryToReal t : ℂ)) := by
    conv_lhs => rw [← cayleyRealToCircle_cayleyBoundaryToReal hne]
    exact toCircle_cayleyRealToCircle (cayleyBoundaryToReal t)
  rw [hto, cayleyHalfPlaneToDisk_def])

/-- `halfPlaneCayleyInner` is a half-plane inner multiplier. -/
theorem isHalfPlaneInnerMultiplier_halfPlaneCayleyInner :
    IsHalfPlaneInnerMultiplier halfPlaneCayleyInner := by
  rw [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_halfPlaneCayleyInner]
  exact isInnerMultiplier_fourierLp_natCast 1

/-- The Toeplitz operator of `halfPlaneCayleyInner` multiplies `halfPlaneFunction` by
$(1 - s)/(1 + s)$ on $\mathbb{C}_+$. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner
    (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz halfPlaneCayleyInner g).halfPlaneFunction s =
      ((1 - s) / (1 + s)) * g.halfPlaneFunction s := by
  rw [halfPlaneFunction_halfPlaneToeplitz_of_mem isHalfPlaneInnerMultiplier_halfPlaneCayleyInner.1
      g hs,
    cayleyLinfEquiv_symm_halfPlaneCayleyInner, toeplitz_fourierLp_one_hardyBasis,
    HardySpace.diskFunction_hardyBasis, pow_one, cayleyHalfPlaneToDisk_def]

end ConcreteInnerMultipliers

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `halfPlaneRationalPower 0` ($s \mapsto (1 + s)^{-1}$) is nonzero. -/
theorem halfPlaneRationalPower_zero_ne_zero : halfPlaneRationalPower 0 ≠ 0 := fun h ↦ by
  have hev := congrArg (fun g : HalfPlaneHardy ↦ g.halfPlaneFunction 1) h
  rw [halfPlaneFunction_halfPlaneRationalPower 0 (by simp), HalfPlaneHardy.halfPlaneFunction_zero]
    at hev
  norm_num at hev

/-- `Hardy.HalfPlaneHardy` is nontrivial. -/
instance nontrivial_halfPlaneHardy : Nontrivial HalfPlaneHardy :=
  ⟨⟨halfPlaneRationalPower 0, 0, halfPlaneRationalPower_zero_ne_zero⟩⟩

/-- Negative witness: `halfPlaneHardySubmodule` is a proper subspace of `Lp ℂ 2 volume`. -/
theorem exists_not_mem_halfPlaneHardySubmodule :
    ∃ g : Lp ℂ 2 (volume : Measure ℝ), g ∉ halfPlaneHardySubmodule := by
  refine ⟨cayleyL2Equiv (AddCircle.fourierBasis (T := 1) (-1 : ℤ)), fun hmem ↦ ?_⟩
  rw [cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff, mem_hardySubmodule_iff] at hmem
  have h0 := hmem (-1) (by omega)
  rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same]
      at h0
  exact one_ne_zero h0

/-- Negative witness: `0` is not a half-plane inner multiplier. -/
theorem not_isHalfPlaneInnerMultiplier_zero :
    ¬ IsHalfPlaneInnerMultiplier (0 : Lp ℂ ∞ (volume : Measure ℝ)) := by
  rw [isHalfPlaneInnerMultiplier_iff, map_zero]
  exact not_isInnerMultiplier_zero

/-- Negative witness: for $\delta < 0$, `halfPlaneExpInner δ` is not a half-plane inner
multiplier (sharpness of the hypothesis $0 \le \delta$). -/
theorem not_isHalfPlaneInnerMultiplier_halfPlaneExpInner_neg {δ : ℝ} (hδ : δ < 0) :
    ¬ IsHalfPlaneInnerMultiplier (halfPlaneExpInner δ) := fun h ↦ by
  have hmem_pos : halfPlaneExpInner (-δ) ∈ halfPlaneMultiplierAlgebra :=
    (isHalfPlaneInnerMultiplier_halfPlaneExpInner (neg_nonneg.mpr hδ.le)).1
  have hpos_d : diskExpInner (-δ) ∈ hardyMultiplierAlgebra := by
    rw [← cayleyLinfEquiv_symm_halfPlaneExpInner]
    exact (mem_halfPlaneMultiplierAlgebra_iff _).mp hmem_pos
  have hneg_d : diskExpInner δ ∈ hardyMultiplierAlgebra := by
    rw [← cayleyLinfEquiv_symm_halfPlaneExpInner]
    exact (mem_halfPlaneMultiplierAlgebra_iff _).mp h.1
  have hprod_d : diskExpInner (-δ) * diskExpInner δ = 1 := by
    rw [← cayleyLinfEquiv_symm_halfPlaneExpInner, ← cayleyLinfEquiv_symm_halfPlaneExpInner,
      ← cayleyLinfEquiv_symm_mul, ← halfPlaneExpInner_add, neg_add_cancel, halfPlaneExpInner_zero,
      cayleyLinfEquiv_symm_one]
  have hval : (toeplitz (diskExpInner (-δ)) (hardyBasis 0)).diskFunction 0 *
      (toeplitz (diskExpInner δ) (hardyBasis 0)).diskFunction 0 = 1 := by
    rw [← diskFunction_toeplitz_apply hpos_d _ (by norm_num), ← ContinuousLinearMap.comp_apply]
    have hcomp : toeplitz (diskExpInner (-δ)) ∘L toeplitz (diskExpInner δ) =
        toeplitz (diskExpInner (-δ) * diskExpInner δ) :=
      toeplitz_comp_of_analytic _ _ ((mem_hardyMultiplierAlgebra_iff _).mp hneg_d)
    rw [hcomp, hprod_d, show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
      toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply,
      HardySpace.diskFunction_hardyBasis, pow_zero]
  have hle : ‖(toeplitz (diskExpInner δ) (hardyBasis 0)).diskFunction 0‖ ≤ 1 := by
    calc _ ≤ ‖diskExpInner δ‖ :=
          norm_diskFunction_toeplitz_hardyBasis_zero_le hneg_d (mem_ball_self zero_lt_one)
      _ = 1 := ((isHalfPlaneInnerMultiplier_iff _).mp h |> fun hi ↦ by
          rw [cayleyLinfEquiv_symm_halfPlaneExpInner] at hi; exact hi.norm_eq_one)
  have hval_pos : (toeplitz (diskExpInner (-δ)) (hardyBasis 0)).diskFunction 0 =
      Complex.exp (δ : ℂ) := by
    rw [(diskExpInner_spec (neg_nonneg.mpr hδ.le)).2 0 (mem_ball_self zero_lt_one),
      cayleyDiskToHalfPlane_def]; simp
  have hnorm_eq : ‖Complex.exp (δ : ℂ)‖ *
      ‖(toeplitz (diskExpInner δ) (hardyBasis 0)).diskFunction 0‖ = 1 := by
    rw [← norm_mul, ← hval_pos, hval, norm_one]
  have hexp_lt : Real.exp δ < 1 := Real.exp_lt_one_iff.mpr hδ
  rw [Complex.norm_exp, Complex.ofReal_re] at hnorm_eq
  nlinarith [Real.exp_pos δ]

end Witnesses

end Hardy
