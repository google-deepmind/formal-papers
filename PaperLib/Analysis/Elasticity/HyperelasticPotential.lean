module

public import PaperLib.Analysis.Elasticity.IsotropicMonotonicity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Hyperelastic Potentials, Convex-Segment Monotonicity, and Jacobian Matrices

Dimension-generic convex-segment strict monotonicity implications on `PosOrthant n` and
`{U : selfAdjoint _ | U.val.PosDef}`, derivative characterization of vector monotonicity, Jacobian
matrix representation `Elasticity.fderivMatrix`, second-derivative symmetry for $C^2$ potentials,
and positive semi-definite / positive-definite Jacobian criteria for gradient vector fields.

## Main declarations

- Convex-segment strict monotonicity and derivative nonnegativity:
  `Elasticity.IsStrongVectorMonotone.isStrictVectorMonotone`,
  `Elasticity.IsStrongHilbertMonotone.isStrictHilbertMonotone`,
  `Elasticity.isVectorMonotone_iff_fderiv_nonneg`.
- Jacobian matrix representation and symmetry for gradient fields:
  `Elasticity.fderivMatrix`, `Elasticity.fderivMatrix_def`, `Elasticity.fderivMatrix_apply`,
  `Elasticity.fderivMatrix_mulVec`, `Elasticity.isVectorMonotone_iff_posSemidef_fderivMatrix`,
  `Elasticity.isStrongVectorMonotone_iff_posDef_fderivMatrix`,
  `Elasticity.dotProduct_fderiv_comm_of_hasFDerivAt_dot`,
  `Elasticity.isSymm_fderivMatrix_of_hasFDerivAt_dot`,
  `Elasticity.isVectorMonotone_iff_posSemidef_of_hasFDerivAt_dot`,
  `Elasticity.isStrongVectorMonotone_iff_posDef_of_hasFDerivAt_dot`.

## References

* Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
  *The Biot stress -- right stretch relation for the compressible Neo-Hooke-Ciarlet-Geymonat
  model and Rivlin's cube problem*, arXiv:2408.03821 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity
noncomputable section

open Filter Function Matrix Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] Matrix.frobenius_normedStarGroup

local instance instContinuousSMulSelfAdjointPotential {n : ℕ} :
    ContinuousSMul ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) where
  continuous_smul := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)

/-! ### Convex-Segment Strict Monotonicity and Derivative Nonnegativity -/

section SegmentCriteria

/-- Strong vector monotonicity on `PosOrthant n` implies strict vector monotonicity on
`PosOrthant n`. -/
theorem IsStrongVectorMonotone.isStrictVectorMonotone {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsStrongVectorMonotone f) :
    IsStrictVectorMonotone f := by
  rw [isStrongVectorMonotone_iff] at hf
  rw [isStrictVectorMonotone_iff]
  intro v₁ v₂ hv₁ hv₂ hne
  let h : Fin n → ℝ := v₁ - v₂
  have hh : h ≠ 0 := sub_ne_zero.mpr hne
  let γ : ℝ → Fin n → ℝ := fun t ↦ v₂ + t • h
  let φ : ℝ → ℝ := fun t ↦ f (γ t) ⬝ᵥ h
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ PosOrthant n := fun t ht ↦
    (convex_posOrthant n).add_smul_sub_mem hv₂ hv₁ ht
  let dotCLM : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u ⬝ᵥ h
      map_add' := fun a b ↦ add_dotProduct a b h
      map_smul' := fun r a ↦ smul_dotProduct r a h }
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ ((fderiv ℝ f (γ t) h) ⬝ᵥ h) t := fun t ht ↦ by
    have hf_diff : DifferentiableAt ℝ f (γ t) :=
      (hf.1.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_posOrthant n).mem_nhds (hγ_mem t ht))
    have hγ_deriv : HasDerivAt γ h t :=
      (((hasDerivAt_id t).smul_const h).const_add v₂).congr_deriv (by simp)
    have hd := (dotCLM.hasFDerivAt.comp (γ t) hf_diff.hasFDerivAt).comp_hasDerivAt t hγ_deriv
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [dotCLM])
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_strict : StrictMonoOn φ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [(hφ_deriv t ht_icc).deriv]
    exact hf.2 (hγ_mem t ht_icc) hh
  have h01 := hφ_strict (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_lt_one
  have hφ0 : φ 0 = f v₂ ⬝ᵥ (v₁ - v₂) := by simp [φ, γ, h]
  have hφ1 : φ 1 = f v₁ ⬝ᵥ (v₁ - v₂) := by simp [φ, γ, h]
  rw [hφ0, hφ1] at h01
  rw [sub_dotProduct]
  linarith

/-- Strong Hilbert monotonicity of `Ψ` on `{U : selfAdjoint _ | U.val.PosDef}` implies strict
Hilbert monotonicity on `{U : selfAdjoint _ | U.val.PosDef}`. -/
theorem IsStrongHilbertMonotone.isStrictHilbertMonotone {n : ℕ}
    {Ψ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)}
    (hΨ : IsStrongHilbertMonotone Ψ) :
    ∀ ⦃U₁ U₂ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄,
      U₁.val.PosDef → U₂.val.PosDef → U₁ ≠ U₂ →
        0 < ⟪(Ψ U₁ - Ψ U₂).val, U₁.val - U₂.val⟫_ℝ := by
  rw [isStrongHilbertMonotone_iff] at hΨ
  intro U₁ U₂ hU₁ hU₂ hne
  let H := U₁ - U₂
  have hH : H ≠ 0 := sub_ne_zero.mpr hne
  let γ : ℝ → selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := fun t ↦ U₂ + t • H
  let φ : ℝ → ℝ := fun t ↦ ⟪(Ψ (γ t)).val, H.val⟫_ℝ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).val.PosDef := fun t ht ↦
    (convex_selfAdjoint_posDef n).add_smul_sub_mem hU₂ hU₁ ht
  let innerCLM : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ := by
    have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
      inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    exact LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ ⟪S.val, H.val⟫_ℝ
        map_add' := fun A B ↦ inner_add_left A.val B.val H.val
        map_smul' := fun r A ↦ by
          rw [selfAdjoint.val_smul, Matrix.frobenius_real_inner_eq_sum_mul,
            Matrix.frobenius_real_inner_eq_sum_mul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul]; ring }
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪(fderiv ℝ Ψ (γ t) H).val, H.val⟫_ℝ t := fun t ht ↦ by
    have hΨ_diff : DifferentiableAt ℝ Ψ (γ t) :=
      (hΨ.1.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_selfAdjoint_posDef n).mem_nhds (hγ_mem t ht))
    have hγ_deriv : HasDerivAt γ H t :=
      (((hasDerivAt_id t).smul_const H).const_add U₂).congr_deriv (by simp)
    have hd := (innerCLM.hasFDerivAt.comp (γ t) hΨ_diff.hasFDerivAt).comp_hasDerivAt t hγ_deriv
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp [innerCLM]; rfl)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_strict : StrictMonoOn φ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [(hφ_deriv t ht_icc).deriv]
    exact hΨ.2 (hγ_mem t ht_icc) hH
  have h01 := hφ_strict (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_lt_one
  have hφ0 : φ 0 = ⟪(Ψ U₂).val, H.val⟫_ℝ := by simp [φ, γ, H]
  have hφ1 : φ 1 = ⟪(Ψ U₁).val, H.val⟫_ℝ := by simp [φ, γ, H]
  rw [hφ0, hφ1] at h01
  dsimp [H] at h01
  rw [show (Ψ U₁ - Ψ U₂).val = (Ψ U₁).val - (Ψ U₂).val from rfl, inner_sub_left]
  change ⟪(Ψ U₂).val, U₁.val - U₂.val⟫_ℝ < ⟪(Ψ U₁).val, U₁.val - U₂.val⟫_ℝ at h01
  linarith

/-- A $C^1$ map `f` on `PosOrthant n` is vector-monotone if and only if
`0 ≤ (fderiv ℝ f v h) ⬝ᵥ h` for all `v ∈ PosOrthant n` and `h : Fin n → ℝ`. -/
theorem isVectorMonotone_iff_fderiv_nonneg {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiffOn ℝ 1 f (PosOrthant n)) :
    IsVectorMonotone f ↔
      ∀ ⦃v : Fin n → ℝ⦄, v ∈ PosOrthant n → ∀ h : Fin n → ℝ, 0 ≤ (fderiv ℝ f v h) ⬝ᵥ h := by
  rw [isVectorMonotone_iff]
  constructor
  · intro hmon v hv h
    have hf_diff : DifferentiableAt ℝ f v :=
      (hf.differentiableOn one_ne_zero).differentiableAt ((isOpen_posOrthant n).mem_nhds hv)
    have hγ_tend : Tendsto (fun t : ℝ ↦ v + t • h) (𝓝[>] 0) (𝓝 v) := by
      have hc : Continuous (fun t : ℝ ↦ v + t • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • h ∈ PosOrthant n :=
      hγ_tend ((isOpen_posOrthant n).mem_nhds hv)
    let dotCLM : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ u ⬝ᵥ h
        map_add' := fun a b ↦ add_dotProduct a b h
        map_smul' := fun r a ↦ smul_dotProduct r a h }
    have hslope : Tendsto (fun t : ℝ ↦
        (t⁻¹ • (f (v + t • h) - f v)) ⬝ᵥ h) (𝓝[≠] 0) (𝓝 ((fderiv ℝ f v h) ⬝ᵥ h)) := by
      have hγ0 : HasDerivAt (fun t : ℝ ↦ v + t • h) h 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add v).congr_deriv (by simp)
      have hfd0 : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • h) := by
        simpa only [zero_smul, add_zero] using hf_diff.hasFDerivAt
      have hfd : HasDerivAt (fun t : ℝ ↦ f (v + t • h)) (fderiv ℝ f v h) 0 :=
        hfd0.comp_hasDerivAt 0 hγ0
      have hs := (dotCLM.continuous.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp hfd)
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [dotCLM, slope_def_module]
    have hev_nn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (t⁻¹ • (f (v + t • h) - f v)) ⬝ᵥ h := by
      filter_upwards [self_mem_nhdsWithin, hev_mem] with t ht_pos ht_mem
      have h0 := hmon ht_mem hv
      rw [add_sub_cancel_left] at h0
      rw [smul_dotProduct, smul_eq_mul]
      have ht_pos' : 0 < t := ht_pos
      have hmul : (f (v + t • h) - f v) ⬝ᵥ (t • h) = t * ((f (v + t • h) - f v) ⬝ᵥ h) := by
        rw [dotProduct_smul, smul_eq_mul]
      have h0' : 0 ≤ (f (v + t • h) - f v) ⬝ᵥ h := by nlinarith
      exact mul_nonneg (inv_nonneg.mpr ht_pos'.le) h0'
    exact ge_of_tendsto (hslope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)) hev_nn
  · intro hnonneg v₁ v₂ hv₁ hv₂
    let h : Fin n → ℝ := v₁ - v₂
    let γ : ℝ → Fin n → ℝ := fun t ↦ v₂ + t • h
    let φ : ℝ → ℝ := fun t ↦ f (γ t) ⬝ᵥ h
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ PosOrthant n := fun t ht ↦
      (convex_posOrthant n).add_smul_sub_mem hv₂ hv₁ ht
    let dotCLM : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ u ⬝ᵥ h
        map_add' := fun a b ↦ add_dotProduct a b h
        map_smul' := fun r a ↦ smul_dotProduct r a h }
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((fderiv ℝ f (γ t) h) ⬝ᵥ h) t := fun t ht ↦ by
      have hf_diff : DifferentiableAt ℝ f (γ t) :=
        (hf.differentiableOn one_ne_zero).differentiableAt
          ((isOpen_posOrthant n).mem_nhds (hγ_mem t ht))
      have hγ_deriv : HasDerivAt γ h t :=
        (((hasDerivAt_id t).smul_const h).const_add v₂).congr_deriv (by simp)
      have hd := (dotCLM.hasFDerivAt.comp (γ t) hf_diff.hasFDerivAt).comp_hasDerivAt t hγ_deriv
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp [dotCLM])
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
      (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc 0 1)) := fun t ht ↦
      (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hφ_cont hφ_diff fun t ht ↦ ?_
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hφ_deriv t ht_icc).deriv]
      exact hnonneg (hγ_mem t ht_icc) h
    have h01 := hφ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    have hφ0 : φ 0 = f v₂ ⬝ᵥ (v₁ - v₂) := by simp [φ, γ, h]
    have hφ1 : φ 1 = f v₁ ⬝ᵥ (v₁ - v₂) := by simp [φ, γ, h]
    rw [hφ0, hφ1] at h01
    rw [sub_dotProduct]
    linarith

end SegmentCriteria

/-! ### Jacobian Matrix Representation and Potential Symmetry -/

section JacobianAndPotential

/-- Jacobian matrix `(D f(v))_{i j} = (D f(v) e_j)_i` representing `fderiv ℝ f v` on
`Fin n → ℝ`. -/
def fderivMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ f v (Pi.single j (1 : ℝ))) i

theorem fderivMatrix_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    fderivMatrix f v = Matrix.of fun i j ↦ (fderiv ℝ f v (Pi.single j (1 : ℝ))) i := rfl

@[simp, grind =]
theorem fderivMatrix_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) (i j : Fin n) :
    fderivMatrix f v i j = (fderiv ℝ f v (Pi.single j (1 : ℝ))) i := rfl

private lemma vec_eq_sum_single {n : ℕ} (h : Fin n → ℝ) :
    h = ∑ j : Fin n, h j • Pi.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

@[simp, grind =]
theorem fderivMatrix_mulVec {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (v h : Fin n → ℝ) :
    fderivMatrix f v *ᵥ h = fderiv ℝ f v h := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [vec_eq_sum_single h, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, fderivMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- A $C^1$ map `f` on `PosOrthant n` with symmetric Jacobian matrices is vector-monotone if and
only if `fderivMatrix f v` is positive semidefinite for every `v ∈ PosOrthant n`. -/
theorem isVectorMonotone_iff_posSemidef_fderivMatrix {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiffOn ℝ 1 f (PosOrthant n))
    (hsymm : ∀ v ∈ PosOrthant n, (fderivMatrix f v).IsSymm) :
    IsVectorMonotone f ↔ ∀ v ∈ PosOrthant n, (fderivMatrix f v).PosSemidef := by
  rw [isVectorMonotone_iff_fderiv_nonneg hf]
  refine ⟨fun hnonneg v hv ↦ ?_, fun hpsd v hv h ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hsymm v hv), fun h ↦ ?_⟩
    simpa only [star_trivial, fderivMatrix_mulVec, dotProduct_comm h] using hnonneg hv h
  · have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd v hv)).2 h
    simpa only [star_trivial, fderivMatrix_mulVec, dotProduct_comm h] using hq

/-- A $C^1$ map `f` on `PosOrthant n` with symmetric Jacobian matrices is strongly
vector-monotone if and only if `fderivMatrix f v` is positive definite for every
`v ∈ PosOrthant n`. -/
theorem isStrongVectorMonotone_iff_posDef_fderivMatrix {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiffOn ℝ 1 f (PosOrthant n))
    (hsymm : ∀ v ∈ PosOrthant n, (fderivMatrix f v).IsSymm) :
    IsStrongVectorMonotone f ↔ ∀ v ∈ PosOrthant n, (fderivMatrix f v).PosDef := by
  rw [isStrongVectorMonotone_iff, and_iff_right hf]
  refine ⟨fun hpos v hv ↦ ?_, fun hpd v hv h hh ↦ ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hsymm v hv), fun h hh ↦ ?_⟩
    simpa only [star_trivial, fderivMatrix_mulVec, dotProduct_comm h] using hpos hv hh
  · have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp (hpd v hv)).2 hh
    simpa only [star_trivial, fderivMatrix_mulVec, dotProduct_comm h] using hq

/-- If `f` is the Euclidean gradient of a $C^2$ potential `g` on `PosOrthant n`, then `f` is
$C^1$ on `PosOrthant n` and its derivative is self-adjoint everywhere on `PosOrthant n`. -/
theorem dotProduct_fderiv_comm_of_hasFDerivAt_dot {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hg : ContDiffOn ℝ 2 g (PosOrthant n))
    (hf_grad : ∀ v ∈ PosOrthant n, ∀ h : Fin n → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    ContDiffOn ℝ 1 f (PosOrthant n) ∧
      ∀ v ∈ PosOrthant n, ∀ h₁ h₂ : Fin n → ℝ,
        (fderiv ℝ f v h₁) ⬝ᵥ h₂ = h₁ ⬝ᵥ (fderiv ℝ f v h₂) := by
  let evalL : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun T j ↦ T (Pi.single j (1 : ℝ))
      map_add' := fun T₁ T₂ ↦ rfl
      map_smul' := fun r T ↦ rfl }
  let G : (Fin n → ℝ) → (Fin n → ℝ) := evalL ∘ fderiv ℝ g
  have hG_eq : Set.EqOn G f (PosOrthant n) := fun v hv ↦ by
    ext j
    change fderiv ℝ g v (Pi.single j (1 : ℝ)) = f v j
    rw [hf_grad v hv (Pi.single j 1), dotProduct_single, mul_one]
  have hG_cd : ContDiffOn ℝ 1 G (PosOrthant n) := fun v hv ↦ by
    have hg_at : ContDiffAt ℝ 2 g v := hg.contDiffAt ((isOpen_posOrthant n).mem_nhds hv)
    have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ g) v := hg_at.fderiv_right (by norm_num)
    exact (evalL.contDiff.contDiffAt.comp v hfd_at).contDiffWithinAt
  have hf_cd : ContDiffOn ℝ 1 f (PosOrthant n) := hG_cd.congr hG_eq.symm
  refine ⟨hf_cd, fun v hv h₁ h₂ ↦ ?_⟩
  have hnhds : PosOrthant n ∈ 𝓝 v := (isOpen_posOrthant n).mem_nhds hv
  have hg_at : ContDiffAt ℝ 2 g v := hg.contDiffAt hnhds
  have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ g) v := hg_at.fderiv_right (by norm_num)
  have hev : G =ᶠ[𝓝 v] f := Filter.eventually_of_mem hnhds hG_eq
  have hG_diff : HasFDerivAt G (evalL.comp (fderiv ℝ (fderiv ℝ g) v)) v :=
    evalL.hasFDerivAt.comp v (hfd_at.differentiableAt one_ne_zero).hasFDerivAt
  have hf_fderiv : fderiv ℝ f v = evalL.comp (fderiv ℝ (fderiv ℝ g) v) :=
    (hG_diff.congr_of_eventuallyEq hev.symm).fderiv
  have hdot_snd : ∀ a b : Fin n → ℝ, (fderiv ℝ f v a) ⬝ᵥ b = fderiv ℝ (fderiv ℝ g) v a b :=
    fun a b ↦ by
    rw [hf_fderiv, ContinuousLinearMap.comp_apply]
    calc (evalL (fderiv ℝ (fderiv ℝ g) v a)) ⬝ᵥ b
        = ∑ j : Fin n, fderiv ℝ (fderiv ℝ g) v a (Pi.single j (1 : ℝ)) * b j := rfl
      _ = ∑ j : Fin n, fderiv ℝ (fderiv ℝ g) v a (b j • Pi.single j (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
      _ = fderiv ℝ (fderiv ℝ g) v a (∑ j : Fin n, b j • Pi.single j (1 : ℝ)) :=
          (map_sum (fderiv ℝ (fderiv ℝ g) v a) _ _).symm
      _ = fderiv ℝ (fderiv ℝ g) v a b := by rw [← vec_eq_sum_single b]
  have hsymm_g : IsSymmSndFDerivAt ℝ g v :=
    hg_at.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [hdot_snd h₁ h₂, hsymm_g.eq h₁ h₂, ← hdot_snd h₂ h₁, dotProduct_comm]

/-- Symmetry of `fderivMatrix f v` when `f` is the gradient of a $C^2$ potential `g` on
`PosOrthant n`. -/
theorem isSymm_fderivMatrix_of_hasFDerivAt_dot {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hg : ContDiffOn ℝ 2 g (PosOrthant n))
    (hf_grad : ∀ v ∈ PosOrthant n, ∀ h : Fin n → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h)
    {v : Fin n → ℝ} (hv : v ∈ PosOrthant n) : (fderivMatrix f v).IsSymm := by
  ext i j
  have hcomm := (dotProduct_fderiv_comm_of_hasFDerivAt_dot hg hf_grad).2 v hv
    (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  simp only [Matrix.transpose_apply, fderivMatrix_apply, dotProduct_single, single_dotProduct,
    mul_one, one_mul] at hcomm ⊢
  exact hcomm

/-- For the gradient `f` of a $C^2$ potential `g` on `PosOrthant n`, `IsVectorMonotone f` holds if
and only if `fderivMatrix f v` is positive semidefinite on `PosOrthant n`. -/
theorem isVectorMonotone_iff_posSemidef_of_hasFDerivAt_dot {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hg : ContDiffOn ℝ 2 g (PosOrthant n))
    (hf_grad : ∀ v ∈ PosOrthant n, ∀ h : Fin n → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    IsVectorMonotone f ↔ ∀ v ∈ PosOrthant n, (fderivMatrix f v).PosSemidef :=
  isVectorMonotone_iff_posSemidef_fderivMatrix
    (dotProduct_fderiv_comm_of_hasFDerivAt_dot hg hf_grad).1
    fun _ hv ↦ isSymm_fderivMatrix_of_hasFDerivAt_dot hg hf_grad hv

/-- For the gradient `f` of a $C^2$ potential `g` on `PosOrthant n`, `IsStrongVectorMonotone f`
holds if and only if `fderivMatrix f v` is positive definite on `PosOrthant n`. -/
theorem isStrongVectorMonotone_iff_posDef_of_hasFDerivAt_dot {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hg : ContDiffOn ℝ 2 g (PosOrthant n))
    (hf_grad : ∀ v ∈ PosOrthant n, ∀ h : Fin n → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    IsStrongVectorMonotone f ↔ ∀ v ∈ PosOrthant n, (fderivMatrix f v).PosDef :=
  isStrongVectorMonotone_iff_posDef_fderivMatrix
    (dotProduct_fderiv_comm_of_hasFDerivAt_dot hg hf_grad).1
    fun _ hv ↦ isSymm_fderivMatrix_of_hasFDerivAt_dot hg hf_grad hv

end JacobianAndPotential

end
end Elasticity
