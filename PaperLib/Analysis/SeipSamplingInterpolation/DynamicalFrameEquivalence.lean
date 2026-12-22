module

public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
public import Mathlib.Topology.Bases

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Overcomplete Frames, Topological Linear Transfers, and Commuting Semigroup Orbits

Operator-theoretic equivalences for overcomplete Hilbert frames, frame/Bessel/Riesz-basis
invariance under continuous linear isomorphisms, Parseval frames obtained by orthogonal projection
of Hilbert bases, commuting operator semigroup orbits, and unconditional dynamical frame-vector
equivalence in finite-dimensional and empty-generator cases.

## Main declarations

- Overcomplete frames & synthesis-kernel criteria (`InnerProductSpace`): `IsOvercompleteFrame`,
  `isOvercompleteFrame_def`, `isOvercompleteFrame_iff`, `IsOvercompleteFrame.isHilbertFrame`,
  `IsOvercompleteFrame.not_isRieszBasis`, `isOvercompleteFrame_comp_equiv_iff`,
  `isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot`, `isOvercompleteFrame_iff_exists_hasSum_zero`.
- Continuous linear equivalence transfers (`InnerProductSpace`):
  `isBesselFamily_map_continuousLinearEquiv`, `exists_isBesselFamily_map_continuousLinearEquiv_iff`,
  `isHilbertFrame_map_continuousLinearEquiv`, `exists_isHilbertFrame_map_continuousLinearEquiv_iff`,
  `isRieszSequence_map_continuousLinearEquiv`,
  `exists_isRieszSequence_map_continuousLinearEquiv_iff`, `isRieszBasis_map_continuousLinearEquiv`,
  `exists_isRieszBasis_map_continuousLinearEquiv_iff`,
  `isOvercompleteFrame_map_continuousLinearEquiv_iff`.
- Orthogonal projections of Hilbert bases (`InnerProductSpace`):
  `isParsevalFrame_orthogonalProjectionOnto_hilbertBasis`,
  `isOvercompleteFrame_orthogonalProjectionOnto_hilbertBasis`,
  `isOvercompleteFrame_orthogonalProjectionOnto_hilbertBasis_iff`,
  `exists_isOvercompleteFrame_orthogonalProjection_witness`.
- Commuting semigroup orbits & frame equivalence (`InnerProductSpace`): `commutingOrbit`,
  `commutingOrbit_def`, `commutingOrbit_zero`, `commutingOrbit_add`, `apply_commutingOrbit`,
  `commutingOrbit_finTwo`, `isHilbertFrame_commutingOrbit_of_comm_equiv`,
  `exists_comm_equiv_commutingOrbit_of_finiteDimensional`,
  `exists_comm_equiv_commutingOrbit_of_isEmpty`, `separableSpace_of_countable_isHilbertFrame`.

## References

* Victor Bailey, Carlos Cabrelli, *Submodules of $H^2(\mathbb{T}^2)$ and Frames by Pairs of
  Bounded Commuting Operators*, arXiv:2507.04992 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Overcomplete frames and synthesis-kernel characterizations -/

section Overcomplete

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` is an `(A, B)`-overcomplete frame if it is an `(A, B)`-Hilbert
frame that fails to be a Riesz basis for all bounds `A', B'`. -/
def IsOvercompleteFrame (v : ι → H) (A B : ℝ) : Prop :=
  IsHilbertFrame 𝕜 v A B ∧ ∀ A' B' : ℝ, ¬ IsRieszBasis 𝕜 v A' B'

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsOvercompleteFrame`. -/
theorem isOvercompleteFrame_def (v : ι → H) (A B : ℝ) :
    IsOvercompleteFrame 𝕜 v A B =
      (IsHilbertFrame 𝕜 v A B ∧ ∀ A' B' : ℝ, ¬ IsRieszBasis 𝕜 v A' B') := by
  rfl

/-- Characterization of `InnerProductSpace.IsOvercompleteFrame`. -/
@[simp, grind =] theorem isOvercompleteFrame_iff {v : ι → H} {A B : ℝ} :
    IsOvercompleteFrame 𝕜 v A B ↔
      IsHilbertFrame 𝕜 v A B ∧ ∀ A' B' : ℝ, ¬ IsRieszBasis 𝕜 v A' B' :=
  Iff.rfl

/-- Every overcomplete frame is a Hilbert frame. -/
theorem IsOvercompleteFrame.isHilbertFrame {v : ι → H} {A B : ℝ}
    (hv : IsOvercompleteFrame 𝕜 v A B) : IsHilbertFrame 𝕜 v A B :=
  hv.1

/-- An overcomplete frame is not a Riesz basis for any bounds. -/
theorem IsOvercompleteFrame.not_isRieszBasis {v : ι → H} {A B : ℝ}
    (hv : IsOvercompleteFrame 𝕜 v A B) (A' B' : ℝ) : ¬ IsRieszBasis 𝕜 v A' B' :=
  hv.2 A' B'

/-- Equivalence of `IsOvercompleteFrame` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isOvercompleteFrame_comp_equiv_iff {ι' : Type*} {v : ι → H} {A B : ℝ} (σ : ι' ≃ ι) :
    IsOvercompleteFrame 𝕜 (v ∘ σ) A B ↔ IsOvercompleteFrame 𝕜 v A B := by
  simp only [isOvercompleteFrame_iff, isHilbertFrame_comp_equiv_iff, isRieszBasis_comp_equiv_iff]

end Overcomplete

/-! ### Topological linear equivalence transfers for frames and Riesz bases -/

section ContinuousLinearEquivTransfer

variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v : ι → H}

/-- Transfer of `IsRieszSequence` along a continuous linear equivalence `L : H ≃L[𝕜] H'`. -/
theorem isRieszSequence_map_continuousLinearEquiv {A B : ℝ} (L : H ≃L[𝕜] H')
    (hr : IsRieszSequence 𝕜 v A B) :
    IsRieszSequence 𝕜 (fun i ↦ L (v i))
      (A / (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1)) ((‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B) := by
  have hr' := isRieszSequence_iff.mp hr
  have hLsymm_pos : 0 < ‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1 := by positivity
  have hL_ge : 1 ≤ ‖(L : H →L[𝕜] H')‖ ^ 2 + 1 := by linarith [sq_nonneg ‖(L : H →L[𝕜] H')‖]
  have hB_pos : 0 < B := hr'.1.trans_le hr'.2.1
  have hA_le : A / (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) ≤ A :=
    div_le_self hr'.1.le (by linarith [sq_nonneg ‖(L.symm : H' →L[𝕜] H)‖])
  have hB_le : B ≤ (‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B := le_mul_of_one_le_left hB_pos.le hL_ge
  refine isRieszSequence_iff_finset.mpr
    ⟨div_pos hr'.1 hLsymm_pos, hA_le.trans (hr'.2.1.trans hB_le), fun s c ↦ ?_⟩
  have hsum_L : ∑ i ∈ s, c i • L (v i) = L (∑ i ∈ s, c i • v i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
  have hnorm_up : ‖∑ i ∈ s, c i • v i‖ ≤
      ‖(L.symm : H' →L[𝕜] H)‖ * ‖∑ i ∈ s, c i • L (v i)‖ := by
    rw [hsum_L]
    simpa [ContinuousLinearEquiv.symm_apply_apply] using
      (L.symm : H' →L[𝕜] H).le_opNorm (L (∑ i ∈ s, c i • v i))
  have hnorm_down : ‖∑ i ∈ s, c i • L (v i)‖ ≤ ‖(L : H →L[𝕜] H')‖ * ‖∑ i ∈ s, c i • v i‖ := by
    rw [hsum_L]; exact (L : H →L[𝕜] H').le_opNorm _
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hLsymm_pos]
    calc A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 := hr.le_norm_sum_sq s c
      _ ≤ (‖(L.symm : H' →L[𝕜] H)‖ * ‖∑ i ∈ s, c i • L (v i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_up 2
      _ = ‖(L.symm : H' →L[𝕜] H)‖ ^ 2 * ‖∑ i ∈ s, c i • L (v i)‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) * ‖∑ i ∈ s, c i • L (v i)‖ ^ 2 := by gcongr; linarith
      _ = ‖∑ i ∈ s, c i • L (v i)‖ ^ 2 * (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) := mul_comm _ _
  · calc ‖∑ i ∈ s, c i • L (v i)‖ ^ 2
        ≤ (‖(L : H →L[𝕜] H')‖ * ‖∑ i ∈ s, c i • v i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_down 2
      _ = ‖(L : H →L[𝕜] H')‖ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * ‖∑ i ∈ s, c i • v i‖ ^ 2 := by gcongr; linarith
      _ ≤ (‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * (B * ∑ i ∈ s, ‖c i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hr.norm_sum_sq_le s c) (by positivity)
      _ = ((‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B) * ∑ i ∈ s, ‖c i‖ ^ 2 := by ring

/-- Equivalence of existence of Riesz sequence bounds under `L : H ≃L[𝕜] H'`. -/
theorem exists_isRieszSequence_map_continuousLinearEquiv_iff (L : H ≃L[𝕜] H') :
    (∃ A B : ℝ, IsRieszSequence 𝕜 (fun i ↦ L (v i)) A B) ↔
      ∃ A B : ℝ, IsRieszSequence 𝕜 v A B :=
  ⟨fun ⟨_, _, hr⟩ ↦ ⟨_, _, by
      simpa [ContinuousLinearEquiv.symm_apply_apply] using
        isRieszSequence_map_continuousLinearEquiv L.symm hr⟩,
    fun ⟨_, _, hr⟩ ↦ ⟨_, _, isRieszSequence_map_continuousLinearEquiv L hr⟩⟩

private lemma dense_span_range_map_cle (L : H ≃L[𝕜] H')
    (hd : Dense (Submodule.span 𝕜 (Set.range v) : Set H)) :
    Dense (Submodule.span 𝕜 (Set.range fun i ↦ L (v i)) : Set H') := by
  have himg : ((L : H → H') '' (Submodule.span 𝕜 (Set.range v) : Set H)) =
      (Submodule.span 𝕜 (Set.range fun i ↦ L (v i)) : Set H') := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact Submodule.span_induction (fun z ⟨i, hz⟩ ↦ hz ▸ Submodule.subset_span ⟨i, rfl⟩)
        (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    · intro hy; refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      exact Submodule.span_induction
        (fun z ⟨i, hz⟩ ↦ by subst hz; simpa using Submodule.subset_span (Set.mem_range_self i))
        (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  rw [← himg]
  exact L.surjective.denseRange.dense_image L.continuous hd

/-- Transfer of `IsRieszBasis` along a continuous linear equivalence `L : H ≃L[𝕜] H'`. -/
theorem isRieszBasis_map_continuousLinearEquiv {A B : ℝ} (L : H ≃L[𝕜] H')
    (hb : IsRieszBasis 𝕜 v A B) :
    IsRieszBasis 𝕜 (fun i ↦ L (v i))
      (A / (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1)) ((‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B) :=
  isRieszBasis_iff.mpr
    ⟨isRieszSequence_map_continuousLinearEquiv L (isRieszBasis_iff.mp hb).1,
      dense_span_range_map_cle L (isRieszBasis_iff.mp hb).2⟩

/-- Equivalence of existence of Riesz basis bounds under `L : H ≃L[𝕜] H'`. -/
theorem exists_isRieszBasis_map_continuousLinearEquiv_iff (L : H ≃L[𝕜] H') :
    (∃ A B : ℝ, IsRieszBasis 𝕜 (fun i ↦ L (v i)) A B) ↔
      ∃ A B : ℝ, IsRieszBasis 𝕜 v A B :=
  ⟨fun ⟨_, _, hb⟩ ↦ ⟨_, _, by
      simpa [ContinuousLinearEquiv.symm_apply_apply] using
        isRieszBasis_map_continuousLinearEquiv L.symm hb⟩,
    fun ⟨_, _, hb⟩ ↦ ⟨_, _, isRieszBasis_map_continuousLinearEquiv L hb⟩⟩

section CompleteTransfer

variable [CompleteSpace H] [CompleteSpace H']

/-- Transfer of `IsBesselFamily` along a continuous linear equivalence `L : H ≃L[𝕜] H'`. -/
theorem isBesselFamily_map_continuousLinearEquiv {B : ℝ} (L : H ≃L[𝕜] H')
    (hv : IsBesselFamily 𝕜 v B) :
    IsBesselFamily 𝕜 (fun i ↦ L (v i)) ((‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg (by positivity) hv.nonneg, fun y ↦ ?_⟩
  have hinner : ∀ i : ι, ‖⟪L (v i), y⟫_𝕜‖ ^ 2 = ‖⟪v i, (L : H →L[𝕜] H').adjoint y⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      change ‖⟪(L : H →L[𝕜] H') (v i), y⟫_𝕜‖ ^ 2 = _
      rw [← ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hinner]
  refine ⟨hv.summable _, (hv.tsum_le _).trans ?_⟩
  have hnorm : ‖(L : H →L[𝕜] H').adjoint y‖ ≤ ‖(L : H →L[𝕜] H')‖ * ‖y‖ := by
    simpa [LinearIsometryEquiv.norm_map] using (L : H →L[𝕜] H').adjoint.le_opNorm y
  calc B * ‖(L : H →L[𝕜] H').adjoint y‖ ^ 2
      ≤ B * (‖(L : H →L[𝕜] H')‖ * ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hv.nonneg
    _ = ‖(L : H →L[𝕜] H')‖ ^ 2 * B * ‖y‖ ^ 2 := by ring
    _ ≤ (‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B * ‖y‖ ^ 2 := by
        gcongr
        · exact hv.nonneg
        · linarith

/-- Equivalence of existence of a Bessel bound under `L : H ≃L[𝕜] H'`. -/
theorem exists_isBesselFamily_map_continuousLinearEquiv_iff (L : H ≃L[𝕜] H') :
    (∃ B : ℝ, IsBesselFamily 𝕜 (fun i ↦ L (v i)) B) ↔ ∃ B : ℝ, IsBesselFamily 𝕜 v B :=
  ⟨fun ⟨_, hv⟩ ↦ ⟨_, by
      simpa [ContinuousLinearEquiv.symm_apply_apply] using
        isBesselFamily_map_continuousLinearEquiv L.symm hv⟩,
    fun ⟨_, hv⟩ ↦ ⟨_, isBesselFamily_map_continuousLinearEquiv L hv⟩⟩

/-- Transfer of `IsHilbertFrame` along a continuous linear equivalence `L : H ≃L[𝕜] H'`. -/
theorem isHilbertFrame_map_continuousLinearEquiv {A B : ℝ} (L : H ≃L[𝕜] H')
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsHilbertFrame 𝕜 (fun i ↦ L (v i))
      (A / (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1)) ((‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B) := by
  have hf' := isHilbertFrame_iff.mp hf
  have hLsymm_pos : 0 < ‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1 := by positivity
  have hL_ge : 1 ≤ ‖(L : H →L[𝕜] H')‖ ^ 2 + 1 := by linarith [sq_nonneg ‖(L : H →L[𝕜] H')‖]
  have hA_le : A / (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) ≤ A :=
    div_le_self hf'.1.le (by linarith [sq_nonneg ‖(L.symm : H' →L[𝕜] H)‖])
  have hB_le : B ≤ (‖(L : H →L[𝕜] H')‖ ^ 2 + 1) * B :=
    le_mul_of_one_le_left (hf'.1.trans_le hf'.2.1).le hL_ge
  have hb := isBesselFamily_map_continuousLinearEquiv L hf.isBesselFamily
  refine isHilbertFrame_iff.mpr ⟨div_pos hf'.1 hLsymm_pos, hA_le.trans (hf'.2.1.trans hB_le),
    fun y ↦ ⟨hb.summable y, ?_, hb.tsum_le y⟩⟩
  have hinner : ∀ i : ι, ‖⟪L (v i), y⟫_𝕜‖ ^ 2 = ‖⟪v i, (L : H →L[𝕜] H').adjoint y⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      change ‖⟪(L : H →L[𝕜] H') (v i), y⟫_𝕜‖ ^ 2 = _
      rw [← ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hinner]
  have hy_id : (L.symm : H' →L[𝕜] H).adjoint ((L : H →L[𝕜] H').adjoint y) = y := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
    have hcomp : (L : H →L[𝕜] H').comp (L.symm : H' →L[𝕜] H) = ContinuousLinearMap.id 𝕜 H' := by
      ext z; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hnorm_y : ‖y‖ ≤ ‖(L.symm : H' →L[𝕜] H)‖ * ‖(L : H →L[𝕜] H').adjoint y‖ := by
    conv_lhs => rw [← hy_id]
    simpa [LinearIsometryEquiv.norm_map] using
      (L.symm : H' →L[𝕜] H).adjoint.le_opNorm ((L : H →L[𝕜] H').adjoint y)
  have hlow_y : ‖y‖ ^ 2 ≤
      (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) * ‖(L : H →L[𝕜] H').adjoint y‖ ^ 2 := by
    calc ‖y‖ ^ 2 ≤ (‖(L.symm : H' →L[𝕜] H)‖ * ‖(L : H →L[𝕜] H').adjoint y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_y 2
      _ = ‖(L.symm : H' →L[𝕜] H)‖ ^ 2 * ‖(L : H →L[𝕜] H').adjoint y‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) * ‖(L : H →L[𝕜] H').adjoint y‖ ^ 2 := by
          gcongr; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hLsymm_pos]
  calc A * ‖y‖ ^ 2
      ≤ A * ((‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) * ‖(L : H →L[𝕜] H').adjoint y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlow_y hf'.1.le
    _ = (A * ‖(L : H →L[𝕜] H').adjoint y‖ ^ 2) * (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) := by ring
    _ ≤ (∑' i, ‖⟪v i, (L : H →L[𝕜] H').adjoint y⟫_𝕜‖ ^ 2) *
          (‖(L.symm : H' →L[𝕜] H)‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (hf'.2.2 _).2.1 hLsymm_pos.le

/-- Equivalence of existence of frame bounds under `L : H ≃L[𝕜] H'`. -/
theorem exists_isHilbertFrame_map_continuousLinearEquiv_iff (L : H ≃L[𝕜] H') :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 (fun i ↦ L (v i)) A B) ↔
      ∃ A B : ℝ, IsHilbertFrame 𝕜 v A B :=
  ⟨fun ⟨_, _, hf⟩ ↦ ⟨_, _, by
      simpa [ContinuousLinearEquiv.symm_apply_apply] using
        isHilbertFrame_map_continuousLinearEquiv L.symm hf⟩,
    fun ⟨_, _, hf⟩ ↦ ⟨_, _, isHilbertFrame_map_continuousLinearEquiv L hf⟩⟩

/-- Invariance of overcomplete frames under continuous linear equivalences `L : H ≃L[𝕜] H'`. -/
theorem isOvercompleteFrame_map_continuousLinearEquiv_iff (L : H ≃L[𝕜] H') :
    (∃ A B : ℝ, IsOvercompleteFrame 𝕜 (fun i ↦ L (v i)) A B) ↔
      ∃ A B : ℝ, IsOvercompleteFrame 𝕜 v A B := by
  simp only [isOvercompleteFrame_iff, exists_and_right,
    exists_isHilbertFrame_map_continuousLinearEquiv_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrb := not_congr (exists_isRieszBasis_map_continuousLinearEquiv_iff (v := v) L)
  push Not at hrb
  exact hrb

end CompleteTransfer

end ContinuousLinearEquivTransfer

/-! ### Synthesis-kernel characterization of overcomplete frames -/

section KernelCriteria

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {v : ι → H}

private lemma orthonormal_lp_single_one [DecidableEq ι] :
    Orthonormal 𝕜 (fun i : ι ↦ lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [lp.norm_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by norm_num) i (1 : 𝕜)]
  · dsimp only
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hij, inner_zero_right]

private lemma dense_span_lp_single_one [DecidableEq ι] :
    Dense (Submodule.span 𝕜
      (Set.range fun i : ι ↦ lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜)) :
      Set (lp (fun _ : ι ↦ 𝕜) 2)) := by
  intro c
  refine mem_closure_of_tendsto (lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by norm_num) c)
    (Filter.Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun i _ ↦ ?_)
  have hsmul : lp.single (E := fun _ : ι ↦ 𝕜) 2 i (c i) =
      c i • lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜) := by
    ext k
    simp only [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma isRieszBasis_lp_single_one [DecidableEq ι] :
    IsRieszBasis 𝕜 (fun i : ι ↦ lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜)) 1 1 :=
  isRieszBasis_iff.mpr ⟨orthonormal_lp_single_one.isRieszSequence, dense_span_lp_single_one⟩

private lemma synthesisCLM_eq_of_isBesselFamily {B₁ B₂ : ℝ} (hv₁ : IsBesselFamily 𝕜 v B₁)
    (hv₂ : IsBesselFamily 𝕜 v B₂) : hv₁.synthesisCLM = hv₂.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, IsBesselFamily.synthesisCLM_def]
  congr 1; ext x i
  rw [IsBesselFamily.analysisCLM_apply, IsBesselFamily.analysisCLM_apply]

/-- Given an `(A, B)`-Hilbert frame `v`, `v` is a Riesz basis (for some bounds) iff the synthesis
operator `hf.isBesselFamily.synthesisCLM` has trivial kernel. -/
theorem IsHilbertFrame.isRieszBasis_iff_ker_synthesisCLM_eq_bot {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    (∃ A' B' : ℝ, IsRieszBasis 𝕜 v A' B') ↔
      LinearMap.ker hf.isBesselFamily.synthesisCLM.toLinearMap = ⊥ := by
  classical
  constructor
  · rintro ⟨A', B', hb⟩
    have hr := (isRieszBasis_iff.mp hb).1
    have hr' := isRieszSequence_iff.mp hr
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hlow := hr.le_norm_synthesisCLM_sq c
    rw [synthesisCLM_eq_of_isBesselFamily hr.isBesselFamily hf.isBesselFamily] at hlow
    have hUc : hf.isBesselFamily.synthesisCLM c = 0 := LinearMap.mem_ker.mp hc
    rw [hUc, norm_zero, zero_pow two_ne_zero] at hlow
    have hcn : ‖c‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlow hr'.1) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hcn)
  · intro hker
    have hsurj : Function.Surjective hf.isBesselFamily.synthesisCLM :=
      hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
    let e : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective
      hf.isBesselFamily.synthesisCLM hker (LinearMap.range_eq_top.mpr hsurj)
    have hv_eq : v = fun i ↦ e (lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜)) := by
      ext i; change v i = hf.isBesselFamily.synthesisCLM (lp.single 2 i 1)
      rw [hf.isBesselFamily.synthesisCLM_single, one_smul]
    rw [hv_eq]
    exact ⟨_, _, isRieszBasis_map_continuousLinearEquiv e isRieszBasis_lp_single_one⟩

/-- Given an `(A, B)`-Hilbert frame `v`, `v` is overcomplete iff the synthesis operator
`hf.isBesselFamily.synthesisCLM` has nontrivial kernel. -/
theorem IsHilbertFrame.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsOvercompleteFrame 𝕜 v A B ↔
      LinearMap.ker hf.isBesselFamily.synthesisCLM.toLinearMap ≠ ⊥ := by
  rw [isOvercompleteFrame_iff, and_iff_right hf, ne_eq,
    ← hf.isRieszBasis_iff_ker_synthesisCLM_eq_bot]
  push Not; rfl

/-- A family `v : ι → H` is an overcomplete frame (for some bounds `A, B`) iff it is a Bessel
family whose synthesis operator is surjective with nontrivial kernel. -/
theorem isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot :
    (∃ A B : ℝ, IsOvercompleteFrame 𝕜 v A B) ↔
      ∃ (B : ℝ) (hv : IsBesselFamily 𝕜 v B),
        Function.Surjective hv.synthesisCLM ∧ LinearMap.ker hv.synthesisCLM.toLinearMap ≠ ⊥ := by
  constructor
  · rintro ⟨A, B, ho⟩
    refine ⟨B, ho.isHilbertFrame.isBesselFamily,
      ho.isHilbertFrame.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp
        ⟨A, B, ho.isHilbertFrame⟩,
      ho.isHilbertFrame.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot.mp ho⟩
  · rintro ⟨B, hv, hsurj, hker⟩
    obtain ⟨A, B', hf⟩ := hv.exists_isHilbertFrame_iff_surjective_synthesisCLM.mpr hsurj
    refine ⟨A, B', hf.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot.mpr ?_⟩
    rwa [← synthesisCLM_eq_of_isBesselFamily hv hf.isBesselFamily]

/-- A family `v : ι → H` is an overcomplete frame (for some bounds) iff it is a Hilbert frame and
admits a nonzero `ℓ²`-sequence `c` with `HasSum (fun i ↦ c i • v i) 0`. -/
theorem isOvercompleteFrame_iff_exists_hasSum_zero :
    (∃ A B : ℝ, IsOvercompleteFrame 𝕜 v A B) ↔
      (∃ A B : ℝ, IsHilbertFrame 𝕜 v A B) ∧
        ∃ c : lp (fun _ : ι ↦ 𝕜) 2, c ≠ 0 ∧ HasSum (fun i ↦ c i • v i) 0 := by
  constructor
  · rintro ⟨A, B, ho⟩
    refine ⟨⟨A, B, ho.isHilbertFrame⟩, ?_⟩
    have hne := ho.isHilbertFrame.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot.mp ho
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hUc : ho.isHilbertFrame.isBesselFamily.synthesisCLM c = 0 := LinearMap.mem_ker.mp hc_mem
    exact ⟨c, hc_ne, hUc ▸ ho.isHilbertFrame.isBesselFamily.hasSum_synthesisCLM c⟩
  · rintro ⟨⟨A, B, hf⟩, c, hc_ne, hzero⟩
    refine ⟨A, B, hf.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot.mpr ?_⟩
    have hUc : hf.isBesselFamily.synthesisCLM c = 0 :=
      (hf.isBesselFamily.hasSum_synthesisCLM c).unique hzero
    exact (Submodule.ne_bot_iff _).mpr ⟨c, LinearMap.mem_ker.mpr hUc, hc_ne⟩

end KernelCriteria

/-! ### Orthogonal projections of Hilbert bases and overcompleteness witnesses -/

section OrthogonalProjectionFrame

section ProjectionBasic

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The orthogonal projection of a `HilbertBasis` onto any complete submodule `K` is a Parseval
frame for `K`. -/
theorem isParsevalFrame_orthogonalProjectionOnto_hilbertBasis (b : HilbertBasis ι 𝕜 H)
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] :
    IsParsevalFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (b i)) := by
  have hb := b.isParsevalFrame
  rw [isParsevalFrame_iff, isHilbertFrame_iff] at hb ⊢
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hinner : ∀ i : ι, ‖⟪K.orthogonalProjectionOnto (b i), x⟫_𝕜‖ ^ 2 = ‖⟪b i, (x : H)⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      have hsub : ⟪(b i) - K.starProjection (b i), (x : H)⟫_𝕜 = 0 :=
        Submodule.starProjection_inner_eq_zero (b i) (x : H) x.property
      rw [inner_sub_left, sub_eq_zero] at hsub
      change ‖⟪(K.orthogonalProjectionOnto (b i) : H), (x : H)⟫_𝕜‖ ^ 2 = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hsub]
  simp_rw [hinner]
  simpa using hb.2.2 (x : H)

end ProjectionBasic

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The orthogonal projection of a `HilbertBasis` onto a proper complete submodule `K ≠ ⊤` is an
overcomplete Parseval frame for `K`. -/
theorem isOvercompleteFrame_orthogonalProjectionOnto_hilbertBasis (b : HilbertBasis ι 𝕜 H)
    {K : Submodule 𝕜 H} [K.HasOrthogonalProjection] (hK : K ≠ ⊤) :
    IsOvercompleteFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (b i)) 1 1 := by
  have hK_closed : IsClosed (K : Set H) := by
    rw [← Submodule.orthogonal_orthogonal K]
    exact Submodule.isClosed_orthogonal Kᗮ
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hp := isParsevalFrame_orthogonalProjectionOnto_hilbertBasis b K
  rw [isParsevalFrame_iff] at hp
  refine hp.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot.mpr ?_
  have hKorth : Kᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hK
  obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKorth
  let c : lp (fun _ : ι ↦ 𝕜) 2 := b.repr y
  have hc0 : c ≠ 0 := fun h ↦ hy0 (b.repr.injective (by simpa [c] using h))
  refine (Submodule.ne_bot_iff _).mpr ⟨c, LinearMap.mem_ker.mpr ?_, hc0⟩
  change hp.isBesselFamily.synthesisCLM c = 0
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [hp.isBesselFamily.inner_synthesisCLM_left, inner_zero_left]
  have hTx : hp.isBesselFamily.analysisCLM x = b.repr (x : H) := by
    ext i
    rw [hp.isBesselFamily.analysisCLM_apply, b.repr_apply_apply]
    have hsub : ⟪b i - K.starProjection (b i), (x : H)⟫_𝕜 = 0 :=
      Submodule.starProjection_inner_eq_zero (b i) (x : H) x.property
    rw [inner_sub_left, sub_eq_zero] at hsub
    change ⟪(K.orthogonalProjectionOnto (b i) : H), (x : H)⟫_𝕜 = ⟪b i, (x : H)⟫_𝕜
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hsub]
  rw [hTx, b.repr.inner_map_map]
  exact inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal K y).mp hyK (x : H) x.property)

/-- Characterization of when the orthogonal projection of a Hilbert basis onto a complete submodule
`K` is an overcomplete frame: iff `K ≠ ⊤`. -/
theorem isOvercompleteFrame_orthogonalProjectionOnto_hilbertBasis_iff (b : HilbertBasis ι 𝕜 H)
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] :
    IsOvercompleteFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (b i)) 1 1 ↔ K ≠ ⊤ := by
  refine ⟨fun ho htop ↦ ?_, isOvercompleteFrame_orthogonalProjectionOnto_hilbertBasis b⟩
  subst htop
  have : CompleteSpace (⊤ : Submodule 𝕜 H) := (isClosed_univ (X := H)).completeSpace_coe
  have hp := isParsevalFrame_orthogonalProjectionOnto_hilbertBasis b (⊤ : Submodule 𝕜 H)
  rw [isParsevalFrame_iff] at hp
  have hker := hp.isOvercompleteFrame_iff_ker_synthesisCLM_ne_bot.mp ho
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hUc : hp.isBesselFamily.synthesisCLM c = 0 := LinearMap.mem_ker.mp hc_mem
  have hzero : b.repr.symm c = 0 := by
    refine ext_inner_right 𝕜 fun z ↦ ?_
    let x : (⊤ : Submodule 𝕜 H) := ⟨z, trivial⟩
    have hx : ⟪hp.isBesselFamily.synthesisCLM c, x⟫_𝕜 = 0 := by rw [hUc, inner_zero_left]
    rw [hp.isBesselFamily.inner_synthesisCLM_left] at hx
    have hTx : hp.isBesselFamily.analysisCLM x = b.repr z := by
      ext i; rw [hp.isBesselFamily.analysisCLM_apply, b.repr_apply_apply]
      change ⟪((⊤ : Submodule 𝕜 H).orthogonalProjectionOnto (b i) : H), z⟫_𝕜 = ⟪b i, z⟫_𝕜
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_top,
        ContinuousLinearMap.id_apply]
    calc ⟪b.repr.symm c, z⟫_𝕜 = ⟪b.repr (b.repr.symm c), b.repr z⟫_𝕜 :=
          (b.repr.inner_map_map (b.repr.symm c) z).symm
      _ = ⟪c, b.repr z⟫_𝕜 := by rw [b.repr.apply_symm_apply]
      _ = 0 := by rwa [← hTx]
      _ = ⟪0, z⟫_𝕜 := (inner_zero_left z).symm
  exact hc_ne (b.repr.symm.injective (hzero.trans (map_zero _).symm))

/-- Concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: projecting the standard
orthonormal basis onto the proper line `K = span {e₀}` yields a `(1, 1)`-overcomplete frame. -/
theorem exists_isOvercompleteFrame_orthogonalProjection_witness :
    ∃ (K : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      Nonempty K ∧ ∃ v : Fin 2 → K, IsOvercompleteFrame ℂ v 1 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {b 0}
  have hKne : K ≠ ⊤ := fun htop ↦ by
    have hb1 : b 1 ∈ K := htop ▸ trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb1
    have h01 : ⟪b 0, b 1⟫_ℂ = 0 := b.orthonormal.2 (by decide)
    have hc0 : c = 0 := by
      rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0] at h01
      simpa using h01
    have hnorm : ‖b 1‖ = 0 := by rw [← hc, hc0, zero_smul, norm_zero]
    have h1 : ‖b 1‖ = 1 := b.orthonormal.1 1
    linarith
  exact ⟨K, ⟨⟨b 0, Submodule.subset_span (Set.mem_singleton _)⟩⟩,
    fun i ↦ K.orthogonalProjectionOnto (b i),
    isOvercompleteFrame_orthogonalProjectionOnto_hilbertBasis b hKne⟩

end OrthogonalProjectionFrame

/-! ### Commuting semigroup orbits, separability, and frame-vector equivalence -/

section CommutingSemigroupOrbit

section OrbitBasic

variable {𝕜 H d : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [Fintype d]

/-- The semigroup orbit `(∏_{i ∈ d} (T i)^{α i}) φ` generated by a family of bounded linear
operators `T : d → H →L[𝕜] H` acting on a vector `φ : H`, ordered canonically via a well-order
on `d`. -/
def commutingOrbit (T : d → H →L[𝕜] H) (φ : H) (α : d → ℕ) : H :=
  let _ : LinearOrder d := @linearOrderOfSTO d WellOrderingRel inferInstance (Classical.decRel _)
  (((Finset.univ : Finset d).sort (· ≤ ·)).map fun i ↦ T i ^ α i).prod φ

/-- Definitional equation for `InnerProductSpace.commutingOrbit`. -/
theorem commutingOrbit_def (T : d → H →L[𝕜] H) (φ : H) (α : d → ℕ) :
    commutingOrbit T φ α =
      (let _ : LinearOrder d :=
        @linearOrderOfSTO d WellOrderingRel inferInstance (Classical.decRel _)
       (((Finset.univ : Finset d).sort (· ≤ ·)).map fun i ↦ T i ^ α i).prod φ) := by
  rfl

private noncomputable def orbitOp (T : d → H →L[𝕜] H) (α : d → ℕ) : H →L[𝕜] H :=
  let _ : LinearOrder d := @linearOrderOfSTO d WellOrderingRel inferInstance (Classical.decRel _)
  (((Finset.univ : Finset d).sort (· ≤ ·)).map fun i ↦ T i ^ α i).prod

private lemma orbitOp_eq_noncommProd {T : d → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (α : d → ℕ) :
    orbitOp T α = (Finset.univ : Finset d).noncommProd (fun i ↦ T i ^ α i)
      (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j)) := by
  let _ : LinearOrder d := @linearOrderOfSTO d WellOrderingRel inferInstance (Classical.decRel _)
  have hcommPow : (↑(Finset.univ : Finset d) : Set d).Pairwise
      (Function.onFun Commute fun i ↦ T i ^ α i) :=
    fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j)
  have hsort : ((Finset.univ : Finset d).sort (· ≤ ·)).toFinset = Finset.univ := by
    ext x; simp
  rw [orbitOp, ← Finset.noncommProd_toFinset ((Finset.univ : Finset d).sort (· ≤ ·))
    (fun i ↦ T i ^ α i) (by rw [hsort]; exact hcommPow)
    (Finset.sort_nodup (Finset.univ : Finset d) (· ≤ ·))]
  exact Finset.noncommProd_congr hsort (fun _ _ ↦ rfl) _

/-- At the zero multi-index `0`, `commutingOrbit T φ 0 = φ`. -/
@[simp] theorem commutingOrbit_zero (T : d → H →L[𝕜] H) (φ : H) :
    commutingOrbit T φ 0 = φ := by
  let _ : LinearOrder d := @linearOrderOfSTO d WellOrderingRel inferInstance (Classical.decRel _)
  have hprod : (((Finset.univ : Finset d).sort (· ≤ ·)).map fun i ↦ T i ^ (0 : ℕ)).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp
  change (((Finset.univ : Finset d).sort (· ≤ ·)).map fun i ↦ T i ^ (0 : ℕ)).prod φ = φ
  rw [hprod, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Additivity law for commuting operator orbits:
`commutingOrbit T φ (α + β) = commutingOrbit T (commutingOrbit T φ β) α`. -/
theorem commutingOrbit_add {T : d → H →L[𝕜] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i)
    (φ : H) (α β : d → ℕ) :
    commutingOrbit T φ (α + β) = commutingOrbit T (commutingOrbit T φ β) α := by
  change orbitOp T (α + β) φ = orbitOp T α (orbitOp T β φ)
  rw [orbitOp_eq_noncommProd hcomm (α + β), orbitOp_eq_noncommProd hcomm α,
    orbitOp_eq_noncommProd hcomm β, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def]
  refine congrArg (fun A : H →L[𝕜] H ↦ A φ) ?_
  have hcommA : (↑(Finset.univ : Finset d) : Set d).Pairwise
      (Function.onFun Commute fun i ↦ T i ^ α i) :=
    fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j)
  have hcommB : (↑(Finset.univ : Finset d) : Set d).Pairwise
      (Function.onFun Commute fun i ↦ T i ^ β i) :=
    fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (β i) (β j)
  have hcommBA : (↑(Finset.univ : Finset d) : Set d).Pairwise
      fun i j ↦ Commute (T i ^ β i) (T j ^ α j) :=
    fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (β i) (α j)
  have hmul := Finset.noncommProd_mul_distrib (s := (Finset.univ : Finset d))
    (fun i ↦ T i ^ α i) (fun i ↦ T i ^ β i) hcommA hcommB hcommBA
  refine (Finset.noncommProd_congr rfl (fun i _ ↦ pow_add (T i) (α i) (β i)) _).trans ?_
  exact hmul

/-- Intertwining property of `commutingOrbit`: any bounded operator `L : H →L[𝕜] H'` satisfying
`L ∘L T i = V i ∘L L` for all `i : d` intertwines `commutingOrbit T` and `commutingOrbit V`. -/
theorem apply_commutingOrbit {H' : Type*} [NormedAddCommGroup H'] [NormedSpace 𝕜 H']
    (L : H →L[𝕜] H') {T : d → H →L[𝕜] H} {V : d → H' →L[𝕜] H'}
    (hcommT : ∀ i j, T i ∘L T j = T j ∘L T i) (hcommV : ∀ i j, V i ∘L V j = V j ∘L V i)
    (hint : ∀ i : d, L ∘L T i = V i ∘L L) (φ : H) (α : d → ℕ) :
    L (commutingOrbit T φ α) = commutingOrbit V (L φ) α := by
  classical
  have hint_pow : ∀ (i : d) (n : ℕ), L ∘L (T i ^ n) = (V i ^ n) ∘L L := fun i n ↦ by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.comp_assoc, hint i, ContinuousLinearMap.comp_assoc, ih,
        ← ContinuousLinearMap.comp_assoc]
  change L (orbitOp T α φ) = orbitOp V α (L φ)
  rw [orbitOp_eq_noncommProd hcommT, orbitOp_eq_noncommProd hcommV]
  suffices ∀ s : Finset d,
      (∀ (htT : (↑s : Set d).Pairwise (Function.onFun Commute fun i ↦ T i ^ α i))
         (htV : (↑s : Set d).Pairwise (Function.onFun Commute fun i ↦ V i ^ α i)),
        L ∘L s.noncommProd (fun i ↦ T i ^ α i) htT =
          s.noncommProd (fun i ↦ V i ^ α i) htV ∘L L) by
    exact congrArg (fun f : H →L[𝕜] H' ↦ f φ) (this Finset.univ _ _)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro htT htV
    rw [Finset.noncommProd_empty, Finset.noncommProd_empty, ContinuousLinearMap.one_def]
    ext x; simp
  | @insert a s ha ih =>
    intro htT htV
    conv_lhs => rw [Finset.noncommProd_insert_of_notMem s a _ htT ha, ContinuousLinearMap.mul_def]
    conv_rhs => rw [Finset.noncommProd_insert_of_notMem s a _ htV ha, ContinuousLinearMap.mul_def]
    rw [← ContinuousLinearMap.comp_assoc, hint_pow a (α a),
      ContinuousLinearMap.comp_assoc, ih _ _, ← ContinuousLinearMap.comp_assoc]

/-- Specialization of `commutingOrbit` to `Fin 2`:
`commutingOrbit T φ ![i, j] = (T 0 ^ i) ((T 1 ^ j) φ)`. -/
theorem commutingOrbit_finTwo {T : Fin 2 → H →L[𝕜] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i)
    (φ : H) (i j : ℕ) :
    commutingOrbit T φ ![i, j] = (T 0 ^ i) ((T 1 ^ j) φ) := by
  change orbitOp T ![i, j] φ = ((T 0 ^ i) ∘L (T 1 ^ j)) φ
  rw [orbitOp_eq_noncommProd hcomm]
  refine congrArg (fun A : H →L[𝕜] H ↦ A φ) ?_
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  calc (Finset.univ : Finset (Fin 2)).noncommProd (fun k ↦ T k ^ ![i, j] k)
        (fun k _ m _ _ ↦ (show Commute (T k) (T m) from hcomm k m).pow_pow _ _)
      = (insert (0 : Fin 2) ({1} : Finset (Fin 2))).noncommProd (fun k ↦ T k ^ ![i, j] k)
          (by rw [← huniv]; exact fun k _ m _ _ ↦
            (show Commute (T k) (T m) from hcomm k m).pow_pow _ _) :=
          Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _
    _ = (T 0 ^ ![i, j] 0) * ({1} : Finset (Fin 2)).noncommProd (fun k ↦ T k ^ ![i, j] k) _ :=
          Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide)
    _ = (T 0 ^ i) ∘L (T 1 ^ j) := by
          rw [Finset.noncommProd_singleton, ContinuousLinearMap.mul_def]; rfl

end OrbitBasic

section CommutingOrbitFrameEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unconditional converse direction: if `commutingOrbit T φ` is a Hilbert frame and
`f = L φ` for a continuous linear equivalence `L : H ≃L[ℂ] H` commuting with every `T i`, then
`commutingOrbit T f` is also a Hilbert frame. -/
theorem isHilbertFrame_commutingOrbit_of_comm_equiv [CompleteSpace H] {d : Type*} [Fintype d]
    {T : d → H →L[ℂ] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) {φ f : H}
    (hφ : ∃ A B : ℝ, IsHilbertFrame ℂ (commutingOrbit T φ) A B) (L : H ≃L[ℂ] H)
    (hLcomm : ∀ i : d, L.toContinuousLinearMap ∘L T i = T i ∘L L.toContinuousLinearMap)
    (hf : L φ = f) : ∃ A' B' : ℝ, IsHilbertFrame ℂ (commutingOrbit T f) A' B' := by
  have heq : commutingOrbit T f = fun α ↦ L (commutingOrbit T φ α) := by
    ext α; exact hf ▸ (apply_commutingOrbit (L : H →L[ℂ] H) hcomm hcomm hLcomm φ α).symm
  rw [heq]
  exact (exists_isHilbertFrame_map_continuousLinearEquiv_iff L).mpr hφ

/-- Unconditional dynamical frame-vector equivalence on any finite-dimensional complex inner
product space `H`: if `T : d → H →L[ℂ] H` is pairwise commuting and both `commutingOrbit T φ`
and `commutingOrbit T f` are Hilbert frames for `H`, then `f = L φ` for a continuous linear
equivalence `L : H ≃L[ℂ] H` commuting with every `T i`. -/
theorem exists_comm_equiv_commutingOrbit_of_finiteDimensional [FiniteDimensional ℂ H]
    {d : Type*} [Fintype d] {T : d → H →L[ℂ] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) {φ f : H}
    (hφ : ∃ A B : ℝ, IsHilbertFrame ℂ (commutingOrbit T φ) A B)
    (hf : ∃ A' B' : ℝ, IsHilbertFrame ℂ (commutingOrbit T f) A' B') :
    ∃ L : H ≃L[ℂ] H,
      (∀ i : d, L.toContinuousLinearMap ∘L T i = T i ∘L L.toContinuousLinearMap) ∧ L φ = f := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let S : Subalgebra ℂ (H →L[ℂ] H) := Algebra.adjoin ℂ (Set.range T)
  have hS_comm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := fun A hA B hB ↦ by
    induction hA using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      induction hB using Algebra.adjoin_induction with
      | mem y hy => rcases hy with ⟨j, rfl⟩; exact hcomm i j
      | algebraMap r =>
        change (T i) * (algebraMap ℂ (H →L[ℂ] H) r) = (algebraMap ℂ (H →L[ℂ] H) r) * (T i)
        rw [Algebra.commutes]
      | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz]
      | mul y z _ _ hy hz => rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc]
    | algebraMap r => rw [Algebra.commutes]
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have horbit_mem : ∀ α : d → ℕ, orbitOp T α ∈ S := fun α ↦ by
    rw [orbitOp_eq_noncommProd hcomm]
    exact S.toSubmonoid.noncommProd_mem Finset.univ (fun i ↦ T i ^ α i) _
      fun i _ ↦ pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (α i)
  have hex_op : ∀ (v : H), (∃ A B : ℝ, IsHilbertFrame ℂ (commutingOrbit T v) A B) →
      ∀ y : H, ∃ A ∈ S, A v = y := fun v ⟨_, _, hv⟩ y ↦ by
    let ev : S →ₗ[ℂ] H :=
      { toFun := fun A ↦ (A : H →L[ℂ] H) v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let W : Submodule ℂ H := LinearMap.range ev
    have hW_closed : IsClosed (W : Set H) := W.isClosed_of_finiteDimensional
    have : CompleteSpace W := hW_closed.completeSpace_coe
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    have hW_orth : Wᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      refine hv.eq_zero_of_forall_inner_eq_zero fun α ↦ ?_
      have hmem : commutingOrbit T v α ∈ W :=
        LinearMap.mem_range.mpr ⟨⟨orbitOp T α, horbit_mem α⟩, rfl⟩
      exact (Submodule.mem_orthogonal W x).mp hx _ hmem
    have hW_top : W = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hW_orth
    have hyW : y ∈ W := hW_top ▸ trivial
    obtain ⟨⟨A, hA⟩, hAy⟩ := LinearMap.mem_range.mp hyW
    exact ⟨A, hA, hAy⟩
  obtain ⟨A, hA, hAφ⟩ := hex_op φ hφ f
  obtain ⟨B, hB, hBf⟩ := hex_op f hf φ
  have hBA : ∀ x : H, B (A x) = x := fun x ↦ by
    obtain ⟨C, hC, rfl⟩ := hex_op φ hφ x
    calc B (A (C φ)) = ((B * A) * C) φ := rfl
      _ = (C * (B * A)) φ := by rw [hS_comm (B * A) (mul_mem hB hA) C hC]
      _ = C (B (A φ)) := rfl
      _ = C φ := by rw [hAφ, hBf]
  have hAB : ∀ y : H, A (B y) = y := fun y ↦ by
    obtain ⟨C, hC, rfl⟩ := hex_op f hf y
    calc A (B (C f)) = ((A * B) * C) f := rfl
      _ = (C * (A * B)) f := by rw [hS_comm (A * B) (mul_mem hA hB) C hC]
      _ = C (A (B f)) := rfl
      _ = C f := by rw [hBf, hAφ]
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap A B
    (ContinuousLinearMap.ext hAB) (ContinuousLinearMap.ext hBA), fun i ↦ ?_, hAφ⟩
  exact hS_comm A hA (T i) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Unconditional dynamical frame-vector equivalence when the semigroup generator set `d` is
empty (`IsEmpty d`): any two vectors `φ, f : H` whose orbits are Hilbert frames are related by a
continuous linear equivalence `L : H ≃L[ℂ] H`. -/
theorem exists_comm_equiv_commutingOrbit_of_isEmpty [CompleteSpace H] {d : Type*} [Fintype d]
    [IsEmpty d] {T : d → H →L[ℂ] H} {φ f : H}
    (hφ : ∃ A B : ℝ, IsHilbertFrame ℂ (commutingOrbit T φ) A B)
    (hf : ∃ A' B' : ℝ, IsHilbertFrame ℂ (commutingOrbit T f) A' B') :
    ∃ L : H ≃L[ℂ] H,
      (∀ i : d, L.toContinuousLinearMap ∘L T i = T i ∘L L.toContinuousLinearMap) ∧ L φ = f := by
  rcases hφ with ⟨A, B, hφ'⟩
  let K : Submodule ℂ H := Submodule.span ℂ {φ}
  have hK_closed : IsClosed (K : Set H) := K.isClosed_of_finiteDimensional
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine hφ'.eq_zero_of_forall_inner_eq_zero fun α ↦ ?_
    have hα : α = 0 := funext fun i ↦ isEmptyElim i
    rw [hα, commutingOrbit_zero]
    exact (Submodule.mem_orthogonal K x).mp hx φ (Submodule.subset_span (Set.mem_singleton _))
  have hK_top : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK_orth
  have : FiniteDimensional ℂ H := by
    have : Module.Finite ℂ K := inferInstance
    exact Module.Finite.equiv ((LinearEquiv.ofEq K ⊤ hK_top).trans Submodule.topEquiv)
  exact exists_comm_equiv_commutingOrbit_of_finiteDimensional
    (fun i ↦ isEmptyElim i) ⟨A, B, hφ'⟩ hf

end CommutingOrbitFrameEquivalence

/-- Any complete inner product space over `𝕜` admitting a countably indexed Hilbert frame is
topologically separable (`SeparableSpace H`). -/
theorem separableSpace_of_countable_isHilbertFrame {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Countable ι]
    {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) : TopologicalSpace.SeparableSpace H := by
  have hsurj : Function.Surjective hf.isBesselFamily.synthesisCLM :=
    hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ι ↦ 𝕜) 2) :=
    lp.separableSpace (by norm_num)
  exact hsurj.denseRange.separableSpace hf.isBesselFamily.synthesisCLM.continuous

end CommutingSemigroupOrbit

end InnerProductSpace
