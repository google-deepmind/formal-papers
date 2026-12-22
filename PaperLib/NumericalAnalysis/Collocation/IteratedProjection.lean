module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Iterated and Modified Projection Methods for Second-Kind Operator Equations

Operator-theoretic foundations of projection (collocation), Sloan iterated projection, Kulkarni
modified projection, and iterated modified projection methods for linear operator equations of the
second kind `(I - K) φ = f`.

## Main declarations

- Operators and resolvent lifts:
  `IntegralEquation.kulkarniModifiedOp`, `IntegralEquation.kulkarniModifiedOp_def`,
  `IntegralEquation.kulkarniModifiedOp_apply`, `IntegralEquation.sub_kulkarniModifiedOp`,
  `IntegralEquation.id_sub_kulkarniModifiedOp_sub_id_sub`,
  `IntegralEquation.nystromResolventLift`, `IntegralEquation.nystromResolventLift_def`,
  `IntegralEquation.nystromResolventLift_apply`,
  `IntegralEquation.nystromResolventLift_comp_id_sub`,
  `IntegralEquation.id_sub_comp_nystromResolventLift`,
  `IntegralEquation.isUnit_id_sub_comp_of_isUnit_id_sub_comp_swap`,
  `IntegralEquation.inverse_id_sub_comp_eq_nystromResolventLift`,
  `IntegralEquation.sloanResolvent`, `IntegralEquation.sloanResolvent_def`,
  `IntegralEquation.sloanResolvent_apply`,
  `IntegralEquation.sloanResolvent_eq_nystromResolventLift`,
  `IntegralEquation.sloanResolvent_comp_id_sub`, `IntegralEquation.id_sub_comp_sloanResolvent`,
  `IntegralEquation.isUnit_id_sub_comp_comm`,
  `IntegralEquation.inverse_id_sub_comp_eq_sloanResolvent`.
- Exact algebraic residual identities and norm estimates:
  `IntegralEquation.proj_eq_self_of_colloc`, `IntegralEquation.proj_sloan_eq_colloc`,
  `IntegralEquation.sloan_sub_comp_proj_eq`, `IntegralEquation.id_sub_proj_comp_colloc_error`,
  `IntegralEquation.id_sub_comp_proj_sloan_error`,
  `IntegralEquation.sub_iteratedKulkarni_eq_apply_sub`,
  `IntegralEquation.id_sub_kulkarniModifiedOp_error`,
  `IntegralEquation.id_sub_iteratedKulkarni_error`,
  `IntegralEquation.norm_nystromResolventLift_le`, `IntegralEquation.norm_sloanResolvent_le`,
  `IntegralEquation.norm_inverse_id_sub_comp_le`,
  `IntegralEquation.norm_sub_colloc_le_of_left_inv`, `IntegralEquation.norm_sub_colloc_le`,
  `IntegralEquation.norm_sub_sloan_le_of_left_inv`, `IntegralEquation.norm_sub_sloan_le`,
  `IntegralEquation.norm_sub_sloan_le_of_isUnit_proj_comp`,
  `IntegralEquation.norm_sub_kulkarniModified_le_of_left_inv`,
  `IntegralEquation.norm_sub_kulkarniModified_le`,
  `IntegralEquation.norm_sub_iteratedKulkarni_le_of_left_inv`,
  `IntegralEquation.norm_sub_iteratedKulkarni_le`.
- Banach-space eventual stability, solution extractors, and uniform error bounds:
  `IntegralEquation.collocationApprox`, `IntegralEquation.sloanIteratedApprox`,
  `IntegralEquation.kulkarniModifiedApprox`, `IntegralEquation.iteratedKulkarniApprox`,
  `IntegralEquation.existsUnique_eq_of_isUnit`,
  `IntegralEquation.existsUnique_collocation_of_isUnit`,
  `IntegralEquation.existsUnique_kulkarniModified_of_isUnit`,
  `IntegralEquation.eventually_isUnit_id_sub_proj_comp`,
  `IntegralEquation.eventually_isUnit_id_sub_comp_proj`,
  `IntegralEquation.exists_eventually_norm_inverse_id_sub_proj_comp_le`,
  `IntegralEquation.exists_eventually_norm_inverse_id_sub_comp_proj_le`,
  `IntegralEquation.eventually_isUnit_id_sub_kulkarniModifiedOp`,
  `IntegralEquation.exists_eventually_norm_inverse_id_sub_kulkarniModifiedOp_le`,
  `IntegralEquation.eventually_existsUnique_collocation`,
  `IntegralEquation.eventually_collocationApprox_spec`,
  `IntegralEquation.eventually_proj_collocationApprox`,
  `IntegralEquation.eventually_proj_sloanIteratedApprox`,
  `IntegralEquation.eventually_sloanIteratedApprox_spec`,
  `IntegralEquation.eventually_existsUnique_kulkarniModified`,
  `IntegralEquation.eventually_kulkarniModifiedApprox_spec`,
  `IntegralEquation.exists_eventually_norm_sub_collocationApprox_le`,
  `IntegralEquation.exists_eventually_norm_sub_sloanIteratedApprox_le`,
  `IntegralEquation.exists_eventually_norm_sub_kulkarniModifiedApprox_le`,
  `IntegralEquation.eventually_norm_sub_iteratedKulkarniApprox_le`,
  `IntegralEquation.exists_eventually_norm_sub_iteratedKulkarniApprox_le`.
- Two-dimensional Euclidean witness:
  `IntegralEquation.twoDimProjCLM`, `IntegralEquation.twoDimKernelCLM`,
  `IntegralEquation.twoDimProjCLM_comp_self`,
  `IntegralEquation.exists_twoDim_iteratedProjection_witness`.

## References

* Gobinda Rakshit, Shashank K. Shukla, Akshay S. Rane, *A note on improvement by iteration for
  the approximate solutions of second kind Fredholm integral equations with Green's kernels*,
  arXiv:2406.12343 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace IntegralEquation

/-! ### Kulkarni Modified Projection, Nyström Resolvent Lift, and Sloan Resolvent -/

section KulkarniModifiedOp

variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module 𝕜 E]

/-- Kulkarni's modified projection operator `K^M = P K + K P - P K P` associated with continuous
`𝕜`-linear endomorphisms `P` and `K` on `E`. -/
def kulkarniModifiedOp (P K : E →L[𝕜] E) : E →L[𝕜] E :=
  P.comp K + K.comp P - P.comp (K.comp P)

/-- Definitional formula for `IntegralEquation.kulkarniModifiedOp`. -/
theorem kulkarniModifiedOp_def (P K : E →L[𝕜] E) :
    kulkarniModifiedOp P K = P.comp K + K.comp P - P.comp (K.comp P) := by
  rfl

@[simp, grind =]
theorem kulkarniModifiedOp_apply (P K : E →L[𝕜] E) (u : E) :
    kulkarniModifiedOp P K u = P (K u) + K (P u) - P (K (P u)) := by
  rfl

@[simp]
theorem kulkarniModifiedOp_zero_left (K : E →L[𝕜] E) :
    kulkarniModifiedOp (0 : E →L[𝕜] E) K = 0 := by
  ext u
  simp

@[simp]
theorem kulkarniModifiedOp_zero_right (P : E →L[𝕜] E) :
    kulkarniModifiedOp P (0 : E →L[𝕜] E) = 0 := by
  ext u
  simp

@[simp]
theorem kulkarniModifiedOp_id_left (K : E →L[𝕜] E) :
    kulkarniModifiedOp (ContinuousLinearMap.id 𝕜 E) K = K := by
  ext u
  simp

/-- Exact residual factorization `K - K^M = (I - P) K (I - P)` for Kulkarni's modified projection
operator. -/
theorem sub_kulkarniModifiedOp (P K : E →L[𝕜] E) :
    K - kulkarniModifiedOp P K =
      (ContinuousLinearMap.id 𝕜 E - P).comp (K.comp (ContinuousLinearMap.id 𝕜 E - P)) := by
  ext u
  simp only [sub_apply, kulkarniModifiedOp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_sub]
  abel

/-- Difference identity `(I - K^M) - (I - K) = (I - P) K (I - P)`. -/
theorem id_sub_kulkarniModifiedOp_sub_id_sub (P K : E →L[𝕜] E) :
    (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K) - (ContinuousLinearMap.id 𝕜 E - K) =
      (ContinuousLinearMap.id 𝕜 E - P).comp (K.comp (ContinuousLinearMap.id 𝕜 E - P)) := by
  rw [sub_sub_sub_cancel_left, sub_kulkarniModifiedOp]

end KulkarniModifiedOp

section NystromResolventLiftDef

variable {𝕜 X E : Type*} [Ring 𝕜]
variable [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
variable [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] [Module 𝕜 E]

/-- Nyström resolvent lift `I_E + ι R K₀` transporting an inverse `R` of `I_X - K₀ ι` on `X` to an
inverse of `I_E - ι K₀` on `E`. -/
def nystromResolventLift (ι : X →L[𝕜] E) (K₀ : E →L[𝕜] X) (R : X →L[𝕜] X) : E →L[𝕜] E :=
  ContinuousLinearMap.id 𝕜 E + ι.comp (R.comp K₀)

/-- Definitional formula for `IntegralEquation.nystromResolventLift`. -/
theorem nystromResolventLift_def (ι : X →L[𝕜] E) (K₀ : E →L[𝕜] X) (R : X →L[𝕜] X) :
    nystromResolventLift ι K₀ R = ContinuousLinearMap.id 𝕜 E + ι.comp (R.comp K₀) := by
  rfl

@[simp, grind =]
theorem nystromResolventLift_apply (ι : X →L[𝕜] E) (K₀ : E →L[𝕜] X) (R : X →L[𝕜] X) (u : E) :
    nystromResolventLift ι K₀ R u = u + ι (R (K₀ u)) := by
  rfl

end NystromResolventLiftDef

section NystromResolventLiftProps

variable {𝕜 X E : Type*} [Ring 𝕜]
variable [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module 𝕜 X]
variable [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] [Module 𝕜 E]

/-- If `R` is a left inverse to `I_X - K₀ ι`, then `nystromResolventLift ι K₀ R` is a left inverse
to `I_E - ι K₀`. -/
theorem nystromResolventLift_comp_id_sub {ι : X →L[𝕜] E} {K₀ : E →L[𝕜] X} {R : X →L[𝕜] X}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 X - K₀.comp ι) = ContinuousLinearMap.id 𝕜 X) :
    (nystromResolventLift ι K₀ R).comp (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) =
      ContinuousLinearMap.id 𝕜 E := by
  ext u
  have hu : R (K₀ u - K₀ (ι (K₀ u))) = K₀ u := by
    have h := DFunLike.congr_fun hR (K₀ u)
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] using h
  calc
    ((nystromResolventLift ι K₀ R).comp (ContinuousLinearMap.id 𝕜 E - ι.comp K₀)) u
        = (u - ι (K₀ u)) + ι (R (K₀ (u - ι (K₀ u)))) := by
            simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
              nystromResolventLift_apply]
    _ = (u - ι (K₀ u)) + ι (R (K₀ u - K₀ (ι (K₀ u)))) := by rw [map_sub]
    _ = (u - ι (K₀ u)) + ι (K₀ u) := by rw [hu]
    _ = u := sub_add_cancel _ _

/-- If `R` is a right inverse to `I_X - K₀ ι`, then `nystromResolventLift ι K₀ R` is a right
inverse to `I_E - ι K₀`. -/
theorem id_sub_comp_nystromResolventLift {ι : X →L[𝕜] E} {K₀ : E →L[𝕜] X} {R : X →L[𝕜] X}
    (hR : (ContinuousLinearMap.id 𝕜 X - K₀.comp ι).comp R = ContinuousLinearMap.id 𝕜 X) :
    (ContinuousLinearMap.id 𝕜 E - ι.comp K₀).comp (nystromResolventLift ι K₀ R) =
      ContinuousLinearMap.id 𝕜 E := by
  ext u
  have hu : R (K₀ u) - K₀ (ι (R (K₀ u))) = K₀ u := by
    have h := DFunLike.congr_fun hR (K₀ u)
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] using h
  have hι : ι (R (K₀ u)) - ι (K₀ (ι (R (K₀ u)))) = ι (K₀ u) := by
    rw [← map_sub, hu]
  calc
    ((ContinuousLinearMap.id 𝕜 E - ι.comp K₀).comp (nystromResolventLift ι K₀ R)) u
        = (u + ι (R (K₀ u))) - ι (K₀ (u + ι (R (K₀ u)))) := by
            simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
              nystromResolventLift_apply]
    _ = u + (ι (R (K₀ u)) - ι (K₀ (ι (R (K₀ u))))) - ι (K₀ u) := by
          rw [map_add, map_add]
          abel
    _ = u + ι (K₀ u) - ι (K₀ u) := by rw [hι]
    _ = u := add_sub_cancel_right _ _

private lemma isUnit_id_sub_comp_of_isUnit_aux {ι : X →L[𝕜] E} {K₀ : E →L[𝕜] X}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) :
    IsUnit (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) := by
  rcases h with ⟨u, hu⟩
  have hleft : (↑u⁻¹ : X →L[𝕜] X).comp (ContinuousLinearMap.id 𝕜 X - K₀.comp ι) =
      ContinuousLinearMap.id 𝕜 X := by
    change (↑u⁻¹ : X →L[𝕜] X) * (ContinuousLinearMap.id 𝕜 X - K₀.comp ι) = 1
    rw [← hu, Units.inv_mul]
  have hright : (ContinuousLinearMap.id 𝕜 X - K₀.comp ι).comp (↑u⁻¹ : X →L[𝕜] X) =
      ContinuousLinearMap.id 𝕜 X := by
    change (ContinuousLinearMap.id 𝕜 X - K₀.comp ι) * (↑u⁻¹ : X →L[𝕜] X) = 1
    rw [← hu, Units.mul_inv]
  exact ⟨⟨ContinuousLinearMap.id 𝕜 E - ι.comp K₀, nystromResolventLift ι K₀ (↑u⁻¹),
    id_sub_comp_nystromResolventLift hright, nystromResolventLift_comp_id_sub hleft⟩, rfl⟩

/-- Nyström invertibility equivalence: `I_X - K₀ ι` is invertible in `X →L[𝕜] X` if and only if
`I_E - ι K₀` is invertible in `E →L[𝕜] E`. -/
theorem isUnit_id_sub_comp_of_isUnit_id_sub_comp_swap (ι : X →L[𝕜] E) (K₀ : E →L[𝕜] X) :
    IsUnit (ContinuousLinearMap.id 𝕜 X - K₀.comp ι) ↔
      IsUnit (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) :=
  ⟨isUnit_id_sub_comp_of_isUnit_aux, isUnit_id_sub_comp_of_isUnit_aux⟩

/-- Explicit Nyström formula `(I_E - ι K₀)⁻¹ = I_E + ι (I_X - K₀ ι)⁻¹ K₀` whenever `I_X - K₀ ι` is
invertible. -/
theorem inverse_id_sub_comp_eq_nystromResolventLift {ι : X →L[𝕜] E} {K₀ : E →L[𝕜] X}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) :
    Ring.inverse (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) =
      nystromResolventLift ι K₀ (Ring.inverse (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) := by
  have hE : IsUnit (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) :=
    (isUnit_id_sub_comp_of_isUnit_id_sub_comp_swap ι K₀).mp h
  have hleft :
      (Ring.inverse (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)).comp
        (ContinuousLinearMap.id 𝕜 X - K₀.comp ι) = ContinuousLinearMap.id 𝕜 X :=
    Ring.inverse_mul_cancel _ h
  have hL :
      nystromResolventLift ι K₀ (Ring.inverse (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) *
        (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) = 1 :=
    nystromResolventLift_comp_id_sub hleft
  calc
    Ring.inverse (ContinuousLinearMap.id 𝕜 E - ι.comp K₀)
        = (nystromResolventLift ι K₀ (Ring.inverse (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) *
            (ContinuousLinearMap.id 𝕜 E - ι.comp K₀)) *
            Ring.inverse (ContinuousLinearMap.id 𝕜 E - ι.comp K₀) := by rw [hL, one_mul]
    _ = nystromResolventLift ι K₀ (Ring.inverse (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) *
          ((ContinuousLinearMap.id 𝕜 E - ι.comp K₀) *
            Ring.inverse (ContinuousLinearMap.id 𝕜 E - ι.comp K₀)) := mul_assoc _ _ _
    _ = nystromResolventLift ι K₀ (Ring.inverse (ContinuousLinearMap.id 𝕜 X - K₀.comp ι)) := by
          rw [Ring.mul_inverse_cancel _ hE, mul_one]

end NystromResolventLiftProps

section SloanResolvent

variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module 𝕜 E]

/-- Sloan's resolvent operator `I + K R P` transporting an inverse `R` of `I - P K` to an inverse
of `I - K P`. -/
def sloanResolvent (P K R : E →L[𝕜] E) : E →L[𝕜] E :=
  ContinuousLinearMap.id 𝕜 E + K.comp (R.comp P)

/-- Definitional formula for `IntegralEquation.sloanResolvent`. -/
theorem sloanResolvent_def (P K R : E →L[𝕜] E) :
    sloanResolvent P K R = ContinuousLinearMap.id 𝕜 E + K.comp (R.comp P) := by
  rfl

@[simp, grind =]
theorem sloanResolvent_apply (P K R : E →L[𝕜] E) (u : E) :
    sloanResolvent P K R u = u + K (R (P u)) := by
  rfl

/-- `sloanResolvent P K R` is the specialization of `nystromResolventLift` to `ι = K` and
`K₀ = P`. -/
theorem sloanResolvent_eq_nystromResolventLift (P K R : E →L[𝕜] E) :
    sloanResolvent P K R = nystromResolventLift K P R := by
  rfl

/-- If `R` is a left inverse to `I - P K`, then `sloanResolvent P K R` is a left inverse to
`I - K P`. -/
theorem sloanResolvent_comp_id_sub {P K R : E →L[𝕜] E}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 E - P.comp K) = ContinuousLinearMap.id 𝕜 E) :
    (sloanResolvent P K R).comp (ContinuousLinearMap.id 𝕜 E - K.comp P) =
      ContinuousLinearMap.id 𝕜 E :=
  nystromResolventLift_comp_id_sub hR

/-- If `R` is a right inverse to `I - P K`, then `sloanResolvent P K R` is a right inverse to
`I - K P`. -/
theorem id_sub_comp_sloanResolvent {P K R : E →L[𝕜] E}
    (hR : (ContinuousLinearMap.id 𝕜 E - P.comp K).comp R = ContinuousLinearMap.id 𝕜 E) :
    (ContinuousLinearMap.id 𝕜 E - K.comp P).comp (sloanResolvent P K R) =
      ContinuousLinearMap.id 𝕜 E :=
  id_sub_comp_nystromResolventLift hR

/-- Commutativity of invertibility: `I - P K` is invertible in `E →L[𝕜] E` if and only if
`I - K P` is invertible in `E →L[𝕜] E`. -/
theorem isUnit_id_sub_comp_comm (P K : E →L[𝕜] E) :
    IsUnit (ContinuousLinearMap.id 𝕜 E - P.comp K) ↔
      IsUnit (ContinuousLinearMap.id 𝕜 E - K.comp P) :=
  isUnit_id_sub_comp_of_isUnit_id_sub_comp_swap K P

/-- Sloan's resolvent identity `(I - K P)⁻¹ = I + K (I - P K)⁻¹ P` whenever `I - P K` is
invertible. -/
theorem inverse_id_sub_comp_eq_sloanResolvent {P K : E →L[𝕜] E}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 E - P.comp K)) :
    Ring.inverse (ContinuousLinearMap.id 𝕜 E - K.comp P) =
      sloanResolvent P K (Ring.inverse (ContinuousLinearMap.id 𝕜 E - P.comp K)) :=
  inverse_id_sub_comp_eq_nystromResolventLift h

end SloanResolvent

/-! ### Exact Algebraic Residual Identities -/

section PointwiseResiduals

variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]

/-- Any solution `uC` of `(I - P K) uC = P f` under an idempotent operator `P² = P` lies in the
range of `P`, i.e. `P uC = uC`. -/
theorem proj_eq_self_of_colloc {P K : E →L[𝕜] E} {f uC : E}
    (hP : P.comp P = P) (huC : uC - P (K uC) = P f) :
    P uC = uC := by
  have huC_eq : uC = P (K uC + f) := by
    rw [map_add, ← huC, add_sub_cancel]
  have hPP : P (P (K uC + f)) = P (K uC + f) := DFunLike.congr_fun hP (K uC + f)
  calc
    P uC = P (P (K uC + f)) := by rw [← huC_eq]
    _ = P (K uC + f) := hPP
    _ = uC := huC_eq.symm

/-- Applying `P` to Sloan's iterated approximation `uS = K uC + f` recovers the collocation
solution `uC` of `(I - P K) uC = P f`. -/
theorem proj_sloan_eq_colloc {P K : E →L[𝕜] E} {f uC uS : E}
    (huC : uC - P (K uC) = P f) (huS : uS = K uC + f) :
    P uS = uC := by
  rw [huS, map_add, ← huC, add_sub_cancel]

/-- Sloan's iterated approximation `uS = K uC + f` solves `(I - K P) uS = f`. -/
theorem sloan_sub_comp_proj_eq {P K : E →L[𝕜] E} {f uC uS : E}
    (huC : uC - P (K uC) = P f) (huS : uS = K uC + f) :
    uS - K (P uS) = f := by
  rw [proj_sloan_eq_colloc huC huS, huS, add_sub_cancel_left]

/-- One-step Picard error relation `φ - uTilde = K (φ - uM)` for any exact solution `(I - K) φ = f`
and iterated approximation `uTilde = K uM + f`. -/
theorem sub_iteratedKulkarni_eq_apply_sub {K : E →L[𝕜] E} {φ f uM uTilde : E}
    (hφ : φ - K φ = f) (huTilde : uTilde = K uM + f) :
    φ - uTilde = K (φ - uM) := by
  rw [huTilde, ← hφ, map_sub]
  abel

end PointwiseResiduals

section OperatorResiduals

variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module 𝕜 E]

/-- Exact residual equation `(I - P K) (φ - uC) = (I - P) φ` for the collocation error `φ - uC`. -/
theorem id_sub_proj_comp_colloc_error {P K : E →L[𝕜] E} {φ f uC : E}
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) :
    (ContinuousLinearMap.id 𝕜 E - P.comp K) (φ - uC) =
      (ContinuousLinearMap.id 𝕜 E - P) φ := by
  have hPK : P (K uC) = uC - P (φ - K φ) := by
    rw [hφ, ← huC, sub_sub_self]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [hPK, map_sub]
  abel

/-- Exact residual equation `(I - K P) (φ - uS) = K (I - P) φ` for Sloan's iterated projection
error `φ - uS`. -/
theorem id_sub_comp_proj_sloan_error {P K : E →L[𝕜] E} {φ f uC uS : E}
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) (huS : uS = K uC + f) :
    (ContinuousLinearMap.id 𝕜 E - K.comp P) (φ - uS) =
      K ((ContinuousLinearMap.id 𝕜 E - P) φ) := by
  have huS_eq : uS - K (P uS) = φ - K φ := by
    rw [sloan_sub_comp_proj_eq huC huS, hφ]
  calc
    (ContinuousLinearMap.id 𝕜 E - K.comp P) (φ - uS)
        = (φ - K (P φ)) - (uS - K (P uS)) := by
            simp only [map_sub, sub_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.comp_apply]
    _ = (φ - K (P φ)) - (φ - K φ) := by rw [huS_eq]
    _ = K ((ContinuousLinearMap.id 𝕜 E - P) φ) := by
          simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
          abel

/-- Exact residual equation `(I - K^M) (φ - uM) = (I - P) K (I - P) φ` for Kulkarni's modified
projection error `φ - uM`. -/
theorem id_sub_kulkarniModifiedOp_error {P K : E →L[𝕜] E} {φ f uM : E}
    (hφ : φ - K φ = f) (huM : uM - kulkarniModifiedOp P K uM = f) :
    (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K) (φ - uM) =
      (ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ)) := by
  have hdiff := DFunLike.congr_fun (sub_kulkarniModifiedOp P K) φ
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hdiff
  calc
    (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K) (φ - uM)
        = (φ - kulkarniModifiedOp P K φ) - (uM - kulkarniModifiedOp P K uM) := by
            simp only [map_sub, sub_apply, ContinuousLinearMap.id_apply]
    _ = (φ - kulkarniModifiedOp P K φ) - (φ - K φ) := by rw [huM, ← hφ]
    _ = K φ - kulkarniModifiedOp P K φ := by abel
    _ = (ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ)) := hdiff

/-- Exact residual equation
`(I - K) (φ - uTilde) = K (I - P) K (I - P) φ - K (I - P) K (I - P) (φ - uM)` for Kulkarni's
iterated modified projection error `φ - uTilde`. -/
theorem id_sub_iteratedKulkarni_error {P K : E →L[𝕜] E} {φ f uM uTilde : E}
    (hφ : φ - K φ = f) (huM : uM - kulkarniModifiedOp P K uM = f) (huTilde : uTilde = K uM + f) :
    (ContinuousLinearMap.id 𝕜 E - K) (φ - uTilde) =
      K ((ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ))) -
        K ((ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) (φ - uM)))) := by
  have hstep1 : φ - uTilde = K (φ - uM) := sub_iteratedKulkarni_eq_apply_sub hφ huTilde
  have hcomm : (ContinuousLinearMap.id 𝕜 E - K) (K (φ - uM)) =
      K ((ContinuousLinearMap.id 𝕜 E - K) (φ - uM)) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
  have hsplit : (ContinuousLinearMap.id 𝕜 E - K) (φ - uM) =
      (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K) (φ - uM) -
        (K - kulkarniModifiedOp P K) (φ - uM) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    abel
  have hres := id_sub_kulkarniModifiedOp_error hφ huM
  have hrem := DFunLike.congr_fun (sub_kulkarniModifiedOp P K) (φ - uM)
  simp only [ContinuousLinearMap.comp_apply] at hrem
  rw [hstep1, hcomm, hsplit, hres, hrem, map_sub]

end OperatorResiduals

/-! ### Operator-Norm Resolvent Bounds and A Priori Error Estimates -/

section NormEstimates

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Operator-norm bound `‖I_E + ι R K₀‖ ≤ 1 + ‖ι‖ ‖R‖ ‖K₀‖` for the Nyström resolvent lift. -/
theorem norm_nystromResolventLift_le (ι : X →L[𝕜] E) (K₀ : E →L[𝕜] X) (R : X →L[𝕜] X) :
    ‖nystromResolventLift ι K₀ R‖ ≤ 1 + ‖ι‖ * ‖R‖ * ‖K₀‖ := by
  have hid : ‖ContinuousLinearMap.id 𝕜 E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simp)
  have hcomp : ‖ι.comp (R.comp K₀)‖ ≤ ‖ι‖ * ‖R‖ * ‖K₀‖ :=
    calc
      ‖ι.comp (R.comp K₀)‖ ≤ ‖ι‖ * ‖R.comp K₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ι‖ * (‖R‖ * ‖K₀‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖ι‖ * ‖R‖ * ‖K₀‖ := (mul_assoc _ _ _).symm
  calc
    ‖nystromResolventLift ι K₀ R‖ = ‖ContinuousLinearMap.id 𝕜 E + ι.comp (R.comp K₀)‖ := rfl
    _ ≤ ‖ContinuousLinearMap.id 𝕜 E‖ + ‖ι.comp (R.comp K₀)‖ := norm_add_le _ _
    _ ≤ 1 + ‖ι‖ * ‖R‖ * ‖K₀‖ := add_le_add hid hcomp

/-- Operator-norm bound `‖I + K R P‖ ≤ 1 + ‖K‖ ‖R‖ ‖P‖` for Sloan's resolvent operator. -/
theorem norm_sloanResolvent_le (P K R : E →L[𝕜] E) :
    ‖sloanResolvent P K R‖ ≤ 1 + ‖K‖ * ‖R‖ * ‖P‖ :=
  norm_nystromResolventLift_le K P R

/-- Operator-norm bound `‖(I - K P)⁻¹‖ ≤ 1 + ‖K‖ ‖(I - P K)⁻¹‖ ‖P‖` whenever `I - P K` is
invertible in `E →L[𝕜] E`. -/
theorem norm_inverse_id_sub_comp_le {P K : E →L[𝕜] E}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 E - P.comp K)) :
    ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - K.comp P)‖ ≤
      1 + ‖K‖ * ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - P.comp K)‖ * ‖P‖ := by
  rw [inverse_id_sub_comp_eq_sloanResolvent h]
  exact norm_sloanResolvent_le P K _

/-- Error bound `‖φ - uC‖ ≤ ‖R‖ ‖(I - P) φ‖` given any left inverse `R` to `I - P K`. -/
theorem norm_sub_colloc_le_of_left_inv {P K R : E →L[𝕜] E} {φ f uC : E}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 E - P.comp K) = ContinuousLinearMap.id 𝕜 E)
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) :
    ‖φ - uC‖ ≤ ‖R‖ * ‖(ContinuousLinearMap.id 𝕜 E - P) φ‖ := by
  have heq : φ - uC = R ((ContinuousLinearMap.id 𝕜 E - P) φ) := by
    calc
      φ - uC = (R.comp (ContinuousLinearMap.id 𝕜 E - P.comp K)) (φ - uC) := by
        rw [hR, ContinuousLinearMap.id_apply]
      _ = R ((ContinuousLinearMap.id 𝕜 E - P.comp K) (φ - uC)) := rfl
      _ = R ((ContinuousLinearMap.id 𝕜 E - P) φ) := by
        rw [id_sub_proj_comp_colloc_error hφ huC]
  rw [heq]
  exact ContinuousLinearMap.le_opNorm R _

/-- Collocation error estimate `‖φ - uC‖ ≤ ‖(I - P K)⁻¹‖ ‖(I - P) φ‖` whenever `I - P K` is
invertible. -/
theorem norm_sub_colloc_le {P K : E →L[𝕜] E} {φ f uC : E}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 E - P.comp K))
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) :
    ‖φ - uC‖ ≤
      ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - P.comp K)‖ *
        ‖(ContinuousLinearMap.id 𝕜 E - P) φ‖ :=
  norm_sub_colloc_le_of_left_inv (Ring.inverse_mul_cancel _ h) hφ huC

/-- Error bound `‖φ - uS‖ ≤ ‖R‖ ‖K (I - P) φ‖` given any left inverse `R` to `I - K P`. -/
theorem norm_sub_sloan_le_of_left_inv {P K R : E →L[𝕜] E} {φ f uC uS : E}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 E - K.comp P) = ContinuousLinearMap.id 𝕜 E)
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) (huS : uS = K uC + f) :
    ‖φ - uS‖ ≤ ‖R‖ * ‖K ((ContinuousLinearMap.id 𝕜 E - P) φ)‖ := by
  have heq : φ - uS = R (K ((ContinuousLinearMap.id 𝕜 E - P) φ)) := by
    calc
      φ - uS = (R.comp (ContinuousLinearMap.id 𝕜 E - K.comp P)) (φ - uS) := by
        rw [hR, ContinuousLinearMap.id_apply]
      _ = R ((ContinuousLinearMap.id 𝕜 E - K.comp P) (φ - uS)) := rfl
      _ = R (K ((ContinuousLinearMap.id 𝕜 E - P) φ)) := by
        rw [id_sub_comp_proj_sloan_error hφ huC huS]
  rw [heq]
  exact ContinuousLinearMap.le_opNorm R _

/-- Sloan iterated collocation error estimate `‖φ - uS‖ ≤ ‖(I - K P)⁻¹‖ ‖K (I - P) φ‖` whenever
`I - K P` is invertible. -/
theorem norm_sub_sloan_le {P K : E →L[𝕜] E} {φ f uC uS : E}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 E - K.comp P))
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) (huS : uS = K uC + f) :
    ‖φ - uS‖ ≤
      ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - K.comp P)‖ *
        ‖K ((ContinuousLinearMap.id 𝕜 E - P) φ)‖ :=
  norm_sub_sloan_le_of_left_inv (Ring.inverse_mul_cancel _ h) hφ huC huS

/-- Sloan iterated collocation error estimate under invertibility of `I - P K`. -/
theorem norm_sub_sloan_le_of_isUnit_proj_comp {P K : E →L[𝕜] E} {φ f uC uS : E}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 E - P.comp K))
    (hφ : φ - K φ = f) (huC : uC - P (K uC) = P f) (huS : uS = K uC + f) :
    ‖φ - uS‖ ≤
      ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - K.comp P)‖ *
        ‖K ((ContinuousLinearMap.id 𝕜 E - P) φ)‖ :=
  norm_sub_sloan_le ((isUnit_id_sub_comp_comm P K).mp h) hφ huC huS

/-- Error bound `‖φ - uM‖ ≤ ‖R‖ ‖(I - P) K (I - P) φ‖` given any left inverse `R` to `I - K^M`. -/
theorem norm_sub_kulkarniModified_le_of_left_inv {P K R : E →L[𝕜] E} {φ f uM : E}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K) =
      ContinuousLinearMap.id 𝕜 E)
    (hφ : φ - K φ = f) (huM : uM - kulkarniModifiedOp P K uM = f) :
    ‖φ - uM‖ ≤
      ‖R‖ * ‖(ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ))‖ := by
  have heq : φ - uM =
      R ((ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ))) := by
    calc
      φ - uM = (R.comp (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K)) (φ - uM) := by
        rw [hR, ContinuousLinearMap.id_apply]
      _ = R ((ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K) (φ - uM)) := rfl
      _ = R ((ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ))) := by
        rw [id_sub_kulkarniModifiedOp_error hφ huM]
  rw [heq]
  exact ContinuousLinearMap.le_opNorm R _

/-- Kulkarni modified projection error estimate
`‖φ - uM‖ ≤ ‖(I - K^M)⁻¹‖ ‖(I - P) K (I - P) φ‖` whenever `I - K^M` is invertible. -/
theorem norm_sub_kulkarniModified_le {P K : E →L[𝕜] E} {φ f uM : E}
    (h : IsUnit (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K))
    (hφ : φ - K φ = f) (huM : uM - kulkarniModifiedOp P K uM = f) :
    ‖φ - uM‖ ≤
      ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - kulkarniModifiedOp P K)‖ *
        ‖(ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ))‖ :=
  norm_sub_kulkarniModified_le_of_left_inv (Ring.inverse_mul_cancel _ h) hφ huM

/-- Error bound for Kulkarni's iterated modified projection given any left inverse `R` to
`I - K`. -/
theorem norm_sub_iteratedKulkarni_le_of_left_inv {P K R : E →L[𝕜] E} {φ f uM uTilde : E}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 E - K) = ContinuousLinearMap.id 𝕜 E)
    (hφ : φ - K φ = f) (huM : uM - kulkarniModifiedOp P K uM = f) (huTilde : uTilde = K uM + f) :
    ‖φ - uTilde‖ ≤
      ‖R‖ *
        (‖K ((ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ)))‖ +
          ‖K.comp ((ContinuousLinearMap.id 𝕜 E - P).comp
            (K.comp (ContinuousLinearMap.id 𝕜 E - P)))‖ * ‖φ - uM‖) := by
  let Q : E →L[𝕜] E :=
    K.comp ((ContinuousLinearMap.id 𝕜 E - P).comp (K.comp (ContinuousLinearMap.id 𝕜 E - P)))
  have heq : φ - uTilde = R (Q φ - Q (φ - uM)) := by
    calc
      φ - uTilde = (R.comp (ContinuousLinearMap.id 𝕜 E - K)) (φ - uTilde) := by
        rw [hR, ContinuousLinearMap.id_apply]
      _ = R ((ContinuousLinearMap.id 𝕜 E - K) (φ - uTilde)) := rfl
      _ = R (Q φ - Q (φ - uM)) := by
        rw [id_sub_iteratedKulkarni_error hφ huM huTilde]
        rfl
  rw [heq]
  have hQ : ‖Q φ‖ + ‖Q (φ - uM)‖ ≤ ‖Q φ‖ + ‖Q‖ * ‖φ - uM‖ := by
    gcongr
    exact ContinuousLinearMap.le_opNorm Q (φ - uM)
  calc
    ‖R (Q φ - Q (φ - uM))‖ ≤ ‖R‖ * ‖Q φ - Q (φ - uM)‖ := ContinuousLinearMap.le_opNorm R _
    _ ≤ ‖R‖ * (‖Q φ‖ + ‖Q (φ - uM)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖R‖ * (‖Q φ‖ + ‖Q‖ * ‖φ - uM‖) :=
      mul_le_mul_of_nonneg_left hQ (norm_nonneg _)

/-- Kulkarni's iterated modified projection error estimate
`‖φ - uTilde‖ ≤ ‖(I - K)⁻¹‖ (‖K(I - P)K(I - P) φ‖ + ‖K(I - P)K(I - P)‖ ‖φ - uM‖)` whenever
`I - K` is invertible. -/
theorem norm_sub_iteratedKulkarni_le {P K : E →L[𝕜] E} {φ f uM uTilde : E}
    (hK : IsUnit (ContinuousLinearMap.id 𝕜 E - K))
    (hφ : φ - K φ = f) (huM : uM - kulkarniModifiedOp P K uM = f) (huTilde : uTilde = K uM + f) :
    ‖φ - uTilde‖ ≤
      ‖Ring.inverse (ContinuousLinearMap.id 𝕜 E - K)‖ *
        (‖K ((ContinuousLinearMap.id 𝕜 E - P) (K ((ContinuousLinearMap.id 𝕜 E - P) φ)))‖ +
          ‖K.comp ((ContinuousLinearMap.id 𝕜 E - P).comp
            (K.comp (ContinuousLinearMap.id 𝕜 E - P)))‖ * ‖φ - uM‖) :=
  norm_sub_iteratedKulkarni_le_of_left_inv (Ring.inverse_mul_cancel _ hK) hφ huM huTilde

end NormEstimates

/-! ### Solution Extractors and Eventual Stability on Real Banach Spaces -/

section SolutionExtractors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical collocation solution extractor along a sequence of operators `P : ℕ → E →L[ℝ] E`:
returns the unique solution `u` of `u - P n (K u) = P n f` when one exists uniquely, and `0`
otherwise. -/
noncomputable def collocationApprox (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  by classical exact if h : ∃! u : E, u - P n (K u) = P n f then h.choose else 0

/-- Definitional unfolding of `IntegralEquation.collocationApprox`. -/
theorem collocationApprox_def (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) :
    collocationApprox P K f n =
      by classical exact if h : ∃! u : E, u - P n (K u) = P n f then h.choose else 0 := by
  rfl

/-- When `u - P n (K u) = P n f` is uniquely solvable, `collocationApprox P K f n` satisfies the
collocation equation. -/
theorem collocationApprox_spec_of_existsUnique {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {f : E} {n : ℕ}
    (h : ∃! u : E, u - P n (K u) = P n f) :
    collocationApprox P K f n - P n (K (collocationApprox P K f n)) = P n f := by
  classical
  rw [collocationApprox_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1

/-- Uniqueness characterization for `collocationApprox P K f n`. -/
theorem eq_collocationApprox_of_existsUnique {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {f u : E} {n : ℕ}
    (h : ∃! v : E, v - P n (K v) = P n f) (hu : u - P n (K u) = P n f) :
    u = collocationApprox P K f n := by
  classical
  rw [collocationApprox_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2 u hu

/-- Fallback value `0` of `collocationApprox` when unique solvability fails. -/
theorem collocationApprox_of_not_existsUnique {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {f : E} {n : ℕ}
    (h : ¬ ∃! u : E, u - P n (K u) = P n f) :
    collocationApprox P K f n = 0 := by
  classical
  rw [collocationApprox_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Sloan's iterated collocation sequence `u_n^S := K u_n^C + f` built from
`collocationApprox P K f n`. -/
noncomputable def sloanIteratedApprox (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  K (collocationApprox P K f n) + f

/-- Definitional formula for `IntegralEquation.sloanIteratedApprox`. -/
theorem sloanIteratedApprox_def (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) :
    sloanIteratedApprox P K f n = K (collocationApprox P K f n) + f := by
  rfl

/-- Canonical Kulkarni modified projection solution extractor along `P : ℕ → E →L[ℝ] E`: returns
the unique solution `u` of `u - K_n^M u = f` when one exists uniquely, and `0` otherwise. -/
noncomputable def kulkarniModifiedApprox (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  by classical exact if h : ∃! u : E, u - kulkarniModifiedOp (P n) K u = f then h.choose else 0

/-- Definitional unfolding of `IntegralEquation.kulkarniModifiedApprox`. -/
theorem kulkarniModifiedApprox_def (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) :
    kulkarniModifiedApprox P K f n =
      by classical
         exact if h : ∃! u : E, u - kulkarniModifiedOp (P n) K u = f then h.choose else 0 := by
  rfl

/-- When `u - K_n^M u = f` is uniquely solvable, `kulkarniModifiedApprox P K f n` satisfies the
modified projection equation. -/
theorem kulkarniModifiedApprox_spec_of_existsUnique {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {f : E}
    {n : ℕ} (h : ∃! u : E, u - kulkarniModifiedOp (P n) K u = f) :
    kulkarniModifiedApprox P K f n -
      kulkarniModifiedOp (P n) K (kulkarniModifiedApprox P K f n) = f := by
  classical
  rw [kulkarniModifiedApprox_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1

/-- Uniqueness characterization for `kulkarniModifiedApprox P K f n`. -/
theorem eq_kulkarniModifiedApprox_of_existsUnique {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {f u : E}
    {n : ℕ} (h : ∃! v : E, v - kulkarniModifiedOp (P n) K v = f)
    (hu : u - kulkarniModifiedOp (P n) K u = f) :
    u = kulkarniModifiedApprox P K f n := by
  classical
  rw [kulkarniModifiedApprox_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2 u hu

/-- Fallback value `0` of `kulkarniModifiedApprox` when unique solvability fails. -/
theorem kulkarniModifiedApprox_of_not_existsUnique {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {f : E}
    {n : ℕ} (h : ¬ ∃! u : E, u - kulkarniModifiedOp (P n) K u = f) :
    kulkarniModifiedApprox P K f n = 0 := by
  classical
  rw [kulkarniModifiedApprox_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Kulkarni's iterated modified projection sequence `uTilde_n^M := K u_n^M + f` built from
`kulkarniModifiedApprox P K f n`. -/
noncomputable def iteratedKulkarniApprox (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  K (kulkarniModifiedApprox P K f n) + f

/-- Definitional formula for `IntegralEquation.iteratedKulkarniApprox`. -/
theorem iteratedKulkarniApprox_def (P : ℕ → E →L[ℝ] E) (K : E →L[ℝ] E) (f : E) (n : ℕ) :
    iteratedKulkarniApprox P K f n = K (kulkarniModifiedApprox P K f n) + f := by
  rfl

/-- Every invertible continuous linear endomorphism `T : E →L[ℝ] E` yields a unique solution
`u = T⁻¹ g` to `T u = g` for every `g : E`. -/
theorem existsUnique_eq_of_isUnit {T : E →L[ℝ] E} (hT : IsUnit T) (g : E) :
    ∃! u : E, T u = g := by
  refine ⟨Ring.inverse T g, ?_, fun v hv ↦ ?_⟩
  · have hright : T.comp (Ring.inverse T) = ContinuousLinearMap.id ℝ E :=
      Ring.mul_inverse_cancel T hT
    exact DFunLike.congr_fun hright g
  · have hleft : (Ring.inverse T).comp T = ContinuousLinearMap.id ℝ E :=
      Ring.inverse_mul_cancel T hT
    calc
      v = ((Ring.inverse T).comp T) v := (DFunLike.congr_fun hleft v).symm
      _ = Ring.inverse T (T v) := rfl
      _ = Ring.inverse T g := by rw [hv]

/-- Unique solvability of the collocation equation `u - P (K u) = P f` when `I - P K` is a unit in
`E →L[ℝ] E`. -/
theorem existsUnique_collocation_of_isUnit {P K : E →L[ℝ] E}
    (h : IsUnit (ContinuousLinearMap.id ℝ E - P.comp K)) (f : E) :
    ∃! u : E, u - P (K u) = P f :=
  existsUnique_eq_of_isUnit h (P f)

/-- Unique solvability of Kulkarni's modified projection equation `u - K^M u = f` when `I - K^M`
is a unit in `E →L[ℝ] E`. -/
theorem existsUnique_kulkarniModified_of_isUnit {P K : E →L[ℝ] E}
    (h : IsUnit (ContinuousLinearMap.id ℝ E - kulkarniModifiedOp P K)) (f : E) :
    ∃! u : E, u - kulkarniModifiedOp P K u = f :=
  existsUnique_eq_of_isUnit h f

private lemma tendsto_id_sub_proj_comp {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ContinuousLinearMap.id ℝ E - (P n).comp K)
      Filter.atTop (nhds (ContinuousLinearMap.id ℝ E - K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq : (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - (P n).comp K) -
      (ContinuousLinearMap.id ℝ E - K)‖) =
      fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖ := by
    ext n
    congr 1
    ext u
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    abel
  rwa [heq]

private lemma tendsto_id_sub_kulkarniModifiedOp {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ) :
    Filter.Tendsto (fun n : ℕ ↦ ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K)
      Filter.atTop (nhds (ContinuousLinearMap.id ℝ E - K)) := by
  rcases hbdd with ⟨Λ, _, hΛ⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simp)
  have hle : ∀ᶠ n in Filter.atTop,
      ‖(ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K) -
        (ContinuousLinearMap.id ℝ E - K)‖ ≤
        ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖ * (1 + Λ) := by
    filter_upwards [hΛ] with n hn
    rw [id_sub_kulkarniModifiedOp_sub_id_sub]
    have hassoc :
        (ContinuousLinearMap.id ℝ E - P n).comp (K.comp (ContinuousLinearMap.id ℝ E - P n)) =
          ((ContinuousLinearMap.id ℝ E - P n).comp K).comp (ContinuousLinearMap.id ℝ E - P n) :=
      rfl
    rw [hassoc]
    calc
      ‖((ContinuousLinearMap.id ℝ E - P n).comp K).comp (ContinuousLinearMap.id ℝ E - P n)‖
          ≤ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖ * ‖ContinuousLinearMap.id ℝ E - P n‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖ *
            (‖ContinuousLinearMap.id ℝ E‖ + ‖P n‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖ * (1 + Λ) :=
        mul_le_mul_of_nonneg_left (add_le_add hid hn) (norm_nonneg _)
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖ * (1 + Λ))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hconv.mul_const (1 + Λ)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hzero

end SolutionExtractors

section EventualStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Eventual invertibility of `I - P_n K` on a real Banach space whenever `I - K` is invertible
and `‖(I - P_n) K‖ → 0`. -/
theorem eventually_isUnit_id_sub_proj_comp {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, IsUnit (ContinuousLinearMap.id ℝ E - (P n).comp K) :=
  (tendsto_id_sub_proj_comp hconv).eventually (Units.nhds hK.unit)

/-- Eventual invertibility of Sloan's operator `I - K P_n` on a real Banach space whenever `I - K`
is invertible and `‖(I - P_n) K‖ → 0`. -/
theorem eventually_isUnit_id_sub_comp_proj {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, IsUnit (ContinuousLinearMap.id ℝ E - K.comp (P n)) := by
  filter_upwards [eventually_isUnit_id_sub_proj_comp hK hconv] with n hn
  exact (isUnit_id_sub_comp_comm (P n) K).mp hn

/-- Uniform eventual operator-norm bound on `(I - P_n K)⁻¹` when `I - K` is invertible and
`‖(I - P_n) K‖ → 0`. -/
theorem exists_eventually_norm_inverse_id_sub_proj_comp_le {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖Ring.inverse (ContinuousLinearMap.id ℝ E - (P n).comp K)‖ ≤ C := by
  let C : ℝ := ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖ + 1
  have hC : 0 < C := by positivity
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ‖Ring.inverse (ContinuousLinearMap.id ℝ E - (P n).comp K)‖)
      Filter.atTop (nhds ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖) :=
    ((NormedRing.inverse_continuousAt hK.unit).tendsto.comp
      (tendsto_id_sub_proj_comp hconv)).norm
  have hev : ∀ᶠ n in Filter.atTop,
      ‖Ring.inverse (ContinuousLinearMap.id ℝ E - (P n).comp K)‖ < C :=
    htend.eventually (gt_mem_nhds (lt_add_one _))
  exact ⟨C, hC, hev.mono fun _ hn ↦ hn.le⟩

/-- Uniform eventual operator-norm bound on Sloan's inverse `(I - K P_n)⁻¹` when `I - K` is
invertible, `‖(I - P_n) K‖ → 0`, and `‖P_n‖` is eventually bounded. -/
theorem exists_eventually_norm_inverse_id_sub_comp_proj_le {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K.comp (P n))‖ ≤ C := by
  rcases hbdd with ⟨Λ, hΛ₀, hΛ⟩
  rcases exists_eventually_norm_inverse_id_sub_proj_comp_le hK hconv with ⟨C₁, hC₁, hR₁⟩
  refine ⟨1 + ‖K‖ * C₁ * Λ, by positivity, ?_⟩
  filter_upwards [eventually_isUnit_id_sub_proj_comp hK hconv, hR₁, hΛ] with n hu hnR hnP
  calc
    ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K.comp (P n))‖
        ≤ 1 + ‖K‖ * ‖Ring.inverse (ContinuousLinearMap.id ℝ E - (P n).comp K)‖ * ‖P n‖ :=
      norm_inverse_id_sub_comp_le hu
    _ ≤ 1 + ‖K‖ * C₁ * Λ := by
      gcongr

/-- Eventual invertibility of Kulkarni's modified operator `I - K_n^M` when `I - K` is invertible,
`‖(I - P_n) K‖ → 0`, and `‖P_n‖` is eventually bounded. -/
theorem eventually_isUnit_id_sub_kulkarniModifiedOp {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ) :
    ∀ᶠ n in Filter.atTop,
      IsUnit (ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K) :=
  (tendsto_id_sub_kulkarniModifiedOp hconv hbdd).eventually (Units.nhds hK.unit)

/-- Uniform eventual operator-norm bound on Kulkarni's inverse `(I - K_n^M)⁻¹` when `I - K` is
invertible, `‖(I - P_n) K‖ → 0`, and `‖P_n‖` is eventually bounded. -/
theorem exists_eventually_norm_inverse_id_sub_kulkarniModifiedOp_le
    {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖Ring.inverse (ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K)‖ ≤ C := by
  let C : ℝ := ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖ + 1
  have hC : 0 < C := by positivity
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ‖Ring.inverse (ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K)‖)
      Filter.atTop (nhds ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖) :=
    ((NormedRing.inverse_continuousAt hK.unit).tendsto.comp
      (tendsto_id_sub_kulkarniModifiedOp hconv hbdd)).norm
  have hev : ∀ᶠ n in Filter.atTop,
      ‖Ring.inverse (ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K)‖ < C :=
    htend.eventually (gt_mem_nhds (lt_add_one _))
  exact ⟨C, hC, hev.mono fun _ hn ↦ hn.le⟩

/-- Eventual unique solvability of the collocation equation `u - P_n (K u) = P_n f`. -/
theorem eventually_existsUnique_collocation {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, ∃! u : E, u - P n (K u) = P n f := by
  filter_upwards [eventually_isUnit_id_sub_proj_comp hK hconv] with n hn
  exact existsUnique_collocation_of_isUnit hn f

/-- Eventually `collocationApprox P K f n` satisfies the collocation equation
`u_n^C - P_n (K u_n^C) = P_n f`. -/
theorem eventually_collocationApprox_spec {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop,
      collocationApprox P K f n - P n (K (collocationApprox P K f n)) = P n f := by
  filter_upwards [eventually_existsUnique_collocation f hK hconv] with n hn
  exact collocationApprox_spec_of_existsUnique hn

/-- When `P_n` is eventually idempotent (`P_n² = P_n`), `collocationApprox P K f n` eventually
belongs to the range of `P_n` (`P_n u_n^C = u_n^C`). -/
theorem eventually_proj_collocationApprox {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hproj : ∀ᶠ n in Filter.atTop, (P n).comp (P n) = P n) :
    ∀ᶠ n in Filter.atTop, P n (collocationApprox P K f n) = collocationApprox P K f n := by
  filter_upwards [hproj, eventually_collocationApprox_spec f hK hconv] with n hp hspec
  exact proj_eq_self_of_colloc hp hspec

/-- Eventually `P_n (sloanIteratedApprox P K f n) = collocationApprox P K f n`. -/
theorem eventually_proj_sloanIteratedApprox {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop,
      P n (sloanIteratedApprox P K f n) = collocationApprox P K f n := by
  filter_upwards [eventually_collocationApprox_spec f hK hconv] with n hspec
  exact proj_sloan_eq_colloc hspec (sloanIteratedApprox_def P K f n)

/-- Eventually Sloan's iterated approximation `u_n^S` satisfies `u_n^S - K (P_n u_n^S) = f`. -/
theorem eventually_sloanIteratedApprox_spec {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop,
      sloanIteratedApprox P K f n - K (P n (sloanIteratedApprox P K f n)) = f := by
  filter_upwards [eventually_collocationApprox_spec f hK hconv] with n hspec
  exact sloan_sub_comp_proj_eq hspec (sloanIteratedApprox_def P K f n)

/-- Eventual unique solvability of Kulkarni's modified projection equation `u - K_n^M u = f`. -/
theorem eventually_existsUnique_kulkarniModified {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ) :
    ∀ᶠ n in Filter.atTop, ∃! u : E, u - kulkarniModifiedOp (P n) K u = f := by
  filter_upwards [eventually_isUnit_id_sub_kulkarniModifiedOp hK hconv hbdd] with n hn
  exact existsUnique_kulkarniModified_of_isUnit hn f

/-- Eventually `kulkarniModifiedApprox P K f n` satisfies `u_n^M - K_n^M u_n^M = f`. -/
theorem eventually_kulkarniModifiedApprox_spec {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} (f : E)
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ) :
    ∀ᶠ n in Filter.atTop,
      kulkarniModifiedApprox P K f n -
        kulkarniModifiedOp (P n) K (kulkarniModifiedApprox P K f n) = f := by
  filter_upwards [eventually_existsUnique_kulkarniModified f hK hconv hbdd] with n hn
  exact kulkarniModifiedApprox_spec_of_existsUnique hn

/-- Uniform eventual error bound `‖φ - u_n^C‖ ≤ C ‖(I - P_n) φ‖` with constant `C > 0`
independent of `n`. -/
theorem exists_eventually_norm_sub_collocationApprox_le
    {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {φ f : E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hφ : φ - K φ = f) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖φ - collocationApprox P K f n‖ ≤ C * ‖(ContinuousLinearMap.id ℝ E - P n) φ‖ := by
  rcases exists_eventually_norm_inverse_id_sub_proj_comp_le hK hconv with ⟨C, hC, hinv⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_isUnit_id_sub_proj_comp hK hconv,
    eventually_collocationApprox_spec f hK hconv, hinv] with n hu hspec hnC
  calc
    ‖φ - collocationApprox P K f n‖
        ≤ ‖Ring.inverse (ContinuousLinearMap.id ℝ E - (P n).comp K)‖ *
            ‖(ContinuousLinearMap.id ℝ E - P n) φ‖ :=
      norm_sub_colloc_le hu hφ hspec
    _ ≤ C * ‖(ContinuousLinearMap.id ℝ E - P n) φ‖ :=
      mul_le_mul_of_nonneg_right hnC (norm_nonneg _)

/-- Uniform eventual error bound `‖φ - u_n^S‖ ≤ C ‖K (I - P_n) φ‖` for Sloan's iterated
projection with constant `C > 0` independent of `n`. -/
theorem exists_eventually_norm_sub_sloanIteratedApprox_le
    {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {φ f : E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ)
    (hφ : φ - K φ = f) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖φ - sloanIteratedApprox P K f n‖ ≤ C * ‖K ((ContinuousLinearMap.id ℝ E - P n) φ)‖ := by
  rcases exists_eventually_norm_inverse_id_sub_comp_proj_le hK hconv hbdd with ⟨C, hC, hinv⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_isUnit_id_sub_comp_proj hK hconv,
    eventually_collocationApprox_spec f hK hconv, hinv] with n hu hspec hnC
  calc
    ‖φ - sloanIteratedApprox P K f n‖
        ≤ ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K.comp (P n))‖ *
            ‖K ((ContinuousLinearMap.id ℝ E - P n) φ)‖ :=
      norm_sub_sloan_le hu hφ hspec (sloanIteratedApprox_def P K f n)
    _ ≤ C * ‖K ((ContinuousLinearMap.id ℝ E - P n) φ)‖ :=
      mul_le_mul_of_nonneg_right hnC (norm_nonneg _)

/-- Uniform eventual error bound `‖φ - u_n^M‖ ≤ C ‖(I - P_n) K (I - P_n) φ‖` for Kulkarni's
modified projection with constant `C > 0` independent of `n`. -/
theorem exists_eventually_norm_sub_kulkarniModifiedApprox_le
    {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {φ f : E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ)
    (hφ : φ - K φ = f) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖φ - kulkarniModifiedApprox P K f n‖ ≤
        C * ‖(ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ))‖ := by
  rcases exists_eventually_norm_inverse_id_sub_kulkarniModifiedOp_le hK hconv hbdd with
    ⟨C, hC, hinv⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_isUnit_id_sub_kulkarniModifiedOp hK hconv hbdd,
    eventually_kulkarniModifiedApprox_spec f hK hconv hbdd, hinv] with n hu hspec hnC
  calc
    ‖φ - kulkarniModifiedApprox P K f n‖
        ≤ ‖Ring.inverse (ContinuousLinearMap.id ℝ E - kulkarniModifiedOp (P n) K)‖ *
            ‖(ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ))‖ :=
      norm_sub_kulkarniModified_le hu hφ hspec
    _ ≤ C * ‖(ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ))‖ :=
      mul_le_mul_of_nonneg_right hnC (norm_nonneg _)

/-- Kulkarni's eventual error inequality for `iteratedKulkarniApprox P K f n` in terms of
`‖(I - K)⁻¹‖` and `‖φ - kulkarniModifiedApprox P K f n‖`. -/
theorem eventually_norm_sub_iteratedKulkarniApprox_le
    {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {φ f : E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ)
    (hφ : φ - K φ = f) :
    ∀ᶠ n in Filter.atTop,
      ‖φ - iteratedKulkarniApprox P K f n‖ ≤
        ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖ *
          (‖K ((ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ)))‖ +
            ‖K.comp ((ContinuousLinearMap.id ℝ E - P n).comp
              (K.comp (ContinuousLinearMap.id ℝ E - P n)))‖ *
              ‖φ - kulkarniModifiedApprox P K f n‖) := by
  filter_upwards [eventually_kulkarniModifiedApprox_spec f hK hconv hbdd] with n hspec
  exact norm_sub_iteratedKulkarni_le hK hφ hspec (iteratedKulkarniApprox_def P K f n)

/-- Uniform eventual error bound for `iteratedKulkarniApprox P K f n` with a strictly positive
constant `C > 0` independent of `n` eliminating `u_n^M` in favor of pure projection residuals. -/
theorem exists_eventually_norm_sub_iteratedKulkarniApprox_le
    {P : ℕ → E →L[ℝ] E} {K : E →L[ℝ] E} {φ f : E}
    (hK : IsUnit (ContinuousLinearMap.id ℝ E - K))
    (hconv : Filter.Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.id ℝ E - P n).comp K‖)
      Filter.atTop (nhds 0))
    (hbdd : ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in Filter.atTop, ‖P n‖ ≤ Λ)
    (hφ : φ - K φ = f) :
    ∃ C > 0, ∀ᶠ n in Filter.atTop,
      ‖φ - iteratedKulkarniApprox P K f n‖ ≤
        C *
          (‖K ((ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ)))‖ +
            ‖K.comp ((ContinuousLinearMap.id ℝ E - P n).comp
              (K.comp (ContinuousLinearMap.id ℝ E - P n)))‖ *
              ‖(ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ))‖) := by
  rcases exists_eventually_norm_sub_kulkarniModifiedApprox_le hK hconv hbdd hφ with ⟨C₁, hC₁, hM⟩
  let R₀ : ℝ := ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  let C : ℝ := R₀ * max 1 C₁
  have hC : 0 < C := mul_pos hR₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₁))
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_norm_sub_iteratedKulkarniApprox_le hK hconv hbdd hφ, hM] with
    n hiter hnM
  let a : ℝ := ‖K ((ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ)))‖
  let q : ℝ := ‖K.comp ((ContinuousLinearMap.id ℝ E - P n).comp
    (K.comp (ContinuousLinearMap.id ℝ E - P n)))‖
  let b : ℝ := ‖(ContinuousLinearMap.id ℝ E - P n) (K ((ContinuousLinearMap.id ℝ E - P n) φ))‖
  have ha : 0 ≤ a := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hR_le : ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖ ≤ R₀ :=
    le_add_of_nonneg_right zero_le_one
  have ha_le : a ≤ max 1 C₁ * a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 C₁) ha
  have hqb_le : q * (C₁ * b) ≤ q * (max 1 C₁ * b) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) hb) hq
  calc
    ‖φ - iteratedKulkarniApprox P K f n‖
        ≤ ‖Ring.inverse (ContinuousLinearMap.id ℝ E - K)‖ *
            (a + q * ‖φ - kulkarniModifiedApprox P K f n‖) := hiter
    _ ≤ R₀ * (a + q * (C₁ * b)) := by gcongr
    _ ≤ R₀ * (max 1 C₁ * a + q * (max 1 C₁ * b)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha_le hqb_le) hR₀.le
    _ = C * (a + q * b) := by ring

end EventualStability

/-! ### Concrete Non-Degenerate Two-Dimensional Euclidean Witness -/

section TwoDimWitness

/-- Coordinate projection `P(x₀, x₁) = (x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoDimProjCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Definitional formula for `IntegralEquation.twoDimProjCLM`. -/
theorem twoDimProjCLM_def :
    twoDimProjCLM =
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem twoDimProjCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimProjCLM x 0 = x 0 := by
  simp [twoDimProjCLM]

@[simp, grind =]
theorem twoDimProjCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimProjCLM x 1 = 0 := by
  simp [twoDimProjCLM]

/-- `twoDimProjCLM` is idempotent (`P² = P`). -/
theorem twoDimProjCLM_comp_self :
    twoDimProjCLM.comp twoDimProjCLM = twoDimProjCLM := by
  ext x i
  fin_cases i <;> simp

/-- Non-symmetric operator `K(x₀, x₁) = ((1/2) x₁, (1/4) x₀ + (1/4) x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoDimKernelCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight
      ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight
      ((1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Definitional formula for `IntegralEquation.twoDimKernelCLM`. -/
theorem twoDimKernelCLM_def :
    twoDimKernelCLM =
      (EuclideanSpace.proj (1 : Fin 2)).smulRight
          ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (0 : Fin 2)).smulRight
          ((1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem twoDimKernelCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimKernelCLM x 0 = (1 / 2 : ℝ) * x 1 := by
  simp only [Fin.isValue, twoDimKernelCLM, one_div, add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero]
  ring

@[simp, grind =]
theorem twoDimKernelCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimKernelCLM x 1 = (1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 := by
  simp only [Fin.isValue, twoDimKernelCLM, one_div, add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_add, PiLp.add_apply, PiLp.smul_apply, ne_eq, one_ne_zero,
    not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one,
    zero_add]
  ring

private noncomputable def mkTwoDimVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma mkTwoDimVec_zero (a b : ℝ) : mkTwoDimVec a b 0 = a := by
  simp [mkTwoDimVec]

private lemma mkTwoDimVec_one (a b : ℝ) : mkTwoDimVec a b 1 = b := by
  simp [mkTwoDimVec]

private lemma norm_sq_twoDim (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_lt_of_norm_sq_lt {v w : EuclideanSpace ℝ (Fin 2)}
    (h : ‖v‖ ^ 2 < ‖w‖ ^ 2) : ‖v‖ < ‖w‖ := by
  nlinarith [norm_nonneg v, norm_nonneg w]

private noncomputable def mkTwoDimCLM (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (mkTwoDimVec m₀₀ m₁₀) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (mkTwoDimVec m₀₁ m₁₁)

private lemma mkTwoDimCLM_apply_zero (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mkTwoDimCLM m₀₀ m₀₁ m₁₀ m₁₁ x 0 = m₀₀ * x 0 + m₀₁ * x 1 := by
  simp only [Fin.isValue, mkTwoDimCLM, add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, mkTwoDimVec_zero, smul_eq_mul]
  ring

private lemma mkTwoDimCLM_apply_one (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mkTwoDimCLM m₀₀ m₀₁ m₁₀ m₁₁ x 1 = m₁₀ * x 0 + m₁₁ * x 1 := by
  simp only [Fin.isValue, mkTwoDimCLM, add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, mkTwoDimVec_one, smul_eq_mul]
  ring

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` (`P = twoDimProjCLM`,
`K = twoDimKernelCLM`) showing simultaneous invertibility of `I - K`, `I - P K`, `I - K P`, and
`I - K^M`, pairwise distinctness of `P K`, `K P`, `K^M`, and `K`, strictly decreasing non-vanishing
residual norms, and the strict Euclidean error hierarchy
`0 < ‖φ - uTilde‖ < ‖φ - uM‖ < ‖φ - uS‖ < ‖φ - uC‖`. -/
theorem exists_twoDim_iteratedProjection_witness :
    ∃ (φ f uC uS uM uTilde : EuclideanSpace ℝ (Fin 2)),
      let P := twoDimProjCLM
      let K := twoDimKernelCLM
      let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P
      P.comp P = P ∧
      P.comp K ≠ K.comp P ∧
      P.comp K ≠ kulkarniModifiedOp P K ∧
      K.comp P ≠ kulkarniModifiedOp P K ∧
      kulkarniModifiedOp P K ≠ K ∧
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - K) ∧
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P.comp K) ∧
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - K.comp P) ∧
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - kulkarniModifiedOp P K) ∧
      φ - K φ = f ∧
      uC - P (K uC) = P f ∧
      uS = K uC + f ∧
      uM - kulkarniModifiedOp P K uM = f ∧
      uTilde = K uM + f ∧
      0 < ‖K (Q (K (Q φ)))‖ ∧
      ‖K (Q (K (Q φ)))‖ < ‖Q (K (Q φ))‖ ∧
      ‖Q (K (Q φ))‖ < ‖K (Q φ)‖ ∧
      ‖K (Q φ)‖ < ‖Q φ‖ ∧
      0 < ‖φ - uTilde‖ ∧
      ‖φ - uTilde‖ < ‖φ - uM‖ ∧
      ‖φ - uM‖ < ‖φ - uS‖ ∧
      ‖φ - uS‖ < ‖φ - uC‖ := by
  let φ := mkTwoDimVec 1 1
  let f := mkTwoDimVec (1 / 2) (1 / 2)
  let uC := mkTwoDimVec (1 / 2) 0
  let uS := mkTwoDimVec (1 / 2) (5 / 8)
  let uM := mkTwoDimVec (6 / 7) (5 / 7)
  let uTilde := mkTwoDimVec (6 / 7) (25 / 28)
  have hUnitK :
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - twoDimKernelCLM) := by
    refine ⟨⟨ContinuousLinearMap.id ℝ _ - twoDimKernelCLM,
      mkTwoDimCLM (6 / 5) (4 / 5) (2 / 5) (8 / 5), ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply, Fin.zero_eta,
          Fin.isValue, PiLp.sub_apply, mkTwoDimCLM_apply_zero, twoDimKernelCLM_apply_zero,
          one_div, mkTwoDimCLM_apply_one, one_apply_eq_self]
        ring
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply, Fin.mk_one,
          Fin.isValue, PiLp.sub_apply, mkTwoDimCLM_apply_one, twoDimKernelCLM_apply_one,
          one_div, mkTwoDimCLM_apply_zero, one_apply_eq_self]
        ring
    · ext x i
      fin_cases i
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply, map_sub,
          Fin.zero_eta, Fin.isValue, PiLp.sub_apply, mkTwoDimCLM_apply_zero,
          twoDimKernelCLM_apply_zero, one_div, twoDimKernelCLM_apply_one, one_apply_eq_self]
        ring
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply, map_sub,
          Fin.mk_one, Fin.isValue, PiLp.sub_apply, mkTwoDimCLM_apply_one,
          twoDimKernelCLM_apply_zero, one_div, twoDimKernelCLM_apply_one, one_apply_eq_self]
        ring
  have hUnitPK :
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        twoDimProjCLM.comp twoDimKernelCLM) := by
    refine ⟨⟨ContinuousLinearMap.id ℝ _ - twoDimProjCLM.comp twoDimKernelCLM,
      mkTwoDimCLM 1 (1 / 2) 0 1, ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i <;> simp [mkTwoDimCLM_apply_zero, mkTwoDimCLM_apply_one]
    · ext x i
      fin_cases i <;> simp [mkTwoDimCLM_apply_zero, mkTwoDimCLM_apply_one]
  have hUnitKP :
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        twoDimKernelCLM.comp twoDimProjCLM) :=
    (isUnit_id_sub_comp_comm twoDimProjCLM twoDimKernelCLM).mp hUnitPK
  have hUnitKM :
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        kulkarniModifiedOp twoDimProjCLM twoDimKernelCLM) := by
    refine ⟨⟨ContinuousLinearMap.id ℝ _ - kulkarniModifiedOp twoDimProjCLM twoDimKernelCLM,
      mkTwoDimCLM (8 / 7) (4 / 7) (2 / 7) (8 / 7), ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply,
          kulkarniModifiedOp_apply, Fin.zero_eta, Fin.isValue, PiLp.sub_apply,
          mkTwoDimCLM_apply_zero, PiLp.add_apply, twoDimProjCLM_apply_zero,
          twoDimKernelCLM_apply_zero, one_div, mkTwoDimCLM_apply_one, twoDimProjCLM_apply_one,
          mul_zero, add_zero, sub_zero, one_apply_eq_self]
        ring
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply,
          kulkarniModifiedOp_apply, Fin.mk_one, Fin.isValue, PiLp.sub_apply,
          mkTwoDimCLM_apply_one, PiLp.add_apply, twoDimProjCLM_apply_one,
          twoDimKernelCLM_apply_one, one_div, twoDimProjCLM_apply_zero, mkTwoDimCLM_apply_zero,
          mul_zero, add_zero, zero_add, sub_zero, one_apply_eq_self]
        ring
    · ext x i
      fin_cases i
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply,
          kulkarniModifiedOp_apply, map_sub, map_add, Fin.zero_eta, Fin.isValue, PiLp.sub_apply,
          mkTwoDimCLM_apply_zero, PiLp.add_apply, twoDimProjCLM_apply_zero,
          twoDimKernelCLM_apply_zero, one_div, twoDimProjCLM_apply_one, mul_zero, add_zero,
          twoDimKernelCLM_apply_one, zero_add, sub_zero, one_apply_eq_self]
        ring
      · simp only [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply,
          kulkarniModifiedOp_apply, map_sub, map_add, Fin.mk_one, Fin.isValue, PiLp.sub_apply,
          mkTwoDimCLM_apply_one, PiLp.add_apply, twoDimProjCLM_apply_zero,
          twoDimKernelCLM_apply_zero, one_div, twoDimProjCLM_apply_one, mul_zero, add_zero,
          twoDimKernelCLM_apply_one, zero_add, sub_zero, one_apply_eq_self]
        ring
  refine ⟨φ, f, uC, uS, uM, uTilde, twoDimProjCLM_comp_self, ?_, ?_, ?_, ?_,
    hUnitK, hUnitPK, hUnitKP, hUnitKM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun v ↦ v 0) (DFunLike.congr_fun h (mkTwoDimVec 0 1))
    simp [mkTwoDimVec_one] at h0
  · intro h
    have h1 := congr_arg (fun v ↦ v 1) (DFunLike.congr_fun h (mkTwoDimVec 1 0))
    simp [mkTwoDimVec_zero] at h1
  · intro h
    have h0 := congr_arg (fun v ↦ v 0) (DFunLike.congr_fun h (mkTwoDimVec 0 1))
    simp [mkTwoDimVec_one] at h0
  · intro h
    have h1 := congr_arg (fun v ↦ v 1) (DFunLike.congr_fun h (mkTwoDimVec 0 1))
    simp [mkTwoDimVec_zero, mkTwoDimVec_one] at h1
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, mkTwoDimVec_zero,
        twoDimKernelCLM_apply_zero, one_div, mkTwoDimVec_one, mul_one, φ, f]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, mkTwoDimVec_one,
        twoDimKernelCLM_apply_one, one_div, mkTwoDimVec_zero, mul_one, φ, f]
      norm_num
  · ext i
    fin_cases i <;> simp [f, uC, mkTwoDimVec_zero, mkTwoDimVec_one]
  · ext i
    fin_cases i
    · simp [f, uC, uS, mkTwoDimVec_zero, mkTwoDimVec_one]
    · simp only [one_div, Fin.mk_one, Fin.isValue, mkTwoDimVec_one, PiLp.add_apply,
        twoDimKernelCLM_apply_one, mkTwoDimVec_zero, mul_zero, add_zero, uS, uC, f]
      norm_num
  · ext i
    fin_cases i
    · simp only [kulkarniModifiedOp_apply, Fin.zero_eta, Fin.isValue, PiLp.sub_apply,
        mkTwoDimVec_zero, PiLp.add_apply, twoDimProjCLM_apply_zero, twoDimKernelCLM_apply_zero,
        one_div, mkTwoDimVec_one, twoDimProjCLM_apply_one, mul_zero, add_zero, sub_zero, uM, f]
      norm_num
    · simp only [kulkarniModifiedOp_apply, Fin.mk_one, Fin.isValue, PiLp.sub_apply,
        mkTwoDimVec_one, PiLp.add_apply, twoDimProjCLM_apply_one, twoDimKernelCLM_apply_one,
        one_div, twoDimProjCLM_apply_zero, mkTwoDimVec_zero, mul_zero, add_zero, zero_add,
        sub_zero, uM, f]
      norm_num
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, mkTwoDimVec_zero, one_div, PiLp.add_apply,
        twoDimKernelCLM_apply_zero, mkTwoDimVec_one, uTilde, uM, f]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, mkTwoDimVec_one, one_div, PiLp.add_apply,
        twoDimKernelCLM_apply_one, mkTwoDimVec_zero, uTilde, uM, f]
      norm_num
  · rw [norm_pos_iff]
    intro h
    have h0 := congr_arg (fun v ↦ v 0) h
    simp only [Fin.isValue, sub_apply, ContinuousLinearMap.id_apply, map_sub, PiLp.sub_apply,
      twoDimKernelCLM_apply_zero, one_div, twoDimKernelCLM_apply_one, mkTwoDimVec_one, mul_one,
      twoDimProjCLM_apply_zero, twoDimProjCLM_apply_one, mul_zero, add_zero, sub_zero,
      PiLp.zero_apply, φ] at h0
    linarith
  · refine norm_lt_of_norm_sq_lt ?_
    rw [norm_sq_twoDim, norm_sq_twoDim]
    simp only [Fin.isValue, sub_apply, ContinuousLinearMap.id_apply, map_sub, PiLp.sub_apply,
      twoDimKernelCLM_apply_zero, one_div, twoDimKernelCLM_apply_one, mkTwoDimVec_one, mul_one,
      twoDimProjCLM_apply_zero, twoDimProjCLM_apply_one, mul_zero, add_zero, sub_self, sub_zero,
      zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_sub_cancel_left,
      inv_pow, φ]
    nlinarith
  · refine norm_lt_of_norm_sq_lt ?_
    rw [norm_sq_twoDim, norm_sq_twoDim]
    simp [φ, mkTwoDimVec_one]
  · refine norm_lt_of_norm_sq_lt ?_
    rw [norm_sq_twoDim, norm_sq_twoDim]
    simp only [Fin.isValue, sub_apply, ContinuousLinearMap.id_apply, map_sub, PiLp.sub_apply,
      twoDimKernelCLM_apply_zero, one_div, mkTwoDimVec_one, mul_one, twoDimProjCLM_apply_one,
      mul_zero, sub_zero, inv_pow, twoDimKernelCLM_apply_one, mkTwoDimVec_zero,
      twoDimProjCLM_apply_zero, add_zero, add_sub_cancel_right, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, zero_add, φ]
    norm_num
  · rw [norm_pos_iff]
    intro h
    have h0 := congr_arg (fun v ↦ v 0) h
    simp only [Fin.isValue, PiLp.sub_apply, mkTwoDimVec_zero, PiLp.zero_apply, φ, uTilde] at h0
    norm_num at h0
  · refine norm_lt_of_norm_sq_lt ?_
    rw [norm_sq_twoDim, norm_sq_twoDim]
    simp only [Fin.isValue, PiLp.sub_apply, mkTwoDimVec_zero, mkTwoDimVec_one, add_lt_add_iff_left,
      φ, uTilde, uM]
    norm_num
  · refine norm_lt_of_norm_sq_lt ?_
    rw [norm_sq_twoDim, norm_sq_twoDim]
    simp only [Fin.isValue, PiLp.sub_apply, mkTwoDimVec_zero, mkTwoDimVec_one, one_div, φ, uM, uS]
    norm_num
  · refine norm_lt_of_norm_sq_lt ?_
    rw [norm_sq_twoDim, norm_sq_twoDim]
    simp only [Fin.isValue, one_div, PiLp.sub_apply, mkTwoDimVec_zero, mkTwoDimVec_one, sub_zero,
      one_pow, add_lt_add_iff_left, sq_lt_one_iff_abs_lt_one, φ, uS, uC]
    norm_num

end TwoDimWitness

end IntegralEquation
