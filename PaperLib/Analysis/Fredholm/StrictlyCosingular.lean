module

public import PaperLib.Analysis.Fredholm.Inessential
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.UnconditionalBasisRigidity.Subprojective
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.LocallyConvex.Transpose
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint
public import TauCeti.Analysis.Normed.Module.Dual.Quotient

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Strictly Cosingular Operators, Semi-Fredholm Transpose Duality, and Superprojective Spaces

This module develops strictly cosingular continuous linear operators between topological and Banach
spaces, Banach-space transpose duality between upper semi-Fredholm operators and operators with
closed finite-codimension range, and superprojective Banach spaces (complementing
`NormedSpace.IsSubprojective` from `PaperLib.Analysis.UnconditionalBasisRigidity.Subprojective`):

1. **Strictly cosingular operators** (`ContinuousLinearMap.IsStrictlyCosingular`): continuous
   linear maps $T \colon E \to F$ such that no composition $q_N \circ T \colon E \to F / N$ with
   the quotient projection onto a closed infinite-codimension subspace $N \le F$ is surjective,
   together with its range-sum characterization
   (`ContinuousLinearMap.surjective_mkQL_comp_iff_range_sup_eq_top`,
   `ContinuousLinearMap.isStrictlyCosingular_iff_range_sup`), two-sided operator ideal and
   norm-closedness properties (`isStrictlyCosingular_zero`, `IsStrictlyCosingular.smul`,
   `IsStrictlyCosingular.neg`, `IsStrictlyCosingular.comp_left`,
   `IsStrictlyCosingular.comp_right`, `isClosed_setOf_isStrictlyCosingular`), duality with strictly
   singular transposes (`isStrictlyCosingular_of_isStrictlySingular_precomp`), inclusion of compact
   operators (`isStrictlyCosingular_of_isCompactOperator`), and non-vacuity witnesses on
   $\ell^1(\mathbb{N}, \mathbb{K})$ and $C([0, 1], \mathbb{K})$.
2. **Banach-space semi-Fredholm transpose duality** (`ContinuousLinearMap.precomp`): for bounded
   operators $T \colon E \to F$ between real or complex Banach spaces, explicit kernel and cokernel
   identifications for the transpose $T' \colon F^* \to E^*$
   (`ContinuousLinearMap.kerPrecompEquivStrongDualQuotientRange`,
   `ContinuousLinearMap.cokerPrecompEquivStrongDualKer`), the closed-range annihilator identity
   `ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker`, and the dual equivalences
   `ContinuousLinearMap.isUpperSemiFredholm_precomp_iff` ($T' \in \Phi_+(F^*, E^*) \iff
   T \in \widetilde{\Phi}_-(E, F)$) and `ContinuousLinearMap.hasClosedFiniteCoker_precomp_iff`
   ($T' \in \widetilde{\Phi}_-(F^*, E^*) \iff T \in \Phi_+(E, F)$).
3. **Superprojective Banach spaces** (`NormedSpace.IsSuperprojective`): Banach spaces in which
   every closed infinite-codimension subspace is contained in a further closed infinite-codimension
   complemented subspace, together with the complemented-quotient splitting helper
   `Submodule.ClosedComplemented.exists_quotientEquiv` and Hilbert-space witnesses
   (`InnerProductSpace.isSuperprojective`, `NormedSpace.isSuperprojective_lp_two`).

## Main declarations

* `ContinuousLinearMap.IsStrictlyCosingular`, `ContinuousLinearMap.isStrictlyCosingular_def`,
  `ContinuousLinearMap.isStrictlyCosingular_iff`,
  `ContinuousLinearMap.surjective_mkQL_comp_iff_range_sup_eq_top`,
  `ContinuousLinearMap.isStrictlyCosingular_iff_range_sup`
* `ContinuousLinearMap.isStrictlyCosingular_zero`, `ContinuousLinearMap.IsStrictlyCosingular.smul`,
  `ContinuousLinearMap.IsStrictlyCosingular.neg`,
  `ContinuousLinearMap.IsStrictlyCosingular.comp_left`,
  `ContinuousLinearMap.IsStrictlyCosingular.comp_right`,
  `ContinuousLinearMap.isClosed_setOf_isStrictlyCosingular`,
  `ContinuousLinearMap.isStrictlyCosingular_of_isStrictlySingular_precomp`,
  `ContinuousLinearMap.isStrictlyCosingular_of_isCompactOperator`,
  `ContinuousLinearMap.not_isStrictlyCosingular_id_lp_one`,
  `ContinuousLinearMap.not_isStrictlySingular_id_lp_one`,
  `ContinuousLinearMap.not_isStrictlySingular_id_continuousMap_Icc`
* `ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker`,
  `ContinuousLinearMap.isUpperSemiFredholm_precomp_iff`,
  `ContinuousLinearMap.hasClosedFiniteCoker_precomp_iff`
* `NormedSpace.IsSuperprojective`, `NormedSpace.isSuperprojective_def`,
  `NormedSpace.isSuperprojective_iff`,
  `Submodule.ClosedComplemented.exists_quotientEquiv`,
  `InnerProductSpace.isSuperprojective`, `NormedSpace.isSuperprojective_lp_two`

## References

* Manuel González, Margot Salas-Brown, *Two classes of operators related to the perturbation
  classes problem*, arXiv:2302.04506 (2023) (source licensed under CC BY 4.0).
-/

open Filter Set Topology
open scoped ENNReal NNReal lp

@[expose] public noncomputable section

/-! ### 1. Strictly Cosingular Operators -/

namespace ContinuousLinearMap

section StrictlyCosingularDefs

variable {𝕜 E F G : Type*} [Ring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- A continuous linear operator `T : E →L[𝕜] F` is **strictly cosingular** if for every closed
subspace `N ≤ F` of infinite codimension (`¬ N.CoFG`), the quotient composition
`N.mkQL.comp T : E →L[𝕜] F ⧸ N` is not surjective. -/
def IsStrictlyCosingular (T : E →L[𝕜] F) : Prop :=
  ∀ N : Submodule 𝕜 F, IsClosed (N : Set F) → ¬ N.CoFG → ¬ Function.Surjective (N.mkQL.comp T)

/-- Definitional unfolding of `ContinuousLinearMap.IsStrictlyCosingular`. -/
theorem isStrictlyCosingular_def (T : E →L[𝕜] F) :
    T.IsStrictlyCosingular ↔
      ∀ N : Submodule 𝕜 F, IsClosed (N : Set F) → ¬ N.CoFG →
        ¬ Function.Surjective (N.mkQL.comp T) :=
  Iff.rfl

/-- Characterization of `ContinuousLinearMap.IsStrictlyCosingular`. -/
@[simp, grind =]
theorem isStrictlyCosingular_iff (T : E →L[𝕜] F) :
    T.IsStrictlyCosingular ↔
      ∀ N : Submodule 𝕜 F, IsClosed (N : Set F) → ¬ N.CoFG →
        ¬ Function.Surjective (N.mkQL.comp T) :=
  Iff.rfl

/-- Surjectivity of `N.mkQL.comp T : E →L[𝕜] F ⧸ N` is equivalent to `T.range ⊔ N = ⊤`. -/
theorem surjective_mkQL_comp_iff_range_sup_eq_top (T : E →L[𝕜] F) (N : Submodule 𝕜 F) :
    Function.Surjective (N.mkQL.comp T) ↔ T.range ⊔ N = ⊤ := by
  change Function.Surjective ((N.mkQL.comp T : E →L[𝕜] F ⧸ N) : E →ₗ[𝕜] F ⧸ N) ↔ _
  rw [← LinearMap.range_eq_top, toLinearMap_comp, Submodule.toLinearMap_mkQL,
    LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]

/-- Range-sum characterization of `ContinuousLinearMap.IsStrictlyCosingular`: `T : E →L[𝕜] F` is
strictly cosingular iff `T.range ⊔ N ≠ ⊤` for every closed infinite-codimension subspace
`N ≤ F`. -/
theorem isStrictlyCosingular_iff_range_sup (T : E →L[𝕜] F) :
    T.IsStrictlyCosingular ↔
      ∀ N : Submodule 𝕜 F, IsClosed (N : Set F) → ¬ N.CoFG → T.range ⊔ N ≠ ⊤ := by
  simp only [isStrictlyCosingular_iff, surjective_mkQL_comp_iff_range_sup_eq_top]

/-- The zero operator is strictly cosingular. -/
theorem isStrictlyCosingular_zero : (0 : E →L[𝕜] F).IsStrictlyCosingular := by
  rw [isStrictlyCosingular_iff_range_sup]
  intro N _ hN_cofg hsup
  change (0 : E →ₗ[𝕜] F).range ⊔ N = ⊤ at hsup
  rw [LinearMap.range_zero, bot_sup_eq] at hsup
  exact hN_cofg (hsup ▸ Submodule.CoFG.top)

/-- Negation of a strictly cosingular operator is strictly cosingular. -/
theorem IsStrictlyCosingular.neg [IsTopologicalAddGroup F] {T : E →L[𝕜] F}
    (hT : T.IsStrictlyCosingular) : (-T).IsStrictlyCosingular := by
  rw [isStrictlyCosingular_iff_range_sup] at hT ⊢
  intro N hN_closed hN_cofg hsup
  refine hT N hN_closed hN_cofg (top_unique ?_)
  rw [← hsup]
  refine sup_le_sup_right ?_ N
  rintro _ ⟨x, rfl⟩
  exact Submodule.neg_mem _ ⟨x, rfl⟩

/-- Precomposing a strictly cosingular operator with a continuous linear map is strictly
cosingular. -/
theorem IsStrictlyCosingular.comp_left {S : F →L[𝕜] G} (hS : S.IsStrictlyCosingular)
    (T : E →L[𝕜] F) : (S.comp T).IsStrictlyCosingular := by
  intro N hN_closed hN_cofg hsurj
  rw [← comp_assoc] at hsurj
  exact hS N hN_closed hN_cofg (Function.Surjective.of_comp hsurj)

/-- Postcomposing a strictly cosingular operator with a continuous linear map is strictly
cosingular. -/
theorem IsStrictlyCosingular.comp_right [IsTopologicalAddGroup G]
    {T : E →L[𝕜] F} (hT : T.IsStrictlyCosingular) (S : F →L[𝕜] G) :
    (S.comp T).IsStrictlyCosingular := by
  intro N hN_closed hN_cofg hsurj
  have : T1Space (G ⧸ N) := QuotientAddGroup.t1Space_iff.mpr hN_closed
  let A : F →L[𝕜] G ⧸ N := N.mkQL.comp S
  have hA_surj : Function.Surjective A := by
    rw [← comp_assoc, coe_comp] at hsurj
    exact Function.Surjective.of_comp hsurj
  have hker_cofg : ¬ A.ker.CoFG := fun hcofg ↦ by
    have : Module.Finite 𝕜 (F ⧸ A.ker) := hcofg
    let e : (F ⧸ A.ker) ≃ₗ[𝕜] (G ⧸ N) :=
      (A.toLinearMap.quotKerEquivRange).trans
        (LinearEquiv.ofTop A.range (LinearMap.range_eq_top.mpr hA_surj))
    exact hN_cofg (Module.Finite.equiv e)
  refine hT A.ker A.isClosed_ker hker_cofg fun q ↦ ?_
  obtain ⟨y, rfl⟩ := A.ker.mkQ_surjective q
  obtain ⟨x, hx⟩ := hsurj (A y)
  refine ⟨x, ?_⟩
  change A.ker.mkQ (T x) = A.ker.mkQ y
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_ker,
    coe_coe, map_sub, sub_eq_zero]
  exact hx

end StrictlyCosingularDefs

section StrictlyCosingularSmul

variable {𝕜 E F : Type*} [CommRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 F]

/-- Scalar multiples of strictly cosingular operators are strictly cosingular. -/
theorem IsStrictlyCosingular.smul {T : E →L[𝕜] F} (hT : T.IsStrictlyCosingular) (a : 𝕜) :
    (a • T).IsStrictlyCosingular := by
  rw [isStrictlyCosingular_iff_range_sup] at hT ⊢
  intro N hN_closed hN_cofg hsup
  refine hT N hN_closed hN_cofg (top_unique ?_)
  rw [← hsup]
  refine sup_le_sup_right ?_ N
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ a ⟨x, rfl⟩

end StrictlyCosingularSmul

section StrictlyCosingularBanach

private lemma not_finite_strongDual_of_not_finiteDimensional {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (hV : ¬ FiniteDimensional 𝕜 V) :
    ¬ Module.Finite 𝕜 (StrongDual 𝕜 V) := fun hfin ↦ by
  have : Module.Finite 𝕜 (StrongDual 𝕜 V) := hfin
  let φ : V →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 V) :=
    (ContinuousLinearMap.coeLM 𝕜).comp (NormedSpace.inclusionInDoubleDual 𝕜 V).toLinearMap
  have hinj : Function.Injective φ := fun x y hxy ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun f ↦ LinearMap.congr_fun hxy f
  exact hV (Module.Finite.of_injective φ hinj)

private lemma finiteDimensional_strongDual_iff {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    FiniteDimensional 𝕜 (StrongDual 𝕜 V) ↔ FiniteDimensional 𝕜 V := by
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · by_contra hV
    exact not_finite_strongDual_of_not_finiteDimensional hV hfin
  · have : Module.Finite 𝕜 V := hfin
    exact Module.Finite.of_injective (ContinuousLinearMap.coeLM 𝕜)
      ContinuousLinearMap.coe_injective

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The set of strictly cosingular operators between Banach spaces is closed in operator norm. -/
theorem isClosed_setOf_isStrictlyCosingular :
    IsClosed {T : E →L[𝕜] F | T.IsStrictlyCosingular} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro T hT
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isStrictlyCosingular_iff] at hT
  push Not at hT
  obtain ⟨N, hN_closed, hN_cofg, hsurj⟩ := hT
  have : IsClosed (N : Set F) := hN_closed
  obtain ⟨C, hC_pos, hpre⟩ := (N.mkQL.comp T).exists_preimage_norm_le hsurj
  refine ⟨(2 * C)⁻¹, by positivity, fun S hS hS_sc ↦ hS_sc N hN_closed hN_cofg ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hS
  let Q₀ : E →L[𝕜] F ⧸ N := N.mkQL.comp T
  let R : Q₀.NonlinearRightInverse :=
    { toFun := fun z ↦ Classical.choose (hpre z)
      nnNorm := Real.toNNReal C
      bound' := fun z ↦ by
        rw [Real.coe_toNNReal C hC_pos.le]
        exact (Classical.choose_spec (hpre z)).2
      right_inv' := fun z ↦ (Classical.choose_spec (hpre z)).1 }
  have hlt : ‖N.mkQL.comp S - Q₀‖ < (R.nnNorm : ℝ)⁻¹ := by
    rw [show N.mkQL.comp S - Q₀ = N.mkQL.comp (S - T) by ext x; simp [Q₀]]
    calc ‖N.mkQL.comp (S - T)‖ ≤ ‖S - T‖ := N.norm_mkQL_comp_le (S - T)
      _ < (2 * C)⁻¹ := hS
      _ < C⁻¹ := inv_strictAnti₀ hC_pos (by linarith)
      _ = (R.nnNorm : ℝ)⁻¹ := by simp [R, Real.coe_toNNReal C hC_pos.le]
  exact surjective_of_norm_sub_lt_inv_rightInverse Q₀ (N.mkQL.comp S) R hlt

/-- **Whitley's duality criterion**: if the Banach transpose `precomp 𝕜 T` of `T : E →L[𝕜] F`
between Banach spaces is strictly singular, then `T` is strictly cosingular. -/
theorem isStrictlyCosingular_of_isStrictlySingular_precomp {T : E →L[𝕜] F}
    (hT : (ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsStrictlySingular) :
    T.IsStrictlyCosingular := by
  intro N hN_closed hN_cofg hsurj
  have : IsClosed (N : Set F) := hN_closed
  let Q : E →L[𝕜] F ⧸ N := N.mkQL.comp T
  obtain ⟨C, hC_pos, hpre⟩ := Q.exists_preimage_norm_le hsurj
  let M : Submodule 𝕜 (StrongDual 𝕜 F) := N.orthogonalBilin (topDualPairing 𝕜 F).flip
  have hM_closed : IsClosed (M : Set (StrongDual 𝕜 F)) := by
    dsimp only [M]
    rw [← N.range_precomp_mkQL]
    have hiso : Isometry (ContinuousLinearMap.precomp 𝕜 N.mkQL :
        StrongDual 𝕜 (F ⧸ N) →L[𝕜] StrongDual 𝕜 F) :=
      AddMonoidHomClass.isometry_of_norm _ fun g ↦ N.norm_comp_mkQL g
    exact hiso.isClosedEmbedding.isClosed_range
  have hM_inf : ¬ Module.Finite 𝕜 M := fun hfin ↦ by
    have : Module.Finite 𝕜 M := hfin
    have : Module.Finite 𝕜 (StrongDual 𝕜 (F ⧸ N)) :=
      Module.Finite.equiv N.quotientDualEquivAnnihilator.symm.toLinearEquiv
    exact not_finite_strongDual_of_not_finiteDimensional hN_cofg ‹_›
  refine hT M hM_closed hM_inf ⟨C⁻¹, inv_pos.mpr hC_pos, fun ⟨f, hfM⟩ ↦ ?_⟩
  let g : StrongDual 𝕜 (F ⧸ N) := N.quotientDualEquivAnnihilator.symm ⟨f, hfM⟩
  have hgnorm : ‖g‖ = ‖f‖ := N.quotientDualEquivAnnihilator.symm.norm_map ⟨f, hfM⟩
  have hg_le : ‖g‖ ≤ C * ‖(ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f‖ := by
    refine opNorm_le_bound _ (mul_nonneg hC_pos.le (norm_nonneg _)) fun z ↦ ?_
    obtain ⟨x, hQx, hx_norm⟩ := hpre z
    have hgz : g z = (ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f x := by
      rw [← hQx]
      change g (N.mkQL (T x)) = f (T x)
      exact N.quotientDualEquivAnnihilator_symm_apply_mk ⟨f, hfM⟩ (T x)
    rw [hgz]
    calc ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f x‖
        ≤ ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f‖ * ‖x‖ :=
          ((ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f).le_opNorm x
      _ ≤ ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f‖ *
            (C * ‖z‖) :=
          mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      _ = C * ‖(ContinuousLinearMap.precomp 𝕜 T :
            StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f‖ * ‖z‖ := by
          ring
  rw [hgnorm] at hg_le
  change C⁻¹ * ‖f‖ ≤
    ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) f‖
  rw [inv_mul_le_iff₀ hC_pos]
  exact hg_le

/-- Every compact operator between Banach spaces over `ℝ` or `ℂ` is strictly cosingular. -/
theorem isStrictlyCosingular_of_isCompactOperator {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    T.IsStrictlyCosingular :=
  isStrictlyCosingular_of_isStrictlySingular_precomp hT.precomp.isStrictlySingular

alias _root_.IsCompactOperator.isStrictlyCosingular := isStrictlyCosingular_of_isCompactOperator

end StrictlyCosingularBanach

section StrictlyCosingularWitnesses

private lemma not_isStrictlyCosingular_id_of_not_finite {𝕜 E : Type*} [Ring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T1Space E]
    (hE : ¬ Module.Finite 𝕜 E) :
    ¬ (ContinuousLinearMap.id 𝕜 E).IsStrictlyCosingular := by
  intro hid
  have hbot_cofg : ¬ (⊥ : Submodule 𝕜 E).CoFG := fun hcofg ↦
    hE (Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl))
  exact hid ⊥ isClosed_singleton hbot_cofg (by simpa using Submodule.mkQ_surjective ⊥)

private lemma not_isStrictlySingular_id_of_not_finite {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hE : ¬ Module.Finite 𝕜 E) :
    ¬ (ContinuousLinearMap.id 𝕜 E).IsStrictlySingular := by
  intro hid
  have htop_inf : ¬ Module.Finite 𝕜 (⊤ : Submodule 𝕜 E) := fun _ ↦
    hE (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := E)))
  exact hid ⊤ isClosed_univ htop_inf ⟨1, zero_lt_one, fun x ↦ by simp⟩

private lemma not_finite_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Module.Finite 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 1) (𝕜 := 𝕜)).finite

private lemma not_finite_continuousMap_Icc (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Module.Finite 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) := fun _ ↦ by
  let v : ℕ → C(Set.Icc (0 : ℝ) 1, 𝕜) := fun n ↦
    { toFun := fun t ↦ ((t : ℝ) : 𝕜) ^ n
      continuous_toFun := by fun_prop }
  have hv_li : LinearIndependent 𝕜 v := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra! hne
    obtain ⟨i₀, hi₀, hci₀⟩ := hne
    let q : Polynomial 𝕜 := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
    have hq_ne : q ≠ 0 := fun hq0 ↦ hci₀ <| by
      have hcoeff := congrArg (fun p : Polynomial 𝕜 ↦ p.coeff i₀) hq0
      simpa [q, Polynomial.coeff_sum, hi₀] using hcoeff
    have hq_eval : ∀ t : Set.Icc (0 : ℝ) 1, q.eval ((t : ℝ) : 𝕜) = 0 := fun t ↦ by
      have ht := DFunLike.congr_fun hsum t
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, v, ContinuousMap.coe_mk] at ht
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul_X_pow, Polynomial.eval_C]
      exact ht
    let f : ℕ → 𝕜 := fun k ↦ (((k + 1 : ℝ)⁻¹ : ℝ) : 𝕜)
    have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
      have h1 : ((k₁ : ℝ) + 1)⁻¹ = ((k₂ : ℝ) + 1)⁻¹ := RCLike.ofReal_injective hk
      exact Nat.cast_injective (add_right_cancel (inv_injective h1))
    have hf_mem : ∀ k : ℕ, f k ∈ q.roots := fun k ↦ by
      rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      have hk_nonneg : (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
      have hk_le_one : (k + 1 : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact hq_eval ⟨(k + 1 : ℝ)⁻¹, hk_nonneg, hk_le_one⟩
    exact Infinite.not_finite (Finite.of_injective
      (fun k ↦ (⟨f k, Multiset.mem_toFinset.mpr (hf_mem k)⟩ : q.roots.toFinset))
      fun k₁ k₂ h ↦ hf_inj (congrArg Subtype.val h))
  exact Infinite.not_finite hv_li.finite

/-- Positive non-vacuity witness: on `ℓ¹(ℕ, 𝕜)`, the zero operator is strictly cosingular. -/
theorem isStrictlyCosingular_zero_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    (0 : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1).IsStrictlyCosingular :=
  isStrictlyCosingular_zero

/-- Negative non-vacuity witness: on `ℓ¹(ℕ, 𝕜)`, the identity operator is not strictly
cosingular. -/
theorem not_isStrictlyCosingular_id_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).IsStrictlyCosingular :=
  not_isStrictlyCosingular_id_of_not_finite (not_finite_lp_one 𝕜)

/-- Negative non-vacuity witness: on `ℓ¹(ℕ, 𝕜)`, the identity operator is not strictly
singular. -/
theorem not_isStrictlySingular_id_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).IsStrictlySingular :=
  not_isStrictlySingular_id_of_not_finite (not_finite_lp_one 𝕜)

/-- Negative non-vacuity witness: on `C([0, 1], 𝕜)`, the identity operator is not strictly
singular. -/
theorem not_isStrictlySingular_id_continuousMap_Icc (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜)).IsStrictlySingular :=
  not_isStrictlySingular_id_of_not_finite (not_finite_continuousMap_Icc 𝕜)

/-- Negative non-vacuity witness: on `C([0, 1], 𝕜)`, the identity operator is not strictly
cosingular. -/
theorem not_isStrictlyCosingular_id_continuousMap_Icc (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (ContinuousLinearMap.id 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜)).IsStrictlyCosingular :=
  not_isStrictlyCosingular_id_of_not_finite (not_finite_continuousMap_Icc 𝕜)

end StrictlyCosingularWitnesses

/-! ### 2. Banach-Space Semi-Fredholm Transpose Duality -/

section TransposeDuality

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Linear isomorphism identifying the kernel of the Banach transpose `precomp 𝕜 T` with
`StrongDual 𝕜 (F ⧸ T.range)`. -/
def kerPrecompEquivStrongDualQuotientRange (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker ≃ₗ[𝕜]
      StrongDual 𝕜 (F ⧸ T.range) :=
  (LinearEquiv.ofEq _ _ T.ker_precomp_eq_orthogonalBilin_range).trans
    T.range.quotientDualEquivAnnihilator.symm.toLinearEquiv

/-- When `T : E →L[𝕜] F` between Banach spaces has closed range, Hahn–Banach restriction identifies
the cokernel of `precomp 𝕜 T` with `StrongDual 𝕜 T.ker`. -/
def cokerPrecompEquivStrongDualKer (T : E →L[𝕜] F) (hclosed : IsClosed (T.range : Set F)) :
    (StrongDual 𝕜 E ⧸
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range) ≃ₗ[𝕜]
      StrongDual 𝕜 T.ker := by
  let res : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 T.ker :=
    ContinuousLinearMap.precomp 𝕜 T.ker.subtypeL
  have hker : LinearMap.ker (res : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 T.ker) =
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range := by
    rw [T.range_precomp_eq_orthogonalBilin_ker hclosed]
    ext φ
    simp only [LinearMap.mem_ker, Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
      topDualPairing_apply, ContinuousLinearMap.ext_iff, res, coe_coe, precomp_apply,
      comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply, Subtype.forall]
  have hsurj : Function.Surjective (res : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 T.ker) := fun ψ ↦ by
    obtain ⟨φ, hφ, -⟩ := exists_extension_norm_eq T.ker ψ
    exact ⟨φ, ContinuousLinearMap.ext fun x ↦ hφ x⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((res.toLinearMap.quotKerEquivRange).trans
      (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)))

/-- Banach-space semi-Fredholm transpose duality (1): `precomp 𝕜 T` is upper semi-Fredholm iff
`T` has closed finite-codimension range (`T.HasClosedFiniteCoker`). -/
@[grind =]
theorem isUpperSemiFredholm_precomp_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsUpperSemiFredholm ↔
      T.HasClosedFiniteCoker := by
  let T' : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 T
  rw [T'.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    T.hasClosedFiniteCoker_iff_cofg_range]
  refine ⟨fun ⟨hclosed', hker'⟩ ↦ ?_, fun hcofg ↦ ?_⟩
  · have hclosed : IsClosed (T.range : Set F) := T.isClosed_range_precomp_iff.mp hclosed'
    have hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 (F ⧸ T.range)) :=
      Module.Finite.equiv (kerPrecompEquivStrongDualQuotientRange T)
    exact finiteDimensional_strongDual_iff.mp hdual
  · have hclosed : IsClosed (T.range : Set F) :=
      ((T.hasClosedFiniteCoker_iff_cofg_range).mpr hcofg).isClosed_range
    have hclosed' : IsClosed (T'.range : Set (StrongDual 𝕜 E)) :=
      T.isClosed_range_precomp_iff.mpr hclosed
    have hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 (F ⧸ T.range)) :=
      finiteDimensional_strongDual_iff.mpr hcofg
    have hker' : FiniteDimensional 𝕜 T'.ker :=
      Module.Finite.equiv (kerPrecompEquivStrongDualQuotientRange T).symm
    exact ⟨hclosed', hker'⟩

/-- Banach-space semi-Fredholm transpose duality (2): `precomp 𝕜 T` has closed finite-codimension
range (`HasClosedFiniteCoker`) iff `T` is upper semi-Fredholm. -/
@[grind =]
theorem hasClosedFiniteCoker_precomp_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).HasClosedFiniteCoker ↔
      T.IsUpperSemiFredholm := by
  let T' : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 T
  rw [T'.hasClosedFiniteCoker_iff_cofg_range,
    T.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker]
  refine ⟨fun hcofg' ↦ ?_, fun ⟨hclosed, hker⟩ ↦ ?_⟩
  · have hclosed' : IsClosed (T'.range : Set (StrongDual 𝕜 E)) :=
      ((T'.hasClosedFiniteCoker_iff_cofg_range).mpr hcofg').isClosed_range
    have hclosed : IsClosed (T.range : Set F) := T.isClosed_range_precomp_iff.mp hclosed'
    have hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 T.ker) :=
      Module.Finite.equiv (cokerPrecompEquivStrongDualKer T hclosed)
    exact ⟨hclosed, finiteDimensional_strongDual_iff.mp hdual⟩
  · have hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 T.ker) :=
      finiteDimensional_strongDual_iff.mpr hker
    exact Module.Finite.equiv (cokerPrecompEquivStrongDualKer T hclosed).symm

end TransposeDuality

end ContinuousLinearMap

/-! ### 3. Subprojective and Superprojective Banach Spaces -/

namespace Submodule

/-- If `N ≤ X` is a topologically complemented submodule of a Hausdorff topological vector space
`X`, then there exist a closed complement `Q ≤ X` with `(X ⧸ N) ≃L[𝕜] Q` and a continuous linear
surjection `P : X →L[𝕜] N` with `P.ker = Q`. -/
theorem ClosedComplemented.exists_quotientEquiv {𝕜 X : Type*} [Ring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [T1Space X]
    {N : Submodule 𝕜 X} (hN : N.ClosedComplemented) :
    ∃ (Q : Submodule 𝕜 X) (P : X →L[𝕜] N),
      IsClosed (Q : Set X) ∧ Nonempty ((X ⧸ N) ≃L[𝕜] Q) ∧
        Function.Surjective P ∧ P.ker = Q := by
  obtain ⟨Q, hQ⟩ := hN.exists_isTopCompl
  exact ⟨Q, N.projectionOntoL Q hQ, hQ.isClosed', ⟨N.quotientEquivOfIsTopCompl Q hQ⟩,
    N.projectionOntoL_surjective hQ, N.ker_projectionOntoL hQ⟩

end Submodule

namespace NormedSpace

/-- A normed space `X` over `𝕜` is **superprojective** if every closed infinite-codimension
subspace `M ≤ X` is contained in a closed infinite-codimension subspace `N ≥ M` that is
topologically complemented in `X`. -/
def IsSuperprojective (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ M.CoFG →
    ∃ N : Submodule 𝕜 X, M ≤ N ∧ IsClosed (N : Set X) ∧ ¬ N.CoFG ∧ N.ClosedComplemented

/-- Definitional unfolding of `NormedSpace.IsSuperprojective`. -/
theorem isSuperprojective_def (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    IsSuperprojective 𝕜 X ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ M.CoFG →
        ∃ N : Submodule 𝕜 X, M ≤ N ∧ IsClosed (N : Set X) ∧ ¬ N.CoFG ∧ N.ClosedComplemented :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsSuperprojective`. -/
@[simp, grind =]
theorem isSuperprojective_iff (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    IsSuperprojective 𝕜 X ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ M.CoFG →
        ∃ N : Submodule 𝕜 X, M ≤ N ∧ IsClosed (N : Set X) ∧ ¬ N.CoFG ∧ N.ClosedComplemented :=
  Iff.rfl

end NormedSpace

namespace InnerProductSpace

/-- Every complete inner product space over `ℝ` or `ℂ` is superprojective via orthogonal
projection onto closed subspaces. -/
theorem isSuperprojective (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] : NormedSpace.IsSuperprojective 𝕜 X := by
  intro M hM_closed hM_cofg
  have : CompleteSpace M := hM_closed.completeSpace_coe
  exact ⟨M, le_rfl, hM_closed, hM_cofg, ⟨M.orthogonalProjectionOnto, fun x ↦ by simp⟩⟩

end InnerProductSpace

namespace NormedSpace

/-- The Hilbert sequence space `ℓ²(ℕ, 𝕜)` is superprojective. -/
theorem isSuperprojective_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsSuperprojective 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  InnerProductSpace.isSuperprojective 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)

end NormedSpace

end
