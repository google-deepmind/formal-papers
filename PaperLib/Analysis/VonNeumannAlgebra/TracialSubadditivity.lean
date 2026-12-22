module

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Tracial Projection Subadditivity and Positive Chebyshev Spectral Truncation

This module develops closed-subspace and element-level projection meets, joins, and indexed
infima and suprema inside a concrete von Neumann algebra `M : VonNeumannAlgebra H`, proves
Kaplansky's projection parallelogram equivalence $p \vee q - q \sim_M p - p \wedge q$ together with
tracial modularity and finite tracial subadditivity, constructs the Borel spectral projections
$e_{[0, \lambda]}(x)$ and $e_{(\lambda, \infty)}(x)$ inside `M` for positive elements `0 ≤ x`, and
establishes their spectral truncation bounds and the tracial Chebyshev inequality.

## Main declarations

* `VonNeumannAlgebra.projMeet`, `VonNeumannAlgebra.projJoin`, `VonNeumannAlgebra.projInfFamily`,
  `VonNeumannAlgebra.projSupFamily`: binary meet and join and indexed infimum and supremum of
  projections inside `M`, together with De Morgan's law `VonNeumannAlgebra.one_sub_projInfFamily`
  and commuting-meet factorization `VonNeumannAlgebra.projMeet_eq_mul_of_commute`.
* `VonNeumannAlgebra.murrayVonNeumannEquiv_projJoin_sub_projMeet`,
  `VonNeumannAlgebra.trace_projJoin_add_projMeet`, `VonNeumannAlgebra.trace_projJoin_le_add`,
  `VonNeumannAlgebra.trace_one_sub_projInfFamily_eq`,
  `VonNeumannAlgebra.trace_one_sub_projInfFamily_le_sum`: Kaplansky's parallelogram equivalence
  and tracial modularity and finite subadditivity of projection joins.
* `VonNeumannAlgebra.spectralPVM_proj_spectralSetLe_bounds`,
  `VonNeumannAlgebra.spectralProjLe`, `VonNeumannAlgebra.spectralProjGt`,
  `VonNeumannAlgebra.commute_spectralProjLe_of_commute`, `VonNeumannAlgebra.commute_spectralProjLe`,
  `VonNeumannAlgebra.spectralProjGt_mul_mul_spectralProjLe`,
  `VonNeumannAlgebra.spectralProjLe_mul_le`, `VonNeumannAlgebra.le_spectralProjGt_mul`,
  `VonNeumannAlgebra.trace_proj_mul_proj_le`, `VonNeumannAlgebra.trace_spectralProjGt_le`:
  Borel spectral projections $e_{[0, \lambda]}(x)$ and $e_{(\lambda, \infty)}(x)$ in `M`,
  spectral compression inequalities, and the tracial Chebyshev bound.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open TauCeti

namespace VonNeumannAlgebra

section SubspaceHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starProjection_congr_eq {U V : Submodule ℂ H}
    [hU : U.HasOrthogonalProjection] [hV : V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

/-- Subset $\{z \in \sigma_{\mathbb{C}}(a) : \mathrm{Re}\, z \in [0, \lambda]\}$ of the spectrum. -/
def spectralSetLe (a : H →L[ℂ] H) (lam : ℝ) : Set (spectrum ℂ a) :=
  {z : spectrum ℂ a | (z : ℂ).re ∈ Set.Icc 0 lam}

/-- The lower spectral set `spectralSetLe a lam` is measurable in `spectrum ℂ a`. -/
lemma measurableSet_spectralSetLe (a : H →L[ℂ] H) (lam : ℝ) :
    MeasurableSet (spectralSetLe a lam) :=
  (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_subtypeVal)).measurableSet
end SubspaceHelpers

/-! ### Section 1: Projection Lattice, Kaplansky Parallelogram, and Tracial Subadditivity -/

section ProjectionLattice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_coe_iff {M : VonNeumannAlgebra H} {p : M} :
    IsStarProjection (p : H →L[ℂ] H) ↔ IsStarProjection p :=
  ⟨fun ⟨hid, hsa⟩ ↦ ⟨Subtype.ext hid.eq, Subtype.ext hsa.star_eq⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg Subtype.val hid.eq, congrArg Subtype.val hsa.star_eq⟩⟩

/-- Any intersection of subspaces admitting orthogonal projections admits an orthogonal
projection. -/
lemma hasOrthogonalProjection_iInf {ι : Sort*} (U : ι → Submodule ℂ H)
    [∀ i, (U i).HasOrthogonalProjection] : (⨅ i, U i).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr ((by ext x; simp :
    ((⨅ i, U i : Submodule ℂ H) : Set H) = ⋂ i, (U i : Set H)) ▸
    isClosed_iInter fun i ↦ (U i).isClosed_of_hasOrthogonalProjection)

/-- The intersection of two subspaces admitting orthogonal projections admits an orthogonal
projection. -/
lemma hasOrthogonalProjection_inf (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] : (U ⊓ V).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.inf U V

private theorem starProjection_iInf_mem {ι : Sort*} {M : VonNeumannAlgebra H}
    (U : ι → Submodule ℂ H) [∀ i, (U i).HasOrthogonalProjection]
    (hM : ∀ i, (U i).starProjection ∈ M) :
    let _ := hasOrthogonalProjection_iInf U; (⨅ i, U i).starProjection ∈ M := by
  let _ := hasOrthogonalProjection_iInf U
  rw [← M.commutant_commutant, mem_commutant_iff]; intro y hy
  refine ((Submodule.isReducing_coe_iff_commute_starProjection (U := ⨅ i, U i) (A := y)).mp
    ?_).symm.eq
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  have hred : ∀ i, (U i).IsReducing y := fun i ↦
    (Submodule.isReducing_coe_iff_commute_starProjection (U := U i) (A := y)).mpr
      (mem_commutant_iff.mp hy _ (hM i))
  refine ⟨fun v hv ↦ Submodule.mem_comap.mpr ((@Submodule.mem_iInf ℂ H _ _ _ _ U (y v)).mpr fun i ↦
      Submodule.mem_comap.mp ((ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp
        (hred i)).1 ((@Submodule.mem_iInf ℂ H _ _ _ _ U v).mp hv i))),
    fun v hv ↦ Submodule.mem_comap.mpr ((@Submodule.mem_iInf ℂ H _ _ _ _ U (y.adjoint v)).mpr
      fun i ↦ Submodule.mem_comap.mp
        ((ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hred i)).2
          ((@Submodule.mem_iInf ℂ H _ _ _ _ U v).mp hv i)))⟩

private theorem starProjection_inf_mem {M : VonNeumannAlgebra H} (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hU : U.starProjection ∈ M) (hV : V.starProjection ∈ M) :
    let _ := hasOrthogonalProjection_inf U V; (U ⊓ V).starProjection ∈ M := by
  let _ := hasOrthogonalProjection_inf U V
  let F : Bool → Submodule ℂ H := fun b ↦ if b then U else V
  have _ : ∀ b, (F b).HasOrthogonalProjection := fun b ↦ by cases b <;> dsimp [F] <;> infer_instance
  let _ := hasOrthogonalProjection_iInf F; change (U ⊓ V).starProjection ∈ M
  rw [starProjection_congr_eq (by ext x; simp [F, Bool.forall_bool, and_comm] : U ⊓ V = ⨅ b, F b)]
  exact starProjection_iInf_mem F fun b ↦ by cases b <;> simpa [F]

private theorem starProjection_topologicalClosure_sup_mem {M : VonNeumannAlgebra H}
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hU : U.starProjection ∈ M) (hV : V.starProjection ∈ M) :
    (U ⊔ V).topologicalClosure.starProjection ∈ M := by
  let _ := hasOrthogonalProjection_inf Uᗮ Vᗮ
  rw [starProjection_congr_eq (by rw [← Submodule.orthogonal_orthogonal_eq_closure,
    ← Submodule.inf_orthogonal] : (U ⊔ V).topologicalClosure = (Uᗮ ⊓ Vᗮ)ᗮ),
    Submodule.starProjection_orthogonal']
  refine sub_mem (one_mem M) (starProjection_inf_mem Uᗮ Vᗮ ?_ ?_) <;>
    rw [Submodule.starProjection_orthogonal']
  · exact sub_mem (one_mem M) hU
  · exact sub_mem (one_mem M) hV

variable {M : VonNeumannAlgebra H}

/-- Meet projection $p \wedge q \in \mathcal{P}(M)$ onto $\overline{\mathrm{ran}\, p} \cap
\overline{\mathrm{ran}\, q}$ inside $M$. -/
noncomputable def projMeet (p q : M) : M :=
  let U := (p : H →L[ℂ] H).range.topologicalClosure
  let V := (q : H →L[ℂ] H).range.topologicalClosure; let _ := hasOrthogonalProjection_inf U V
  ⟨(U ⊓ V).starProjection, by
    exact starProjection_inf_mem U V
      (M.starProjection_topologicalClosure_range_mem p.property)
      (M.starProjection_topologicalClosure_range_mem q.property)⟩

/-- Definitional unfolding of `projMeet`. -/
lemma projMeet_def (p q : M) :
    let U := (p : H →L[ℂ] H).range.topologicalClosure
    let V := (q : H →L[ℂ] H).range.topologicalClosure; let _ := hasOrthogonalProjection_inf U V
    ((projMeet p q : M) : H →L[ℂ] H) = (U ⊓ V).starProjection := rfl

/-- Join projection $p \vee q \in \mathcal{P}(M)$ onto $\overline{\overline{\mathrm{ran}\, p} +
\overline{\mathrm{ran}\, q}}$ inside $M$. -/
noncomputable def projJoin (p q : M) : M :=
  ⟨((p : H →L[ℂ] H).range.topologicalClosure ⊔
      (q : H →L[ℂ] H).range.topologicalClosure).topologicalClosure.starProjection, by
    exact starProjection_topologicalClosure_sup_mem _ _
      (M.starProjection_topologicalClosure_range_mem p.property)
      (M.starProjection_topologicalClosure_range_mem q.property)⟩

/-- Definitional unfolding of `projJoin`. -/
lemma projJoin_def (p q : M) : ((projJoin p q : M) : H →L[ℂ] H) =
    ((p : H →L[ℂ] H).range.topologicalClosure ⊔
      (q : H →L[ℂ] H).range.topologicalClosure).topologicalClosure.starProjection := rfl

/-- Indexed infimum projection $\bigwedge_i q_i \in \mathcal{P}(M)$ onto
$\bigcap_i \overline{\mathrm{ran}\, q_i}$ inside $M$. -/
noncomputable def projInfFamily {ι : Type*} (q : ι → M) : M :=
  let _ := hasOrthogonalProjection_iInf (fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure)
  ⟨(⨅ i, (q i : H →L[ℂ] H).range.topologicalClosure).starProjection, by
    exact starProjection_iInf_mem _ fun i ↦
      M.starProjection_topologicalClosure_range_mem (q i).property⟩

/-- Definitional unfolding of `projInfFamily`. -/
lemma projInfFamily_def {ι : Type*} (q : ι → M) :
    let _ := hasOrthogonalProjection_iInf (fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure)
    ((projInfFamily q : M) : H →L[ℂ] H) =
      (⨅ i, (q i : H →L[ℂ] H).range.topologicalClosure).starProjection := rfl

/-- Indexed supremum projection $\bigvee_i q_i \in \mathcal{P}(M)$ onto
$\overline{\sum_i \overline{\mathrm{ran}\, q_i}}$ inside $M$. -/
noncomputable def projSupFamily {ι : Type*} (q : ι → M) : M :=
  ⟨(⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure.starProjection, by
    let U := fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure
    let _ := hasOrthogonalProjection_iInf (fun i ↦ (U i)ᗮ)
    rw [starProjection_congr_eq (by rw [← Submodule.orthogonal_orthogonal_eq_closure,
      ← Submodule.iInf_orthogonal] : (⨆ i, U i).topologicalClosure = (⨅ i, (U i)ᗮ)ᗮ),
      Submodule.starProjection_orthogonal']
    refine sub_mem (one_mem M) (starProjection_iInf_mem _ fun i ↦ ?_)
    rw [Submodule.starProjection_orthogonal']
    exact sub_mem (one_mem M) (M.starProjection_topologicalClosure_range_mem (q i).property)⟩

/-- Definitional unfolding of `projSupFamily`. -/
lemma projSupFamily_def {ι : Type*} (q : ι → M) : ((projSupFamily q : M) : H →L[ℂ] H) =
    (⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure.starProjection := rfl

/-- `projMeet p q` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_projMeet (p q : M) : IsStarProjection (projMeet p q) := by
  let _ := hasOrthogonalProjection_inf (p : H →L[ℂ] H).range.topologicalClosure
    (q : H →L[ℂ] H).range.topologicalClosure
  exact isStarProjection_coe_iff.mp isStarProjection_starProjection

/-- `projJoin p q` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_projJoin (p q : M) : IsStarProjection (projJoin p q) :=
  isStarProjection_coe_iff.mp isStarProjection_starProjection

/-- `projInfFamily q` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_projInfFamily {ι : Type*} (q : ι → M) :
    IsStarProjection (projInfFamily q) := by
  let _ := hasOrthogonalProjection_iInf (fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure)
  exact isStarProjection_coe_iff.mp isStarProjection_starProjection

/-- `projSupFamily q` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_projSupFamily {ι : Type*} (q : ι → M) :
    IsStarProjection (projSupFamily q) :=
  isStarProjection_coe_iff.mp isStarProjection_starProjection

/-- Lower bound $\bigwedge_i q_i \le_{\mathrm{proj}} q_j$ for $*$-projections in $M$. -/
theorem projLe_projInfFamily {ι : Type*} (q : ι → M) (hq : ∀ i, IsStarProjection (q i)) (j : ι) :
    StarProjection.ProjLe (projInfFamily q) (q j) := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  let U := fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure
  let _ := hasOrthogonalProjection_iInf U; have hqj := isStarProjection_coe_iff.mpr (hq j)
  obtain ⟨_, hqj_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqj
  have hproj := (Submodule.projLe_starProjection_iff (U := ⨅ i, U i)
    (V := (q j : H →L[ℂ] H).range)).mpr
    ((ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hqj.isIdempotentElem).submodule_topologicalClosure_eq ▸ iInf_le U j)
  rwa [StarProjection.projLe_iff, ← hqj_eq] at hproj

/-- De Morgan's law $1_M - \bigwedge_i q_i = \bigvee_i (1_M - q_i)$ for $*$-projections in $M$. -/
theorem one_sub_projInfFamily {ι : Type*} (q : ι → M) (hq : ∀ i, IsStarProjection (q i)) :
    1 - projInfFamily q = projSupFamily (fun i ↦ 1 - q i) := by
  apply Subtype.ext; let U := fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure
  let V := fun i ↦ ((1 - q i : M) : H →L[ℂ] H).range.topologicalClosure
  have hUV : ∀ i, V i = (U i)ᗮ := fun i ↦ by
    have hqi := isStarProjection_coe_iff.mpr (hq i)
    obtain ⟨_, hqi_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqi
    rw [show U i = (q i : H →L[ℂ] H).range from
          (ContinuousLinearMap.IsIdempotentElem.isClosed_range
            hqi.isIdempotentElem).submodule_topologicalClosure_eq,
      show V i = (1 - (q i : H →L[ℂ] H)).range from
          (ContinuousLinearMap.IsIdempotentElem.isClosed_range
            hqi.one_sub.isIdempotentElem).submodule_topologicalClosure_eq,
      ← Submodule.ker_starProjection (q i : H →L[ℂ] H).range, ← hqi_eq]
    exact (LinearMap.IsIdempotentElem.ker_eq_range
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hqi.isIdempotentElem)).symm
  let _ := hasOrthogonalProjection_iInf U; let _ := hasOrthogonalProjection_iInf (fun i ↦ (V i)ᗮ)
  have heq : (⨆ i, V i).topologicalClosure = (⨅ i, U i)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
    congr 1; apply iInf_congr; intro i; rw [hUV i, Submodule.orthogonal_orthogonal]
  change 1 - (⨅ i, U i).starProjection = (⨆ i, V i).topologicalClosure.starProjection
  rw [starProjection_congr_eq heq, Submodule.starProjection_orthogonal']

/-- For commuting $*$-projections $p, q \in \mathcal{P}(M)$, $p \wedge q = p q$. -/
theorem projMeet_eq_mul_of_commute {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hcomm : Commute p q) : projMeet p q = p * q := by
  apply Subtype.ext; have hp' := isStarProjection_coe_iff.mpr hp
  have hq' := isStarProjection_coe_iff.mpr hq
  have hcomm' : Commute (p : H →L[ℂ] H) (q : H →L[ℂ] H) := congrArg Subtype.val hcomm.eq
  have hpq' := hp'.mul hq' hcomm'
  obtain ⟨_, hpq_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hpq'
  let U := (p : H →L[ℂ] H).range.topologicalClosure
  let V := (q : H →L[ℂ] H).range.topologicalClosure; let _ := hasOrthogonalProjection_inf U V
  have hrange : U ⊓ V = ((p : H →L[ℂ] H) * (q : H →L[ℂ] H)).range := by
    dsimp [U, V]
    rw [(ContinuousLinearMap.IsIdempotentElem.isClosed_range
          hp'.isIdempotentElem).submodule_topologicalClosure_eq,
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range
          hq'.isIdempotentElem).submodule_topologicalClosure_eq]
    ext x; refine ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩; refine ⟨(p : H →L[ℂ] H) u, ?_⟩
      change ((p : H →L[ℂ] H) * (q : H →L[ℂ] H)) ((p : H →L[ℂ] H) u) = (p : H →L[ℂ] H) u
      have hv' : (q : H →L[ℂ] H) v = (p : H →L[ℂ] H) u := hv
      rw [hcomm'.eq, mul_apply_eq_comp, ← mul_apply_eq_comp (p : H →L[ℂ] H),
        hp'.isIdempotentElem.eq, ← hv', ← mul_apply_eq_comp, hq'.isIdempotentElem.eq]
    · subst hz; exact ⟨⟨(q : H →L[ℂ] H) z, rfl⟩, ⟨(p : H →L[ℂ] H) z, by
        change (q : H →L[ℂ] H) ((p : H →L[ℂ] H) z) = ((p : H →L[ℂ] H) * (q : H →L[ℂ] H)) z
        rw [← mul_apply_eq_comp, hcomm'.eq]⟩⟩
  change (U ⊓ V).starProjection = (p : H →L[ℂ] H) * (q : H →L[ℂ] H)
  rw [starProjection_congr_eq hrange, ← hpq_eq]

private lemma ker_orthogonal_mul_one_sub {U V : Submodule ℂ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] :
    let _ := hasOrthogonalProjection_inf U V
    ((1 - V.starProjection) * U.starProjection).kerᗮ.starProjection =
      U.starProjection - (U ⊓ V).starProjection := by
  let _ := hasOrthogonalProjection_inf U V
  let p := U.starProjection; let q := V.starProjection; let r := (U ⊓ V).starProjection
  have hUV : StarProjection.ProjLe r p := Submodule.projLe_starProjection_iff.mpr inf_le_left
  have hdiff := hUV.isStarProjection_sub isStarProjection_starProjection
    isStarProjection_starProjection
  obtain ⟨_, hdiff_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hdiff
  have hker_eq : ((1 - q) * p).ker = (p - r).ker := by
    ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, sub_eq_zero]
    refine ⟨fun hqp ↦ ?_, fun hpr ↦ hpr ▸
        (V.starProjection_eq_self_iff.mpr ((U ⊓ V).starProjection_apply_mem x).2).symm⟩
    have hrpx : r (p x) = p x := (U ⊓ V).starProjection_eq_self_iff.mpr
      ⟨U.starProjection_apply_mem x, V.starProjection_eq_self_iff.mp hqp.symm⟩
    rwa [← mul_apply_eq_comp, hUV.mul_eq, eq_comm] at hrpx
  have horth_range : (p - r).rangeᗮ = (p - r).ker := by
    rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
      hdiff.isSelfAdjoint.star_eq]
  rw [starProjection_congr_eq (by rw [hker_eq, ← horth_range, (p - r).range.orthogonal_orthogonal] :
    ((1 - q) * p).kerᗮ = (p - r).range), ← hdiff_eq]

private lemma range_closure_mul_one_sub {U V : Submodule ℂ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] :
    ((1 - V.starProjection) * U.starProjection).range.topologicalClosure.starProjection =
      (U ⊔ V).topologicalClosure.starProjection - V.starProjection := by
  let p := U.starProjection; let q := V.starProjection; let T := (1 - q) * p
  have hT_adj : ContinuousLinearMap.adjoint T = p * (1 - q) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul,
      (isStarProjection_starProjection (U := U)).isSelfAdjoint.star_eq,
      (isStarProjection_starProjection (U := V)).one_sub.isSelfAdjoint.star_eq]
  have hp_eq : p = 1 - Uᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', sub_sub_cancel]
  have hq_eq : 1 - q = Vᗮ.starProjection := (Submodule.starProjection_orthogonal' V).symm
  have hcl : T.range.topologicalClosure = ((1 - Uᗮ.starProjection) * Vᗮ.starProjection).kerᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, T.orthogonal_range, hT_adj, hp_eq, hq_eq]
  let _ := hasOrthogonalProjection_inf Uᗮ Vᗮ; let _ := hasOrthogonalProjection_inf Vᗮ Uᗮ
  have hs_eq : (U ⊔ V).topologicalClosure.starProjection = 1 - (Uᗮ ⊓ Vᗮ).starProjection := by
    rw [starProjection_congr_eq (by rw [← Submodule.orthogonal_orthogonal_eq_closure,
      ← Submodule.inf_orthogonal] : (U ⊔ V).topologicalClosure = (Uᗮ ⊓ Vᗮ)ᗮ),
      Submodule.starProjection_orthogonal']
  rw [starProjection_congr_eq hcl, ker_orthogonal_mul_one_sub (U := Vᗮ) (V := Uᗮ), hs_eq, ← hq_eq,
    starProjection_congr_eq (inf_comm Vᗮ Uᗮ)]; abel

/-- **Kaplansky's projection parallelogram equivalence:** $p \vee q - q \sim_M p - p \wedge q$
inside $M$ for all $*$-projections $p, q \in \mathcal{P}(M)$. -/
theorem murrayVonNeumannEquiv_projJoin_sub_projMeet {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    StarProjection.MurrayVonNeumannEquiv (projJoin p q - q) (p - projMeet p q) := by
  rw [StarProjection.murrayVonNeumannEquiv_iff]
  have hp' := isStarProjection_coe_iff.mpr hp; have hq' := isStarProjection_coe_iff.mpr hq
  let U := (p : H →L[ℂ] H).range.topologicalClosure
  let V := (q : H →L[ℂ] H).range.topologicalClosure
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp'
  obtain ⟨_, hq_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hq'
  have hpU : U.starProjection = (p : H →L[ℂ] H) := by
    rw [starProjection_congr_eq (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hp'.isIdempotentElem).submodule_topologicalClosure_eq, ← hp_eq]
  have hqV : V.starProjection = (q : H →L[ℂ] H) := by
    rw [starProjection_congr_eq (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hq'.isIdempotentElem).submodule_topologicalClosure_eq, ← hq_eq]
  let T : H →L[ℂ] H := (1 - (q : H →L[ℂ] H)) * (p : H →L[ℂ] H)
  have hT_eq : T = (1 - V.starProjection) * U.starProjection := by rw [hpU, hqV]
  let u : M := ⟨T.polarFactor, M.polarFactor_mem (mul_mem (sub_mem
      (one_mem M) q.property) p.property)⟩
  refine ⟨star u, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [star_star]
    change T.polarFactor * star T.polarFactor = (U ⊔ V).topologicalClosure.starProjection - q
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      T.polarFactor_comp_adjoint_polarFactor, hT_eq, range_closure_mul_one_sub, hqV]
  · rw [star_star]; let _ := hasOrthogonalProjection_inf U V
    change star T.polarFactor * T.polarFactor = p - (U ⊓ V).starProjection
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      T.adjoint_polarFactor_comp_polarFactor, hT_eq, ker_orthogonal_mul_one_sub, hpU]

/-- Tracial modularity $\tau(p \vee q) + \tau(p \wedge q) = \tau(p) + \tau(q)$. -/
theorem trace_projJoin_add_projMeet {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    τ (projJoin p q) + τ (projMeet p q) = τ p + τ q := by
  obtain ⟨v, hv1, hv2⟩ :=
    StarProjection.murrayVonNeumannEquiv_iff.mp (murrayVonNeumannEquiv_projJoin_sub_projMeet hp hq)
  linear_combination (by rw [← map_sub, ← hv1, hτ.map_mul_comm (star v) v, hv2, map_sub] :
    τ (projJoin p q) - τ q = τ p - τ (projMeet p q))

/-- Tracial subadditivity $\tau(p \vee q) \le \tau(p) + \tau(q)$. -/
theorem trace_projJoin_le_add {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : τ (projJoin p q) ≤ τ p + τ q :=
  (le_add_of_nonneg_right (map_nonneg τ (isStarProjection_projMeet p q).nonneg)).trans_eq
    (trace_projJoin_add_projMeet hτ hp hq)

/-- De Morgan trace identity $\tau(1_M - \bigwedge_{k=1}^m q_k) =
\tau(\bigvee_{k=1}^m (1_M - q_k))$. -/
theorem trace_one_sub_projInfFamily_eq (τ : M →ₚ[ℂ] ℂ) {m : ℕ} (q : Fin m → M)
    (hq : ∀ k, IsStarProjection (q k)) :
    τ (1 - projInfFamily q) = τ (projSupFamily (fun k ↦ 1 - q k)) := by
  rw [one_sub_projInfFamily q hq]

/-- Finite tracial subadditivity $\tau(1_M - \bigwedge_{k=1}^m q_k) \le \sum_{k=1}^m \tau(1_M -
q_k)$. -/
theorem trace_one_sub_projInfFamily_le_sum {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {m : ℕ}
    (q : Fin m → M) (hq : ∀ k, IsStarProjection (q k)) :
    τ (1 - projInfFamily q) ≤ ∑ k : Fin m, τ (1 - q k) := by
  rw [one_sub_projInfFamily q hq]
  suffices hsup : ∀ (n : ℕ) (r : Fin n → M), (∀ k, IsStarProjection (r k)) →
      τ (projSupFamily r) ≤ ∑ k : Fin n, τ (r k) from
    hsup m (fun k ↦ 1 - q k) fun k ↦ (hq k).one_sub
  intro n; induction n with
  | zero =>
    intro r _; have hzero : projSupFamily r = 0 := by
      apply Subtype.ext
      let S : Submodule ℂ H := ⨆ k : Fin 0, (r k : H →L[ℂ] H).range.topologicalClosure
      change S.topologicalClosure.starProjection = 0
      rw [starProjection_congr_eq (by simp [S] : S.topologicalClosure = ⊥),
        Submodule.starProjection_bot]
    rw [hzero, map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    intro r hr; let rInit : Fin n → M := fun k ↦ r k.castSucc
    have hjoin : projSupFamily r = projJoin (projSupFamily rInit) (r (Fin.last n)) := by
      apply Subtype.ext
      let W : Fin (n + 1) → Submodule ℂ H := fun k ↦ (r k : H →L[ℂ] H).range.topologicalClosure
      let A : Submodule ℂ H := ⨆ k : Fin n, W k.castSucc
      have hA_cl : A.topologicalClosure.starProjection.range.topologicalClosure =
          A.topologicalClosure := by
        rw [Submodule.range_starProjection]
        exact A.isClosed_topologicalClosure.submodule_topologicalClosure_eq
      have hsup_eq : (⨆ k : Fin (n + 1), W k).topologicalClosure =
          (A.topologicalClosure ⊔ W (Fin.last n)).topologicalClosure :=
        le_antisymm (Submodule.topologicalClosure_minimal _ (iSup_le fun k ↦ Fin.lastCases
            (le_sup_right.trans (Submodule.le_topologicalClosure _))
            (fun j ↦ (le_iSup (fun i : Fin n ↦ W i.castSucc) j).trans
              ((Submodule.le_topologicalClosure A).trans
                (le_sup_left.trans (Submodule.le_topologicalClosure _)))) k)
            (Submodule.isClosed_topologicalClosure _))
          (Submodule.topologicalClosure_minimal _
            (sup_le (Submodule.topologicalClosure_mono (iSup_le fun j ↦ le_iSup W j.castSucc))
              ((le_iSup W (Fin.last n)).trans (Submodule.le_topologicalClosure _)))
            (Submodule.isClosed_topologicalClosure _))
      rw [projSupFamily_def, projJoin_def, projSupFamily_def]
      exact starProjection_congr_eq (by dsimp [A, W, rInit] at hA_cl hsup_eq ⊢; rw [hA_cl, hsup_eq])
    rw [hjoin, Fin.sum_univ_castSucc]
    exact (trace_projJoin_le_add hτ (isStarProjection_projSupFamily rInit)
      (hr (Fin.last n))).trans (add_le_add_left (ih rInit fun k ↦ hr k.castSucc) _)
end ProjectionLattice

/-! ### Section 2: Borel Spectral Projections and Tracial Chebyshev Inequality -/

section SpectralProjections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma borelCalculus_indicator_nonneg (a : H →L[ℂ] H) [IsStarNormal a]
    {S : Set (spectrum ℂ a)} (hS : MeasurableSet S) {f : spectrum ℂ a → ℝ} (hf : Continuous f)
    (hnn : ∀ z ∈ S, 0 ≤ f z) :
    0 ≤ a.borelCalculus (BoundedBorelFunction.indicator S hS
      (BoundedBorelFunction.ofContinuousMap ⟨fun z ↦ (f z : ℂ),
        Complex.continuous_ofReal.comp hf⟩)) := by
  let g := BoundedBorelFunction.indicator S hS (BoundedBorelFunction.ofContinuousMap
    ⟨fun z ↦ ((Real.sqrt (f z) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hf)⟩)
  have heq : BoundedBorelFunction.indicator S hS (BoundedBorelFunction.ofContinuousMap
      ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp hf⟩) = star g * g := by
    ext z; by_cases hz : z ∈ S
    · simp [g, Set.indicator_of_mem hz, RCLike.star_def, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hnn z hz)]
    · simp [g, Set.indicator_of_notMem hz]
  rw [heq, map_mul, map_star]; exact star_mul_self_nonneg _

/-- For a positive bounded operator $a \ge 0$ on a Hilbert space $H$ and $\lambda \in \mathbb{R}$,
the Borel spectral projection $E = e_{[0,\lambda]}(a)$ satisfies
$E a E \le \lambda E$ and $\lambda (1 - E) \le (1 - E) a (1 - E)$. -/
theorem spectralPVM_proj_spectralSetLe_bounds (a : H →L[ℂ] H) (ha : 0 ≤ a) (lam : ℝ) :
    let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
    let E := a.spectralPVM.proj (spectralSetLe a lam) (measurableSet_spectralSetLe a lam)
    E * a * E ≤ (lam : ℂ) • E ∧ (lam : ℂ) • (1 - E) ≤ (1 - E) * a * (1 - E) := by
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.isSelfAdjoint.spectrumRestricts
  have hreal : ∀ z : spectrum ℂ a, ((z : ℂ).re : ℂ) = (z : ℂ) := fun z ↦ hsr.rightInvOn z.property
  have hnonneg : ∀ z : spectrum ℂ a, 0 ≤ (z : ℂ).re := fun z ↦ by
    rcases (hsr.algebraMap_image.symm ▸ z.property : (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a) with
      ⟨r, hr, hrz⟩
    exact (by rw [← hrz]; simp : (z : ℂ).re = r) ▸ spectrum_nonneg_of_nonneg ha hr
  let B := spectralSetLe a lam
  have hB : MeasurableSet B := measurableSet_spectralSetLe a lam
  let idSym := a.spectrumId
  let indB := BoundedBorelFunction.indicator B hB 1
  let indBc := BoundedBorelFunction.indicator Bᶜ hB.compl 1
  have hc1 : Continuous fun z : spectrum ℂ a ↦ lam - (z : ℂ).re := by fun_prop
  have hc2 : Continuous fun z : spectrum ℂ a ↦ (z : ℂ).re - lam := by fun_prop
  have hpos1 := borelCalculus_indicator_nonneg a hB hc1 fun z hz ↦ sub_nonneg.mpr hz.2
  have hpos2 := borelCalculus_indicator_nonneg a hB.compl hc2
    fun z hz ↦ sub_nonneg.mpr (le_of_not_gt fun hle ↦ hz ⟨hnonneg z, hle.le⟩)
  have heq1 : BoundedBorelFunction.indicator B hB (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ a ↦ ((lam - (z : ℂ).re : ℝ) : ℂ), Complex.continuous_ofReal.comp hc1⟩) =
      (lam : ℂ) • indB - indB * idSym * indB := by
    apply BoundedBorelFunction.ext; intro z; by_cases hz : z ∈ B
    · simp only [indB, idSym, sub_apply, smul_apply, mul_apply,
        BoundedBorelFunction.indicator_apply, Set.indicator_of_mem hz, one_apply,
        BoundedBorelFunction.ofContinuousMap_apply, ContinuousLinearMap.spectrumId_apply,
        smul_eq_mul, mul_one, one_mul]
      change ((lam - (z : ℂ).re : ℝ) : ℂ) = ↑lam - ↑z; rw [Complex.ofReal_sub, hreal z]
    · simp only [indB, sub_apply, smul_apply, mul_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_notMem hz, smul_zero, zero_mul, sub_zero]
  have heq2 : BoundedBorelFunction.indicator Bᶜ hB.compl (BoundedBorelFunction.ofContinuousMap
      ⟨fun z : spectrum ℂ a ↦ (((z : ℂ).re - lam : ℝ) : ℂ), Complex.continuous_ofReal.comp hc2⟩) =
      indBc * idSym * indBc - (lam : ℂ) • indBc := by
    apply BoundedBorelFunction.ext; intro z; by_cases hz : z ∈ Bᶜ
    · simp only [indBc, idSym, sub_apply, smul_apply, mul_apply,
        BoundedBorelFunction.indicator_apply, Set.indicator_of_mem hz, one_apply,
        BoundedBorelFunction.ofContinuousMap_apply, ContinuousLinearMap.spectrumId_apply,
        smul_eq_mul, mul_one, one_mul]
      change (((z : ℂ).re - lam : ℝ) : ℂ) = ↑z - ↑lam; rw [Complex.ofReal_sub, hreal z]
    · simp only [indBc, sub_apply, smul_apply, mul_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_notMem hz, smul_zero, zero_mul, sub_zero]
  rw [heq1, map_sub, map_smul, map_mul, map_mul, a.borelCalculus_indicator hB,
    a.borelCalculus_spectrumId] at hpos1
  rw [heq2, map_sub, map_smul, map_mul, map_mul, a.borelCalculus_indicator hB.compl,
    a.spectralPVM.proj_compl B hB, a.borelCalculus_spectrumId] at hpos2
  exact ⟨sub_nonneg.mp hpos1, sub_nonneg.mp hpos2⟩

private lemma spectral_clm_eq_one_of_le (a : H →L[ℂ] H) (ha : 0 ≤ a) {lam : ℝ}
    (hle : a ≤ (lam : ℂ) • (1 : H →L[ℂ] H)) :
    let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
    a.spectralPVM.proj (spectralSetLe a lam) (measurableSet_spectralSetLe a lam) = 1 := by
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.isSelfAdjoint.spectrumRestricts
  have hspec := (le_algebraMap_iff_spectrum_le (a := a) (r := lam)).mp
    (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hle)
  have huniv : spectralSetLe a lam = Set.univ := by
    ext z; simp only [spectralSetLe, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases (hsr.algebraMap_image.symm ▸ z.property : (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a) with
      ⟨r, hr, hrz⟩
    exact (by rw [← hrz]; simp : (z : ℂ).re = r) ▸ ⟨spectrum_nonneg_of_nonneg ha hr, hspec r hr⟩
  exact (a.spectralPVM.proj_congr huniv (measurableSet_spectralSetLe a lam)
    MeasurableSet.univ).trans a.spectralPVM.proj_univ

variable {M : VonNeumannAlgebra H}

/-- Borel spectral projection $e_{[0, \lambda]}(x) \in \mathcal{P}(M)$ of $x \in M_+$. -/
noncomputable def spectralProjLe (x : M) (hx : 0 ≤ x) (lam : ℝ) : M :=
  let a : H →L[ℂ] H := x
  let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.isStarNormal
  ⟨a.spectralPVM.proj (spectralSetLe a lam) (measurableSet_spectralSetLe a lam), by
    rw [← M.commutant_commutant, mem_commutant_iff]; intro y hy
    exact ((a.forall_commute_spectralPVM_proj_iff y).mpr (mem_commutant_iff.mp hy a x.property).symm
      (spectralSetLe a lam) (measurableSet_spectralSetLe a lam)).eq⟩

/-- Definitional unfolding of `spectralProjLe`. -/
lemma spectralProjLe_def (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    let a : H →L[ℂ] H := x
    let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.isStarNormal
    ((spectralProjLe x hx lam : M) : H →L[ℂ] H) =
      a.spectralPVM.proj (spectralSetLe a lam) (measurableSet_spectralSetLe a lam) := rfl

/-- Complementary Borel spectral projection $e_{(\lambda, \infty)}(x) \coloneqq 1_M -
e_{[0, \lambda]}(x) \in \mathcal{P}(M)$. -/
noncomputable def spectralProjGt (x : M) (hx : 0 ≤ x) (lam : ℝ) : M := 1 - spectralProjLe x hx lam

/-- Definitional unfolding of `spectralProjGt`. -/
lemma spectralProjGt_def (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    spectralProjGt x hx lam = 1 - spectralProjLe x hx lam := rfl

/-- `spectralProjLe x hx lam` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_spectralProjLe (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    IsStarProjection (spectralProjLe x hx lam) := by
  let a : H →L[ℂ] H := x
  let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.isStarNormal
  exact isStarProjection_coe_iff.mp
    (a.spectralPVM.isStarProjection_proj (spectralSetLe a lam) (measurableSet_spectralSetLe a lam))

/-- `spectralProjGt x hx lam` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_spectralProjGt (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    IsStarProjection (spectralProjGt x hx lam) := (isStarProjection_spectralProjLe x hx lam).one_sub

/-- Every operator $y \in M$ commuting with $x \in M_+$ commutes with $e_{[0, \lambda]}(x)$. -/
theorem commute_spectralProjLe_of_commute {x y : M} (hx : 0 ≤ x) (hxy : Commute y x) (lam : ℝ) :
    Commute y (spectralProjLe x hx lam) := by
  rw [commute_iff_eq]; apply Subtype.ext; let a : H →L[ℂ] H := x
  let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.isStarNormal
  exact ((a.forall_commute_spectralPVM_proj_iff (y : H →L[ℂ] H)).mpr
    (congrArg Subtype.val hxy.eq) (spectralSetLe a lam) (measurableSet_spectralSetLe a lam)).eq

/-- A positive operator $x \in M_+$ commutes with its spectral projection $e_{[0, \lambda]}(x)$. -/
theorem commute_spectralProjLe (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    Commute x (spectralProjLe x hx lam) := commute_spectralProjLe_of_commute hx (Commute.refl x) lam

/-- Cross-orthogonality $e_{(\lambda, \infty)}(x) x e_{[0, \lambda]}(x) = 0$. -/
theorem spectralProjGt_mul_mul_spectralProjLe (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    spectralProjGt x hx lam * x * spectralProjLe x hx lam = 0 := by
  rw [spectralProjGt_def, mul_assoc, (commute_spectralProjLe x hx lam).eq, ← mul_assoc, sub_mul,
    one_mul, (isStarProjection_spectralProjLe x hx lam).isIdempotentElem.eq, sub_self, zero_mul]

/-- Upper spectral truncation bound
$e_{[0, \lambda]}(x) x e_{[0, \lambda]}(x) \le \lambda e_{[0, \lambda]}(x)$. -/
theorem spectralProjLe_mul_le (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    spectralProjLe x hx lam * x * spectralProjLe x hx lam ≤ (lam : ℂ) • spectralProjLe x hx lam :=
  Subtype.coe_le_coe.mp (spectralPVM_proj_spectralSetLe_bounds (x : H →L[ℂ] H)
    (Subtype.coe_le_coe.mpr hx) lam).1

/-- Lower spectral truncation bound
$\lambda e_{(\lambda, \infty)}(x) \le e_{(\lambda, \infty)}(x) x e_{(\lambda, \infty)}(x)$. -/
theorem le_spectralProjGt_mul (x : M) (hx : 0 ≤ x) (lam : ℝ) :
    (lam : ℂ) • spectralProjGt x hx lam ≤ spectralProjGt x hx lam * x * spectralProjGt x hx lam :=
  Subtype.coe_le_coe.mp (spectralPVM_proj_spectralSetLe_bounds (x : H →L[ℂ] H)
    (Subtype.coe_le_coe.mpr hx) lam).2

/-- If $x \le \lambda 1_M$, then $e_{[0, \lambda]}(x) = 1_M$. -/
theorem spectralProjLe_eq_one_of_le {x : M} (hx : 0 ≤ x) {lam : ℝ}
    (hle : x ≤ (lam : ℂ) • (1 : M)) : spectralProjLe x hx lam = 1 :=
  Subtype.ext (spectral_clm_eq_one_of_le (x : H →L[ℂ] H) (Subtype.coe_le_coe.mpr hx)
    (Subtype.coe_le_coe.mpr hle))

/-- Under a tracial state $\tau$ on $M$, $\tau(p x p) \le \tau(x)$ for $p \in \mathcal{P}(M)$ and
$x \in M_+$. -/
theorem trace_proj_mul_proj_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p x : M}
    (hp : IsStarProjection p) (hx : 0 ≤ x) : τ (p * x * p) ≤ τ x := by
  let s : M := CFC.sqrt x; have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hs_mul : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have htr_eq : τ (p * x * p) = τ (star s * p * s) := by
    calc τ (p * x * p) = τ ((p * s) * (s * p)) := by rw [← hs_mul]; simp only [mul_assoc]
      _ = τ ((s * p) * (p * s)) := hτ.map_mul_comm (p * s) (s * p)
      _ = τ (star s * p * s) := by
          rw [hs_sa.star_eq, mul_assoc s p (p * s), ← mul_assoc p p s, hp.isIdempotentElem.eq,
            ← mul_assoc]
  exact htr_eq ▸ τ.monotone ((star_left_conjugate_le_conjugate (sub_nonneg.mp hp.one_sub.nonneg)
    s).trans_eq (by rw [mul_one, hs_sa.star_eq, hs_mul]))

/-- **Tracial Chebyshev inequality:** $\tau(e_{(\lambda, \infty)}(x)) \le \lambda^{-1} \tau(x)$ for
$x \in M_+$ and $\lambda > 0$. -/
theorem trace_spectralProjGt_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {x : M} (hx : 0 ≤ x)
    {lam : ℝ} (hlam : 0 < lam) : τ (spectralProjGt x hx lam) ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  let q := spectralProjGt x hx lam
  have hlow : (lam : ℂ) * τ q ≤ τ x := by
    calc (lam : ℂ) * τ q = τ ((lam : ℂ) • q) := by rw [map_smul, smul_eq_mul]
      _ ≤ τ (q * x * q) := τ.monotone (le_spectralProjGt_mul x hx lam)
      _ ≤ τ x := trace_proj_mul_proj_le hτ (isStarProjection_spectralProjGt x hx lam) hx
  have hmul := mul_le_mul_of_nonneg_left hlow (Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le))
  rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one,
    one_mul] at hmul
end SpectralProjections

end VonNeumannAlgebra
