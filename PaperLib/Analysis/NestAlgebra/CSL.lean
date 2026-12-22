module

public import PaperLib.Analysis.NestAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Commutative Subspace Lattices, Reflexivity, and Hopenwasser's Interpolation Theorem

This module develops the theory of invariant subspace lattices $\mathrm{Lat}(\mathcal{S})$,
reflexive operator algebras, commutative subspace lattices (CSLs), directed finite sub-CSL
exhaustions on arbitrary (not necessarily separable) Hilbert spaces, and Hopenwasser's
single-equation contraction interpolation theorem for finite CSLs.

Given a set $\mathcal{S} \subseteq B(H)$ of bounded operators, its invariant subspace lattice
`SubspaceLattice.latOp S` is automatically a subspace lattice (containing $0$ and $I$, complete,
and closed in the strong operator topology), forming an antitone Galois connection with
`NestAlgebra.nestAlgebra`. For a concrete von Neumann algebra $M$, an invariant subspace is
reducing, so $P \in \mathrm{Lat}(M)$ if and only if $P.\mathrm{proj} \in M'$. Moreover, every
invariant-subspace algebra `nestAlgebra L` is closed in the weak operator topology (WOT) and
reflexive (`NestAlgebra.IsReflexiveAlgebra`).

A **commutative subspace lattice** (`SubspaceLattice.IsCSL`) is a subspace lattice whose
orthogonal projections pairwise commute. Commuting orthogonal projections satisfy
$(P \wedge Q).\mathrm{proj} = P.\mathrm{proj}\, Q.\mathrm{proj}$,
$(P \vee Q).\mathrm{proj} = P.\mathrm{proj} + Q.\mathrm{proj} - P.\mathrm{proj}\, Q.\mathrm{proj}$,
and distributivity $P \wedge (Q \vee R) = (P \wedge Q) \vee (P \wedge R)$. Every finite subset
$F \subseteq \mathcal{L}$ of a CSL generates a finite sub-CSL `SubspaceLattice.finSubCSL F`,
yielding a directed exhaustion of $\mathcal{L}$ (and descending intersection of nest algebras)
with no separability assumption on $H$.

Finally, for any finite CSL $\mathcal{L}$ on a complex Hilbert space $H$ and vectors
$x, y \in H$, **Hopenwasser's single-equation interpolation theorem**
(`NestAlgebra.exists_contraction_apply_eq_of_isCSL_finite`) characterizes the existence of a
contraction $T \in \mathrm{Alg}(\mathcal{L})$ with $T x = y$ by the exact necessary and
sufficient condition $\|P^\perp y\| \le \|P^\perp x\|$ for all $P \in \mathcal{L}$, via the
finite Boolean atom decomposition, Birkhoff duality for finite distributive lattices,
Hahn--Banach flow existence on the atom preorder, and an explicit rank-one Schur-flow operator.

## Main declarations

- `SubspaceLattice.latOp`, `SubspaceLattice.mem_latOp_iff`,
  `SubspaceLattice.mem_latOp_iff_proj_orthogonal_mul_proj_eq_zero`,
  `SubspaceLattice.latOp_anti`, `SubspaceLattice.isSubspaceLattice_latOp`,
  `SubspaceLattice.mem_latOp_vonNeumannAlgebra_iff_proj_mem_commutant`: invariant subspace lattice
  API, automatic subspace-lattice structure, and von Neumann algebra commutant characterization.
- `NestAlgebra.subset_nestAlgebra_iff_subset_latOp`,
  `NestAlgebra.nestAlgebra_latOp_nestAlgebra`, `SubspaceLattice.latOp_nestAlgebra_latOp`,
  `NestAlgebra.IsReflexiveAlgebra`, `NestAlgebra.isReflexiveAlgebra_nestAlgebra`,
  `NestAlgebra.isWOTClosed_nestAlgebra`: Galois connection, reflexivity, and WOT-closedness.
- `SubspaceLattice.IsCSL`, `SubspaceLattice.isCSL_of_isNest`, `SubspaceLattice.isCSL_perpSet`,
  `ClosedSubmodule.proj_inf_of_commute`, `ClosedSubmodule.proj_sup_of_commute`,
  `ClosedSubmodule.inf_sup_left_of_commute`, `ClosedSubmodule.commute_proj_orthogonal`:
  commuting-projection calculus and commutative subspace lattices.
- `SubspaceLattice.finSubCSL`, `SubspaceLattice.subset_finSubCSL`,
  `SubspaceLattice.finSubCSL_subset`, `SubspaceLattice.finite_finSubCSL`,
  `SubspaceLattice.isCSL_finSubCSL`, `SubspaceLattice.finSubCSL_mono`,
  `SubspaceLattice.iUnion_finSubCSL`, `NestAlgebra.iInter_nestAlgebra_finSubCSL`:
  directed finite sub-CSL generation and exhaustion without separability.
- `NestAlgebra.exists_contraction_apply_eq_of_isCSL_finite`,
  `NestAlgebra.exists_contraction_adjoint_apply_eq_of_isCSL_finite`:
  Hopenwasser's single-equation contraction interpolation theorem and its adjoint dual for finite
  CSLs.
- `SubspaceLattice.isCSL_fin2Chain`, `SubspaceLattice.latOp_nestAlgebra_fin2Chain`,
  `NestAlgebra.exists_contraction_apply_eq_fin2Chain_witness`,
  `NestAlgebra.not_exists_contraction_apply_eq_fin2Chain_witness`:
  nontrivial positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

open Filter Topology InnerProductSpace SubspaceLattice NestAlgebra
open scoped InnerProductSpace BigOperators

/-! ### Commuting Orthogonal Projection Calculus -/

namespace ClosedSubmodule

section CommutingProjections

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {P Q R : ClosedSubmodule 𝕜 H}

/-- If `P.proj` commutes with `Q.proj`, then `Pᗮ.proj` also commutes with `Q.proj`. -/
theorem commute_proj_orthogonal (h : Commute P.proj Q.proj) : Commute Pᗮ.proj Q.proj := by
  rw [ClosedSubmodule.proj_orthogonal]
  exact (Commute.one_left Q.proj).sub_left h

/-- If `P.proj` commutes with `Q.proj`, then `(P ⊓ Q).proj = P.proj * Q.proj`. -/
theorem proj_inf_of_commute (h : Commute P.proj Q.proj) :
    (P ⊓ Q).proj = P.proj * Q.proj := by
  have hstar : IsStarProjection (P.proj * Q.proj) := by
    refine ⟨?_, by change star (_ * _) = _; rw [star_mul, P.star_proj, Q.star_proj, h.eq.symm]⟩
    change (P.proj * Q.proj) * (P.proj * Q.proj) = P.proj * Q.proj
    calc P.proj * Q.proj * (P.proj * Q.proj)
        = P.proj * (Q.proj * P.proj) * Q.proj := by simp only [mul_assoc]
      _ = P.proj * (P.proj * Q.proj) * Q.proj := by rw [h.eq.symm]
      _ = (P.proj * P.proj) * (Q.proj * Q.proj) := by simp only [mul_assoc]
      _ = P.proj * Q.proj := by rw [P.proj_idem, Q.proj_idem]
  have hrange : (P.proj * Q.proj).range = (P ⊓ Q).toSubmodule := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ClosedSubmodule.toSubmodule_inf,
      Submodule.mem_inf]
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨P.proj_apply_mem (Q.proj z), ?_⟩, fun ⟨hxP, hxQ⟩ ↦ ⟨x, ?_⟩⟩
    · change P.proj (Q.proj z) ∈ Q
      rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]
      exact Q.proj_apply_mem (P.proj z)
    · rw [mul_apply_eq_comp, (ClosedSubmodule.proj_apply_eq_self_iff Q).mpr hxQ,
        (ClosedSubmodule.proj_apply_eq_self_iff P).mpr hxP]
  have hof : ClosedSubmodule.ofStarProjection ⟨P.proj * Q.proj, hstar⟩ = P ⊓ Q :=
    ClosedSubmodule.toSubmodule_injective hrange
  rw [← hof, ClosedSubmodule.proj_ofStarProjection]

/-- If `P.proj` commutes with `Q.proj`, then
`(P ⊔ Q).proj = P.proj + Q.proj - P.proj * Q.proj`. -/
theorem proj_sup_of_commute (h : Commute P.proj Q.proj) :
    (P ⊔ Q).proj = P.proj + Q.proj - P.proj * Q.proj := by
  have hEq : P ⊔ Q = (Pᗮ ⊓ Qᗮ)ᗮ := by
    rw [← ClosedSubmodule.sup_orthogonal, ClosedSubmodule.orthogonal_orthogonal_eq,
      ClosedSubmodule.orthogonal_orthogonal_eq]
  rw [hEq, ClosedSubmodule.proj_orthogonal,
    proj_inf_of_commute (commute_proj_orthogonal (commute_proj_orthogonal h).symm).symm,
    ClosedSubmodule.proj_orthogonal, ClosedSubmodule.proj_orthogonal,
    mul_sub, mul_one, sub_mul, one_mul]; abel

/-- Pairwise commuting closed subspaces satisfy the left distributive law
`P ⊓ (Q ⊔ R) = (P ⊓ Q) ⊔ (P ⊓ R)`. -/
theorem inf_sup_left_of_commute (hPQ : Commute P.proj Q.proj) (hPR : Commute P.proj R.proj)
    (hQR : Commute Q.proj R.proj) : P ⊓ (Q ⊔ R) = (P ⊓ Q) ⊔ (P ⊓ R) := by
  apply ClosedSubmodule.proj_injective
  have hP_QR : Commute P.proj (Q ⊔ R).proj := by
    rw [proj_sup_of_commute hQR]; exact (hPQ.add_right hPR).sub_right (hPQ.mul_right hPR)
  have hPQ_PR : Commute (P ⊓ Q).proj (P ⊓ R).proj := by
    rw [proj_inf_of_commute hPQ, proj_inf_of_commute hPR]
    exact (Commute.refl P.proj |>.mul_right hPR).mul_left (hPQ.symm.mul_right hQR)
  rw [proj_inf_of_commute hP_QR, proj_sup_of_commute hQR, proj_sup_of_commute hPQ_PR,
    proj_inf_of_commute hPQ, proj_inf_of_commute hPR]
  have hmul : P.proj * Q.proj * (P.proj * R.proj) = P.proj * (Q.proj * R.proj) := by
    calc P.proj * Q.proj * (P.proj * R.proj)
        = P.proj * (Q.proj * P.proj) * R.proj := by simp only [mul_assoc]
      _ = P.proj * (P.proj * Q.proj) * R.proj := by rw [hPQ.eq.symm]
      _ = (P.proj * P.proj) * (Q.proj * R.proj) := by simp only [mul_assoc]
      _ = P.proj * (Q.proj * R.proj) := by rw [P.proj_idem]
  rw [hmul, mul_sub, mul_add]

/-- Pairwise commuting closed subspaces satisfy the right distributive law
`(Q ⊔ R) ⊓ P = (Q ⊓ P) ⊔ (R ⊓ P)`. -/
theorem sup_inf_right_of_commute (hPQ : Commute P.proj Q.proj) (hPR : Commute P.proj R.proj)
    (hQR : Commute Q.proj R.proj) : (Q ⊔ R) ⊓ P = (Q ⊓ P) ⊔ (R ⊓ P) := by
  simpa only [inf_comm] using inf_sup_left_of_commute hPQ hPR hQR

end CommutingProjections

end ClosedSubmodule

/-! ### Invariant Subspace Lattice `Lat S`, von Neumann Commutant, and Reflexivity -/

namespace SubspaceLattice

section LatPreHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {S S₁ S₂ : Set (H →L[𝕜] H)} {P : ClosedSubmodule 𝕜 H}

/-- The invariant subspace lattice $\mathrm{Lat}(\mathcal{S})$ of all closed subspaces left
invariant by every operator in `S`. -/
def latOp (S : Set (H →L[𝕜] H)) : Set (ClosedSubmodule 𝕜 H) :=
  {P : ClosedSubmodule 𝕜 H | ∀ T ∈ S, ∀ x ∈ P, T x ∈ P}

lemma latOp_def (S : Set (H →L[𝕜] H)) :
    latOp S = {P : ClosedSubmodule 𝕜 H | ∀ T ∈ S, ∀ x ∈ P, T x ∈ P} := rfl

@[simp, grind =] lemma mem_latOp_iff :
    P ∈ latOp S ↔ ∀ T ∈ S, ∀ x ∈ P, T x ∈ P := Iff.rfl

/-- Passing to a larger set of operators shrinks the invariant subspace lattice. -/
theorem latOp_anti (h : S₁ ⊆ S₂) : latOp S₂ ⊆ latOp S₁ :=
  fun _ hP T hT ↦ hP T (h hT)

/-- Galois closure property: `latOp (nestAlgebra (latOp S)) = latOp S`. -/
theorem latOp_nestAlgebra_latOp (S : Set (H →L[𝕜] H)) :
    latOp (nestAlgebra (latOp S) : Set (H →L[𝕜] H)) = latOp S :=
  Set.Subset.antisymm (latOp_anti fun _ hT _ hP x hx ↦ hP _ hT x hx)
    (fun _ hP _ hT x hx ↦ hT _ hP x hx)

end LatPreHilbert

section LatComplete

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {S : Set (H →L[𝕜] H)} {P : ClosedSubmodule 𝕜 H}

/-- Projection characterization of invariant subspaces: `P ∈ latOp S` iff
`Pᗮ.proj * T * P.proj = 0` for all `T ∈ S`. -/
theorem mem_latOp_iff_proj_orthogonal_mul_proj_eq_zero :
    P ∈ latOp S ↔ ∀ T ∈ S, Pᗮ.proj * T * P.proj = 0 := by
  refine ⟨fun hP T hT ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun hP T hT x hx ↦ ?_⟩
  · exact (ClosedSubmodule.proj_apply_eq_zero_iff Pᗮ).mpr
      (by rw [ClosedSubmodule.orthogonal_orthogonal_eq]; exact hP T hT _ (P.proj_apply_mem x))
  · have h0 := DFunLike.congr_fun (hP T hT) x
    simp only [mul_apply_eq_comp, (ClosedSubmodule.proj_apply_eq_self_iff P).mpr hx,
      zero_apply] at h0
    rwa [ClosedSubmodule.proj_apply_eq_zero_iff, ClosedSubmodule.orthogonal_orthogonal_eq] at h0

/-- For any set of bounded operators `S`, `latOp S` is a subspace lattice (contains `⊥` and `⊤`,
is complete under `sSup` and `sInf`, and has SOT-closed projection image). -/
theorem isSubspaceLattice_latOp (S : Set (H →L[𝕜] H)) : IsSubspaceLattice (latOp S) := by
  rw [isSubspaceLattice_iff_lattice_and_isClosed_toSOT]
  refine ⟨fun _ _ _ hx ↦ by rw [ClosedSubmodule.mem_bot] at hx; subst hx; simp,
    fun _ _ _ _ ↦ trivial, fun P hP Q hQ ↦ ⟨?_, fun T hT x hx ↦ ⟨hP T hT x hx.1, hQ T hT x hx.2⟩⟩,
    ?_⟩
  · intro T hT x hx
    have hmap : T '' ((P.toSubmodule ⊔ Q.toSubmodule : Submodule 𝕜 H) : Set H) ⊆
        ((P ⊔ Q : ClosedSubmodule 𝕜 H) : Set H) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      exact add_mem ((le_sup_left : P ≤ P ⊔ Q) (hP T hT p hp))
        ((le_sup_right : Q ≤ P ⊔ Q) (hQ T hT q hq))
    have hx' : x ∈ closure ((P.toSubmodule ⊔ Q.toSubmodule : Submodule 𝕜 H) : Set H) := hx
    exact closure_minimal hmap (P ⊔ Q).isClosed
      (image_closure_subset_closure_image T.continuous ⟨x, hx', rfl⟩)
  · rw [isClosed_iff_ultrafilter]
    intro A u hu hmem
    have hstar_set : ClosedSubmodule.toSOT '' latOp S ⊆
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
          {p : H →L[𝕜] H | IsStarProjection p} :=
      fun _ ⟨R, _, hR⟩ ↦ ⟨R.proj, ClosedSubmodule.isStarProjection_proj R, hR⟩
    rcases (isClosed_iff_ultrafilter.mp
        PointwiseConvergenceCLM.isClosed_image_toPointwiseConvergenceCLM_setOf_isStarProjection)
        A u hu (Filter.mem_of_superset hmem hstar_set) with ⟨p, hp, rfl⟩
    let P : ClosedSubmodule 𝕜 H := ClosedSubmodule.ofStarProjection ⟨p, hp⟩
    have hP_toSOT : P.toSOT =
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H p := by
      rw [ClosedSubmodule.toSOT_def, ClosedSubmodule.proj_ofStarProjection]
    rw [← hP_toSOT] at hu ⊢
    refine ⟨P, ?_, rfl⟩
    rw [mem_latOp_iff_proj_orthogonal_mul_proj_eq_zero]
    intro T hT; ext x
    have h1 : Tendsto (fun B : H →Lₚₜ[𝕜] H ↦ T (B x)) u (𝓝 (T (P.proj x))) :=
      T.continuous.tendsto (P.proj x) |>.comp
        (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hu x)
    have h2 : Tendsto (fun B : H →Lₚₜ[𝕜] H ↦ B (T (P.proj x))) u (𝓝 (P.proj (T (P.proj x)))) :=
      PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hu (T (P.proj x))
    have hdiff : Tendsto (fun B : H →Lₚₜ[𝕜] H ↦ B (T (B x)) - B (T (P.proj x))) u (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_
        (by simpa using (h1.sub_const (T (P.proj x))).norm))
      filter_upwards [hmem] with B ⟨R, _, hRB⟩
      subst hRB
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      change ‖R.proj (T (R.proj x)) - R.proj (T (P.proj x))‖ ≤ ‖T (R.proj x) - T (P.proj x)‖
      rw [← map_sub]
      exact R.norm_proj_apply_le _
    have hBTB : Tendsto (fun B : H →Lₚₜ[𝕜] H ↦ B (T (B x))) u (𝓝 (P.proj (T (P.proj x)))) := by
      simpa only [sub_add_cancel, zero_add] using hdiff.add h2
    have hev : (fun B : H →Lₚₜ[𝕜] H ↦ B (T (B x))) =ᶠ[u] (fun B ↦ T (B x)) := by
      filter_upwards [hmem] with B ⟨R, hRL, hRB⟩
      subst hRB
      exact (ClosedSubmodule.proj_apply_eq_self_iff R).mpr (hRL T hT _ (R.proj_apply_mem x))
    have heq : P.proj (T (P.proj x)) = T (P.proj x) :=
      tendsto_nhds_unique (hBTB.congr' hev) h1
    simp only [mul_apply_eq_comp, ClosedSubmodule.proj_orthogonal_apply, heq, sub_self, zero_apply]

end LatComplete

section VonNeumannLat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a concrete von Neumann algebra `M`, a closed subspace `P` is `M`-invariant if and only if
its orthogonal projection `P.proj` lies in the commutant `M.commutant`. -/
theorem mem_latOp_vonNeumannAlgebra_iff_proj_mem_commutant (M : VonNeumannAlgebra H)
    (P : ClosedSubmodule ℂ H) :
    P ∈ latOp (M : Set (H →L[ℂ] H)) ↔ P.proj ∈ M.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff, mem_latOp_iff_proj_orthogonal_mul_proj_eq_zero]
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · have h1 : P.proj * T * P.proj = T * P.proj := by
      have h0 := h T hT
      rw [ClosedSubmodule.proj_orthogonal, sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
      exact h0.symm
    have h2 : P.proj * star T * P.proj = star T * P.proj := by
      have h0 := h (star T) (star_mem hT)
      rw [ClosedSubmodule.proj_orthogonal, sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
      exact h0.symm
    have h2' := congrArg star h2
    simp only [star_mul, ClosedSubmodule.star_proj, star_star, mul_assoc] at h2'
    rw [← h1, mul_assoc, h2']
  · rw [mul_assoc, h T hT, ← mul_assoc,
      ClosedSubmodule.proj_orthogonal_mul_proj_eq_zero_of_le (le_refl P), zero_mul]

end VonNeumannLat

end SubspaceLattice

namespace NestAlgebra

section GaloisReflexivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {S : Set (H →L[𝕜] H)} {L : Set (ClosedSubmodule 𝕜 H)}

/-- Antitone Galois connection between `nestAlgebra` and `latOp`:
`S ⊆ nestAlgebra L ↔ L ⊆ latOp S`. -/
theorem subset_nestAlgebra_iff_subset_latOp :
    S ⊆ (nestAlgebra L : Set (H →L[𝕜] H)) ↔ L ⊆ latOp S :=
  ⟨fun h _ hP _ hT x hx ↦ h hT _ hP x hx, fun h _ hT _ hP x hx ↦ h hP _ hT x hx⟩

/-- Galois closure property: `nestAlgebra (latOp (nestAlgebra L)) = nestAlgebra L`. -/
theorem nestAlgebra_latOp_nestAlgebra (L : Set (ClosedSubmodule 𝕜 H)) :
    nestAlgebra (latOp (nestAlgebra L : Set (H →L[𝕜] H))) = nestAlgebra L :=
  le_antisymm (nestAlgebra_anti (subset_nestAlgebra_iff_subset_latOp.mp subset_rfl))
    fun _ hT _ hP x hx ↦ hP _ hT x hx

/-- A unital subalgebra `A` of `H →L[𝕜] H` is **reflexive** if `Alg(Lat(A)) = A`. -/
def IsReflexiveAlgebra (A : Subalgebra 𝕜 (H →L[𝕜] H)) : Prop :=
  (nestAlgebra (latOp (A : Set (H →L[𝕜] H))) : Set (H →L[𝕜] H)) = (A : Set (H →L[𝕜] H))

lemma isReflexiveAlgebra_def (A : Subalgebra 𝕜 (H →L[𝕜] H)) :
    IsReflexiveAlgebra A =
      ((nestAlgebra (latOp (A : Set (H →L[𝕜] H))) : Set (H →L[𝕜] H)) = (A : Set (H →L[𝕜] H))) := rfl

@[grind =] lemma isReflexiveAlgebra_iff {A : Subalgebra 𝕜 (H →L[𝕜] H)} :
    IsReflexiveAlgebra A ↔ nestAlgebra (latOp (A : Set (H →L[𝕜] H))) = A :=
  SetLike.coe_set_eq

/-- Every invariant-subspace / nest algebra `nestAlgebra L` is reflexive. -/
theorem isReflexiveAlgebra_nestAlgebra (L : Set (ClosedSubmodule 𝕜 H)) :
    IsReflexiveAlgebra (nestAlgebra L) :=
  isReflexiveAlgebra_iff.mpr (nestAlgebra_latOp_nestAlgebra L)

end GaloisReflexivity

section WOTClosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every invariant-subspace algebra `nestAlgebra L` is closed in the weak operator topology. -/
theorem isWOTClosed_nestAlgebra (L : Set (ClosedSubmodule ℂ H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (nestAlgebra L : Set (H →L[ℂ] H))) := by
  have hEq : ContinuousLinearMapWOT.ofCLM '' (nestAlgebra L : Set (H →L[ℂ] H)) =
      ⋂ P ∈ L, ⋂ x ∈ (P : Set H), ⋂ y ∈ (Pᗮ : Set H), {T : H →WOT[ℂ] H | ⟪y, T x⟫_ℂ = 0} := by
    ext A; simp only [Set.mem_image, SetLike.mem_coe, mem_nestAlgebra_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨T, hT, hTA⟩ P hP x hx y hy ↦ hTA ▸ (P.mem_orthogonal' y).mp hy (T x)
        (hT P hP x hx),
      fun h ↦ ⟨ContinuousLinearMapWOT.toCLM A, fun P hP x hx ↦ ?_,
        ContinuousLinearMapWOT.ofCLM_toCLM A⟩⟩
    rw [← ClosedSubmodule.orthogonal_orthogonal_eq P]
    exact (Pᗮ.mem_orthogonal (ContinuousLinearMapWOT.toCLM A x)).mpr fun y hy ↦ h P hP x hx y hy
  rw [hEq]
  exact isClosed_biInter fun _ _ ↦ isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
    isClosed_singleton.preimage (ContinuousLinearMapWOT.continuous_inner_apply continuous_id x y)

end WOTClosed

end NestAlgebra

/-! ### Commutative Subspace Lattices and Directed Finite Sub-CSL Exhaustion -/

namespace SubspaceLattice

section CSLCore

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {P Q : ClosedSubmodule 𝕜 H}

/-- A **commutative subspace lattice (CSL)** is a subspace lattice whose orthogonal projections
pairwise commute. -/
def IsCSL (L : Set (ClosedSubmodule 𝕜 H)) : Prop :=
  IsSubspaceLattice L ∧ ∀ P ∈ L, ∀ Q ∈ L, Commute P.proj Q.proj

lemma isCSL_def (L : Set (ClosedSubmodule 𝕜 H)) :
    IsCSL L = (IsSubspaceLattice L ∧ ∀ P ∈ L, ∀ Q ∈ L, Commute P.proj Q.proj) := rfl

@[grind =] lemma isCSL_iff :
    IsCSL L ↔ IsSubspaceLattice L ∧ ∀ P ∈ L, ∀ Q ∈ L, Commute P.proj Q.proj := Iff.rfl

lemma IsCSL.isSubspaceLattice (hL : IsCSL L) : IsSubspaceLattice L := hL.1

lemma IsCSL.commute (hL : IsCSL L) (hP : P ∈ L) (hQ : Q ∈ L) : Commute P.proj Q.proj :=
  hL.2 P hP Q hQ

/-- Every nest is a commutative subspace lattice. -/
theorem isCSL_of_isNest (hL : IsNest L) : IsCSL L :=
  ⟨hL.isSubspaceLattice, fun _ hP _ hQ ↦ (hL.total hP hQ).elim
    (fun hle ↦ (ClosedSubmodule.proj_mul_proj_eq_left_of_le hle).trans
      (ClosedSubmodule.proj_mul_proj_eq_right_of_le hle).symm)
    fun hle ↦ (ClosedSubmodule.proj_mul_proj_eq_right_of_le hle).trans
      (ClosedSubmodule.proj_mul_proj_eq_left_of_le hle).symm⟩

/-- The orthogonal dual `perpSet L` of a commutative subspace lattice is a CSL. -/
theorem isCSL_perpSet (hL : IsCSL L) : IsCSL (SubspaceLattice.perpSet L) := by
  refine ⟨hL.isSubspaceLattice.perpSet, fun P hP Q hQ ↦ ?_⟩
  have hcomm := hL.commute (mem_perpSet_iff.mp hP) (mem_perpSet_iff.mp hQ)
  simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using
    (ClosedSubmodule.commute_proj_orthogonal
      (ClosedSubmodule.commute_proj_orthogonal hcomm).symm).symm

end CSLCore

section FinSubCSLPreHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The finite sublattice generated by a finite set `F` of closed subspaces (together with `⊥`
and `⊤`), formed as all finite joins of finite meets of subsets of `F`. -/
noncomputable def finSubCSL (F : Finset (ClosedSubmodule 𝕜 H)) : Set (ClosedSubmodule 𝕜 H) :=
  {R | ∃ S : Finset (Finset (ClosedSubmodule 𝕜 H)),
    (∀ A ∈ S, A ⊆ F) ∧ R = S.sup fun A ↦ A.inf id}

lemma finSubCSL_def (F : Finset (ClosedSubmodule 𝕜 H)) :
    finSubCSL F = {R | ∃ S : Finset (Finset (ClosedSubmodule 𝕜 H)),
      (∀ A ∈ S, A ⊆ F) ∧ R = S.sup fun A ↦ A.inf id} := rfl

lemma mem_finSubCSL_iff {F : Finset (ClosedSubmodule 𝕜 H)} {R : ClosedSubmodule 𝕜 H} :
    R ∈ finSubCSL F ↔ ∃ S : Finset (Finset (ClosedSubmodule 𝕜 H)),
      (∀ A ∈ S, A ⊆ F) ∧ R = S.sup fun A ↦ A.inf id := Iff.rfl

/-- Every element of `F` lies in `finSubCSL F`. -/
theorem subset_finSubCSL (F : Finset (ClosedSubmodule 𝕜 H)) :
    (F : Set (ClosedSubmodule 𝕜 H)) ⊆ finSubCSL F := fun P hP ↦
  ⟨{{P}}, fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; simpa using hP, by simp⟩

/-- `finSubCSL F` is always finite. -/
theorem finite_finSubCSL (F : Finset (ClosedSubmodule 𝕜 H)) : (finSubCSL F).Finite := by
  refine (F.powerset.powerset.finite_toSet.image
    fun S : Finset (Finset (ClosedSubmodule 𝕜 H)) ↦ S.sup fun A ↦ A.inf id).subset ?_
  rintro R ⟨S, hS, rfl⟩
  exact ⟨S, Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun A hA ↦
    Finset.mem_powerset.mpr (hS A hA)), rfl⟩

/-- `finSubCSL` is monotone in the generating finite set `F`. -/
theorem finSubCSL_mono {F₁ F₂ : Finset (ClosedSubmodule 𝕜 H)} (h : F₁ ⊆ F₂) :
    finSubCSL F₁ ⊆ finSubCSL F₂ :=
  fun _ ⟨S, hS, hR⟩ ↦ ⟨S, fun A hA ↦ (hS A hA).trans h, hR⟩

end FinSubCSLPreHilbert

section FinSubCSL

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma finset_inf_mem_of_isSubspaceLattice {ι : Type*} {L : Set (ClosedSubmodule 𝕜 H)}
    (hL : IsSubspaceLattice L) {s : Finset ι} {f : ι → ClosedSubmodule 𝕜 H}
    (hf : ∀ a ∈ s, f a ∈ L) : s.inf f ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL.top_mem
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact hL.inf_mem (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sup_mem_of_isSubspaceLattice {ι : Type*} {L : Set (ClosedSubmodule 𝕜 H)}
    (hL : IsSubspaceLattice L) {S : Finset ι} {f : ι → ClosedSubmodule 𝕜 H}
    (hf : ∀ a ∈ S, f a ∈ L) : S.sup f ∈ L := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hL.bot_mem
  | insert a S _ ih =>
    rw [Finset.sup_insert]
    exact hL.sup_mem (hf a (Finset.mem_insert_self a S))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- If `(F : Set _) ⊆ L` for a subspace lattice `L`, then `finSubCSL F ⊆ L`. -/
theorem finSubCSL_subset {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsSubspaceLattice L)
    {F : Finset (ClosedSubmodule 𝕜 H)} (hF : (F : Set (ClosedSubmodule 𝕜 H)) ⊆ L) :
    finSubCSL F ⊆ L := by
  rintro R ⟨S, hS, rfl⟩
  exact finset_sup_mem_of_isSubspaceLattice hL fun A hA ↦
    finset_inf_mem_of_isSubspaceLattice hL fun P hP ↦ hF (hS A hA hP)

private lemma finset_sup_inf_left_of_isCSL {ι : Type*} {L : Set (ClosedSubmodule 𝕜 H)}
    (hL : IsCSL L) {P : ClosedSubmodule 𝕜 H} (hP : P ∈ L)
    {S : Finset ι} {f : ι → ClosedSubmodule 𝕜 H} (hf : ∀ a ∈ S, f a ∈ L) :
    P ⊓ S.sup f = S.sup fun a ↦ P ⊓ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S _ ih =>
    have hSM := finset_sup_mem_of_isSubspaceLattice hL.isSubspaceLattice
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have haM := hf a (Finset.mem_insert_self a S)
    rw [Finset.sup_insert, Finset.sup_insert, ClosedSubmodule.inf_sup_left_of_commute
      (hL.commute hP haM) (hL.commute hP hSM) (hL.commute haM hSM),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- For any finite subset `F` of a CSL `L`, `finSubCSL F` is a finite CSL. -/
theorem isCSL_finSubCSL {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsCSL L)
    {F : Finset (ClosedSubmodule 𝕜 H)} (hF : (F : Set (ClosedSubmodule 𝕜 H)) ⊆ L) :
    IsCSL (finSubCSL F) := by
  classical
  have hsub : finSubCSL F ⊆ L := finSubCSL_subset hL.isSubspaceLattice hF
  refine ⟨?_, fun P hP Q hQ ↦ hL.commute (hsub hP) (hsub hQ)⟩
  rw [isSubspaceLattice_iff_lattice_and_isClosed_toSOT]
  refine ⟨⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩,
    ⟨{∅}, fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact Finset.empty_subset F, by simp⟩,
    ?_, ((finite_finSubCSL F).image ClosedSubmodule.toSOT).isClosed⟩
  rintro P ⟨S₁, hS₁, rfl⟩ Q ⟨S₂, hS₂, rfl⟩
  refine ⟨⟨S₁ ∪ S₂, fun A hA ↦ (Finset.mem_union.mp hA).elim (hS₁ A) (hS₂ A), by
      rw [Finset.sup_union]⟩, ⟨(S₁ ×ˢ S₂).image fun p ↦ p.1 ∪ p.2, fun C hC ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.union_subset (hS₁ A (Finset.mem_product.mp hAB).1)
      (hS₂ B (Finset.mem_product.mp hAB).2)
  · have hmem₁ : ∀ A ∈ S₁, A.inf id ∈ L := fun A hA ↦
      finset_inf_mem_of_isSubspaceLattice hL.isSubspaceLattice fun X hX ↦ hF (hS₁ A hA hX)
    have hmem₂ : ∀ B ∈ S₂, B.inf id ∈ L := fun B hB ↦
      finset_inf_mem_of_isSubspaceLattice hL.isSubspaceLattice fun X hX ↦ hF (hS₂ B hB hX)
    have hS₂_mem := finset_sup_mem_of_isSubspaceLattice hL.isSubspaceLattice hmem₂
    have h1 : (S₁.sup fun A ↦ A.inf id) ⊓ (S₂.sup fun B ↦ B.inf id) =
        S₁.sup fun A ↦ A.inf id ⊓ S₂.sup fun B ↦ B.inf id := by
      rw [inf_comm, finset_sup_inf_left_of_isCSL hL hS₂_mem hmem₁]
      exact Finset.sup_congr rfl fun A _ ↦ inf_comm _ _
    have h2 : (S₁.sup fun A ↦ A.inf id ⊓ S₂.sup fun B ↦ B.inf id) =
        S₁.sup fun A ↦ S₂.sup fun B ↦ (A ∪ B).inf id :=
      Finset.sup_congr rfl fun A hA ↦ (finset_sup_inf_left_of_isCSL hL (hmem₁ A hA) hmem₂).trans
        (Finset.sup_congr rfl fun B _ ↦ (Finset.inf_union (f := id)).symm)
    rw [h1, h2, Finset.sup_image]
    let g : Finset (ClosedSubmodule 𝕜 H) × Finset (ClosedSubmodule 𝕜 H) → ClosedSubmodule 𝕜 H :=
      (fun C ↦ C.inf id) ∘ fun p ↦ p.1 ∪ p.2
    exact le_antisymm
      (Finset.sup_le fun A hA ↦ Finset.sup_le fun B hB ↦
        Finset.le_sup (s := S₁ ×ˢ S₂) (f := g) (b := (A, B)) (Finset.mem_product.mpr ⟨hA, hB⟩))
      (Finset.sup_le fun ⟨A, B⟩ hAB ↦
        (Finset.le_sup (f := fun B' ↦ (A ∪ B').inf id) (Finset.mem_product.mp hAB).2).trans
          (Finset.le_sup (f := fun A' ↦ S₂.sup fun B' ↦ (A' ∪ B').inf id)
            (Finset.mem_product.mp hAB).1))

/-- Directed exhaustion of any subspace lattice `L` by its finite sub-CSLs `finSubCSL F`
(without separability). -/
theorem iUnion_finSubCSL {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsSubspaceLattice L) :
    (⋃ (F : {F : Finset (ClosedSubmodule 𝕜 H) // (F : Set (ClosedSubmodule 𝕜 H)) ⊆ L}),
      finSubCSL F.val) = L :=
  Set.Subset.antisymm (Set.iUnion_subset fun F ↦ finSubCSL_subset hL F.property) fun P hP ↦
    Set.mem_iUnion.mpr ⟨⟨{P}, by simpa using hP⟩, subset_finSubCSL {P} (by simp)⟩

end FinSubCSL

end SubspaceLattice

namespace NestAlgebra

section FinSubCSLExhaustion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Any subspace lattice's invariant algebra is the directed intersection of the invariant algebras
of its finite sub-CSLs `finSubCSL F` (without separability). -/
theorem iInter_nestAlgebra_finSubCSL {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsSubspaceLattice L) :
    (⋂ (F : {F : Finset (ClosedSubmodule 𝕜 H) // (F : Set (ClosedSubmodule 𝕜 H)) ⊆ L}),
      (nestAlgebra (finSubCSL F.val) : Set (H →L[𝕜] H))) = (nestAlgebra L : Set (H →L[𝕜] H)) := by
  ext T; simp only [Set.mem_iInter, SetLike.mem_coe, mem_nestAlgebra_iff]
  exact ⟨fun h P hP x hx ↦ h ⟨{P}, by simpa using hP⟩ P (subset_finSubCSL {P} (by simp)) x hx,
    fun h F P hPF x hx ↦ h P (finSubCSL_subset hL F.property hPF) x hx⟩

end FinSubCSLExhaustion

/-! ### Hopenwasser's Single-Equation Interpolation Theorem for Finite CSLs -/

section HopenwasserFiniteCSL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def cslFactor (P : ClosedSubmodule ℂ H) (b : Bool) : H →L[ℂ] H :=
  if b then P.proj else Pᗮ.proj

private lemma isStarProjection_cslFactor (P : ClosedSubmodule ℂ H) (b : Bool) :
    IsStarProjection (cslFactor P b) := by
  cases b
  · exact ClosedSubmodule.isStarProjection_proj Pᗮ
  · exact ClosedSubmodule.isStarProjection_proj P

private lemma commute_cslFactor {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    {P Q : ClosedSubmodule ℂ H} (hP : P ∈ L) (hQ : Q ∈ L) (b₁ b₂ : Bool) :
    Commute (cslFactor P b₁) (cslFactor Q b₂) := by
  have h := hL.commute hP hQ
  cases b₁ <;> cases b₂ <;> simp only [cslFactor, ↓reduceIte]
  · exact (ClosedSubmodule.commute_proj_orthogonal
      (ClosedSubmodule.commute_proj_orthogonal h).symm).symm
  · exact ClosedSubmodule.commute_proj_orthogonal h
  · exact (ClosedSubmodule.commute_proj_orthogonal h.symm).symm
  · exact h

/-- Boolean atom projection associated to a sign assignment `σ : ClosedSubmodule ℂ H → Bool`
over a finite subset `s` of a CSL `L`. -/
private noncomputable def atomProd {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L)
    (σ : ClosedSubmodule ℂ H → Bool) : H →L[ℂ] H :=
  s.noncommProd (fun P ↦ cslFactor P (σ P))
    (fun P hP Q hQ _ ↦ commute_cslFactor hL (hs hP) (hs hQ) (σ P) (σ Q))

private lemma noncommProd_commute_right {α M : Type*} [Monoid M] {s : Finset α}
    {f : α → M} (hcomm : Set.Pairwise (s : Set α) fun a b ↦ Commute (f a) (f b))
    {x : M} (hx : ∀ a ∈ s, Commute (f a) x) :
    Commute (s.noncommProd f hcomm) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha]
    exact (hx a (Finset.mem_insert_self a s)).mul_left
      (ih (fun _ hb _ hc hbc ↦
          hcomm (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem hc) hbc)
        (fun b hb ↦ hx b (Finset.mem_insert_of_mem hb)))

private lemma isStarProjection_noncommProd {α : Type*} {s : Finset α}
    {f : α → H →L[ℂ] H} (hcomm : Set.Pairwise (s : Set α) fun a b ↦ Commute (f a) (f b))
    (hproj : ∀ a ∈ s, IsStarProjection (f a)) :
    IsStarProjection (s.noncommProd f hcomm) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha]
    have hcomm' : Set.Pairwise (s : Set α) fun b c ↦ Commute (f b) (f c) :=
      fun _ hb _ hc hbc ↦ hcomm (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem hc) hbc
    have hproj_s := ih hcomm' fun b hb ↦ hproj b (Finset.mem_insert_of_mem hb)
    have hproj_a := hproj a (Finset.mem_insert_self a s)
    have hca : Commute (f a) (s.noncommProd f hcomm') :=
      (noncommProd_commute_right hcomm' fun b hb ↦
        hcomm (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self a s) (fun h ↦ ha (h ▸ hb))).symm
    refine ⟨?_, by change star (_ * _) = _; rw [star_mul, hproj_a.isSelfAdjoint.star_eq,
      hproj_s.isSelfAdjoint.star_eq, hca.eq.symm]⟩
    change (f a * s.noncommProd f hcomm') * (f a * s.noncommProd f hcomm') = _
    calc f a * s.noncommProd f hcomm' * (f a * s.noncommProd f hcomm')
        = f a * (s.noncommProd f hcomm' * f a) * s.noncommProd f hcomm' := by simp only [mul_assoc]
      _ = f a * (f a * s.noncommProd f hcomm') * s.noncommProd f hcomm' := by rw [hca.eq.symm]
      _ = (f a * f a) * (s.noncommProd f hcomm' * s.noncommProd f hcomm') := by
            simp only [mul_assoc]
      _ = f a * s.noncommProd f hcomm' := by
            rw [hproj_a.isIdempotentElem.eq, hproj_s.isIdempotentElem.eq]

private lemma isStarProjection_atomProd {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L)
    (σ : ClosedSubmodule ℂ H → Bool) : IsStarProjection (atomProd hL s hs σ) :=
  isStarProjection_noncommProd _ fun P _ ↦ isStarProjection_cslFactor P (σ P)

private lemma atomProd_insert {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    [DecidableEq (ClosedSubmodule ℂ H)] {P : ClosedSubmodule ℂ H}
    {s : Finset (ClosedSubmodule ℂ H)}
    (hs : ((insert P s : Finset (ClosedSubmodule ℂ H)) : Set _) ⊆ L) (hPs : P ∉ s)
    (σ : ClosedSubmodule ℂ H → Bool) :
    atomProd hL (insert P s) hs σ = cslFactor P (σ P) * atomProd hL s
      (fun _ hQ ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hQ))) σ := by
  have hcomm : Set.Pairwise ((insert P s : Finset (ClosedSubmodule ℂ H)) : Set _)
      fun A B ↦ Commute (cslFactor A (σ A)) (cslFactor B (σ B)) :=
    fun A hA B hB _ ↦ commute_cslFactor hL (hs hA) (hs hB) (σ A) (σ B)
  change (insert P s).noncommProd (fun Q ↦ cslFactor Q (σ Q)) hcomm = _
  rw [Finset.noncommProd_insert_of_notMem s P _ hcomm hPs]; rfl

private lemma atomProd_eq_cslFactor_mul_erase {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L)
    (σ : ClosedSubmodule ℂ H → Bool) {P : ClosedSubmodule ℂ H} (hP : P ∈ s) :
    ∃ R : H →L[ℂ] H, atomProd hL s hs σ = cslFactor P (σ P) * R := by
  classical
  let t : Finset (ClosedSubmodule ℂ H) := s.erase P
  have hcomm : Set.Pairwise ((insert P t : Finset (ClosedSubmodule ℂ H)) : Set _)
      fun A B ↦ Commute (cslFactor A (σ A)) (cslFactor B (σ B)) := by
    rw [Finset.insert_erase hP]
    exact fun A hA B hB _ ↦ commute_cslFactor hL (hs hA) (hs hB) (σ A) (σ B)
  have hprod : atomProd hL s hs σ = (insert P t).noncommProd (fun Q ↦ cslFactor Q (σ Q)) hcomm :=
    Finset.noncommProd_congr (Finset.insert_erase hP).symm (fun _ _ ↦ rfl) _
  rw [hprod, Finset.noncommProd_insert_of_notMem t P _ hcomm (Finset.notMem_erase P s)]
  exact ⟨_, rfl⟩

private lemma cslFactor_mul_atomProd_of_eq {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L)
    (σ : ClosedSubmodule ℂ H → Bool) {P : ClosedSubmodule ℂ H} (hP : P ∈ s) :
    cslFactor P (σ P) * atomProd hL s hs σ = atomProd hL s hs σ := by
  obtain ⟨R, hR⟩ := atomProd_eq_cslFactor_mul_erase hL s hs σ hP
  rw [hR, ← mul_assoc, (isStarProjection_cslFactor P (σ P)).isIdempotentElem.eq]

private lemma cslFactor_mul_atomProd_of_ne {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L)
    (σ : ClosedSubmodule ℂ H → Bool) {P : ClosedSubmodule ℂ H} (hP : P ∈ s)
    {b : Bool} (hb : b ≠ σ P) :
    cslFactor P b * atomProd hL s hs σ = 0 := by
  obtain ⟨R, hR⟩ := atomProd_eq_cslFactor_mul_erase hL s hs σ hP
  have hzero : cslFactor P b * cslFactor P (σ P) = 0 := by
    cases b <;> cases hσ : σ P
    · exact absurd hσ.symm hb
    · simpa [cslFactor] using ClosedSubmodule.proj_orthogonal_mul_proj_eq_zero_of_le (le_refl P)
    · simpa [cslFactor] using ClosedSubmodule.proj_mul_proj_orthogonal_eq_zero_of_le (le_refl P)
    · exact absurd hσ.symm hb
  rw [hR, ← mul_assoc, hzero, zero_mul]

private lemma atomProd_mul_atomProd_of_ne {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L)
    {σ τ : ClosedSubmodule ℂ H → Bool} (hne : ∃ P ∈ s, σ P ≠ τ P) :
    atomProd hL s hs σ * atomProd hL s hs τ = 0 := by
  obtain ⟨P, hP, hp⟩ := hne
  have hcomm : Commute (atomProd hL s hs σ) (cslFactor P (σ P)) :=
    noncommProd_commute_right _ fun Q hQ ↦ commute_cslFactor hL (hs hQ) (hs hP) (σ Q) (σ P)
  have h1 : atomProd hL s hs σ * cslFactor P (σ P) = atomProd hL s hs σ := by
    rw [hcomm.eq, cslFactor_mul_atomProd_of_eq hL s hs σ hP]
  rw [← h1, mul_assoc, cslFactor_mul_atomProd_of_ne hL s hs τ hP hp, mul_zero]

/-- Indicator assignment `P ↦ P ∈ (T : Set _)` for a subset `T ⊆ s`. -/
private noncomputable def atomOfSubset {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    (T : Finset (ClosedSubmodule ℂ H)) : H →L[ℂ] H :=
  atomProd hL FL hFL (fun P ↦ @decide (P ∈ (T : Set _)) (Classical.propDecidable _))

private lemma proj_mul_atomOfSubset_eq_self {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    {P : ClosedSubmodule ℂ H} (hP : P ∈ FL) {T : Finset (ClosedSubmodule ℂ H)} (hPT : P ∈ T) :
    P.proj * atomOfSubset hL FL hFL T = atomOfSubset hL FL hFL T := by
  simpa only [atomOfSubset, cslFactor, Finset.mem_coe, hPT, decide_true, ↓reduceIte] using
    cslFactor_mul_atomProd_of_eq hL FL hFL
      (fun Q ↦ @decide (Q ∈ (T : Set _)) (Classical.propDecidable _)) hP

private lemma proj_mul_atomOfSubset_eq_zero {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    {P : ClosedSubmodule ℂ H} (hP : P ∈ FL) {T : Finset (ClosedSubmodule ℂ H)} (hPT : P ∉ T) :
    P.proj * atomOfSubset hL FL hFL T = 0 := by
  simpa only [atomOfSubset, cslFactor, ↓reduceIte] using
    cslFactor_mul_atomProd_of_ne hL FL hFL
      (fun Q ↦ @decide (Q ∈ (T : Set _)) (Classical.propDecidable _)) hP (b := true) (by simp [hPT])

private lemma proj_orthogonal_mul_atomOfSubset_eq_self {L : Set (ClosedSubmodule ℂ H)}
    (hL : IsCSL L) (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    {P : ClosedSubmodule ℂ H} (hP : P ∈ FL) {T : Finset (ClosedSubmodule ℂ H)} (hPT : P ∉ T) :
    Pᗮ.proj * atomOfSubset hL FL hFL T = atomOfSubset hL FL hFL T := by
  simpa only [atomOfSubset, cslFactor, Finset.mem_coe, hPT, decide_false, Bool.false_eq_true,
    ↓reduceIte] using cslFactor_mul_atomProd_of_eq hL FL hFL
      (fun Q ↦ @decide (Q ∈ (T : Set _)) (Classical.propDecidable _)) hP

private lemma proj_orthogonal_mul_atomOfSubset_eq_zero {L : Set (ClosedSubmodule ℂ H)}
    (hL : IsCSL L) (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    {P : ClosedSubmodule ℂ H} (hP : P ∈ FL) {T : Finset (ClosedSubmodule ℂ H)} (hPT : P ∈ T) :
    Pᗮ.proj * atomOfSubset hL FL hFL T = 0 := by
  simpa only [atomOfSubset, cslFactor, Bool.false_eq_true, ↓reduceIte] using
    cslFactor_mul_atomProd_of_ne hL FL hFL
      (fun Q ↦ @decide (Q ∈ (T : Set _)) (Classical.propDecidable _)) hP (b := false)
      (by simp [hPT])

private lemma sum_atomOfSubset_eq_one {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (s : Finset (ClosedSubmodule ℂ H)) (hs : (s : Set _) ⊆ L) :
    ∑ T ∈ s.powerset, atomOfSubset hL s hs T = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atomOfSubset, atomProd]
  | insert P s hPs ih =>
    have hs' : (s : Set _) ⊆ L := fun _ hQ ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hQ))
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hdisj : ∀ T ∈ s.powerset, atomOfSubset hL (insert P s) hs T =
          Pᗮ.proj * atomOfSubset hL s hs' T := fun T hT ↦ by
        have hPT : P ∉ T := fun h ↦ hPs (Finset.mem_powerset.mp hT h)
        rw [atomOfSubset, atomOfSubset, atomProd_insert hL hs hPs]
        simp only [cslFactor, Finset.mem_coe, hPT, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hins : ∀ T ∈ s.powerset, atomOfSubset hL (insert P s) hs (insert P T) =
          P.proj * atomOfSubset hL s hs' T := fun T _ ↦ by
        rw [atomOfSubset, atomOfSubset, atomProd_insert hL hs hPs]
        simp only [cslFactor, Finset.mem_coe, Finset.mem_insert_self, decide_true, ↓reduceIte]
        congr 1; exact Finset.noncommProd_congr rfl
          (fun Q hQ ↦ by simp [show Q ≠ P from fun h ↦ hPs (h ▸ hQ)]) _
      rw [Finset.sum_congr rfl hdisj, Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
            simpa [Finset.erase_insert (fun h ↦ hPs (Finset.mem_powerset.mp hT₁ h)),
              Finset.erase_insert (fun h ↦ hPs (Finset.mem_powerset.mp hT₂ h))] using
              congrArg (fun U ↦ U.erase P) heq),
        Finset.sum_congr rfl hins, ← Finset.mul_sum, ← Finset.mul_sum, ih hs', mul_one, mul_one,
        ClosedSubmodule.proj_orthogonal, sub_add_cancel]
    · rw [Finset.disjoint_left]; rintro U hU hU'
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hU'
      exact hPs (Finset.mem_powerset.mp hU (Finset.mem_insert_self P T))

private lemma proj_orthogonal_eq_sum_atomOfSubset {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    [DecidableEq (ClosedSubmodule ℂ H)]
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    {P : ClosedSubmodule ℂ H} (hP : P ∈ FL) :
    Pᗮ.proj = ∑ T ∈ FL.powerset.filter (fun T ↦ P ∉ T), atomOfSubset hL FL hFL T := by
  have h1 : Pᗮ.proj = Pᗮ.proj * ∑ T ∈ FL.powerset, atomOfSubset hL FL hFL T := by
    rw [sum_atomOfSubset_eq_one hL FL hFL, mul_one]
  rw [h1, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hPT : P ∈ T
  · simp only [hPT, not_true_eq_false, ↓reduceIte]
    exact proj_orthogonal_mul_atomOfSubset_eq_zero hL FL hFL hP hPT
  · simp only [hPT, not_false_eq_true, ↓reduceIte]
    exact proj_orthogonal_mul_atomOfSubset_eq_self hL FL hFL hP hPT

omit [CompleteSpace H] in
private lemma norm_sum_sq_of_orthogonal_finset {ι : Type*} (s : Finset ι) {u : ι → H}
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have h : ⟪∑ i ∈ s, u i, ∑ j ∈ s, u j⟫_ℂ = ∑ i ∈ s, ⟪u i, u i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
      (fun hni ↦ absurd hi hni)]
  simpa only [inner_self_eq_norm_sq, map_sum] using congrArg RCLike.re h

private lemma isStarProjection_atomOfSubset {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    (T : Finset (ClosedSubmodule ℂ H)) : IsStarProjection (atomOfSubset hL FL hFL T) :=
  isStarProjection_atomProd hL FL hFL _

private lemma inner_atomOfSubset_of_ne {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) ⊆ L)
    {T₁ T₂ : Finset (ClosedSubmodule ℂ H)} (hT₁ : T₁ ∈ FL.powerset) (hT₂ : T₂ ∈ FL.powerset)
    (hne : T₁ ≠ T₂) (x y : H) :
    ⟪atomOfSubset hL FL hFL T₁ x, atomOfSubset hL FL hFL T₂ y⟫_ℂ = 0 := by
  classical
  have hex : ∃ P ∈ FL, @decide (P ∈ (T₁ : Set _)) (Classical.propDecidable _) ≠
      @decide (P ∈ (T₂ : Set _)) (Classical.propDecidable _) := by
    by_contra hall; push Not at hall; apply hne; ext P
    by_cases hP : P ∈ FL
    · simpa using hall P hP
    · exact iff_of_false (fun h ↦ hP (Finset.mem_powerset.mp hT₁ h))
        (fun h ↦ hP (Finset.mem_powerset.mp hT₂ h))
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (isStarProjection_atomOfSubset hL FL hFL T₁).isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
    atomOfSubset, atomOfSubset, atomProd_mul_atomProd_of_ne hL FL hFL hex, zero_apply,
    inner_zero_right]

/-! #### Finite Preorder Flow Existence via Geometric Hahn–Banach -/

/-- Layer-cake dominance: if `∑ i ∈ U, b i ≤ ∑ i ∈ U, a i` for every upper set `U` of `(ι, le)`,
then `∑ i, g i * b i ≤ ∑ i, g i * a i` for every nonnegative `le`-monotone `g : ι → ℝ`. -/
private lemma sum_mul_le_of_upperSet_le {ι : Type*} [Fintype ι]
    (le : ι → ι → Prop) {a b g : ι → ℝ}
    (hupper : ∀ U : Finset ι, (∀ i ∈ U, ∀ j, le i j → j ∈ U) →
      ∑ i ∈ U, b i ≤ ∑ i ∈ U, a i)
    (hg0 : ∀ i, 0 ≤ g i) (hgmono : ∀ i j, le i j → g i ≤ g j) :
    ∑ i, g i * b i ≤ ∑ i, g i * a i := by
  classical
  have hlayer : ∀ (n : ℕ) (g : ι → ℝ), (∀ i, 0 ≤ g i) → (∀ i j, le i j → g i ≤ g j) →
      (Finset.univ.filter fun i ↦ 0 < g i).card ≤ n →
      ∑ i, g i * b i ≤ ∑ i, g i * a i := by
    intro n
    induction n with
    | zero =>
      intro g hg0 _ hcard
      have hg_zero : ∀ i, g i = 0 := fun i ↦ by
        by_contra hne
        exact Nat.not_lt.mpr hcard (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, lt_of_le_of_ne (hg0 i) (Ne.symm hne)⟩⟩)
      simp [hg_zero]
    | succ m ih =>
      intro g hg0 hgmono hcard
      set S : Finset ι := Finset.univ.filter fun i ↦ 0 < g i
      by_cases hS : S.Nonempty
      · obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image g hS
        set t : ℝ := g i₀
        have ht_pos : 0 < t := (Finset.mem_filter.mp hi₀S).2
        have hS_upper : ∀ i ∈ S, ∀ j, le i j → j ∈ S := fun i hi j hij ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (hgmono i j hij)⟩
        let g' : ι → ℝ := fun i ↦ if i ∈ S then g i - t else 0
        have hg'0 : ∀ i, 0 ≤ g' i := fun i ↦ by
          by_cases hi : i ∈ S
          · simp only [g', hi, ↓reduceIte, sub_nonneg]; exact hi₀min i hi
          · simp [g', hi]
        have hg'mono : ∀ i j, le i j → g' i ≤ g' j := fun i j hij ↦ by
          by_cases hi : i ∈ S
          · simp only [g', hi, hS_upper i hi j hij, ↓reduceIte]; linarith [hgmono i j hij]
          · simp only [g', hi, ↓reduceIte]; exact hg'0 j
        have hcard' : (Finset.univ.filter fun i ↦ 0 < g' i).card ≤ m := by
          have hss : (Finset.univ.filter fun i ↦ 0 < g' i) ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
            · have hpos := (Finset.mem_filter.mp hi).2
              by_contra hni; simp [g', hni] at hpos
            · have hpos := (Finset.mem_filter.mp (heq.symm ▸ hi₀S)).2
              simp [g', hi₀S, t] at hpos
          have hlt := Finset.card_lt_card hss; omega
        have hdecomp : ∀ (w : ι → ℝ), ∑ i, g i * w i = ∑ i, g' i * w i + t * ∑ i ∈ S, w i :=
          fun w ↦ by
            have hpt : ∀ i, g i * w i = g' i * w i + if i ∈ S then t * w i else 0 := fun i ↦ by
              by_cases hi : i ∈ S
              · simp only [g', hi, ↓reduceIte]; ring
              · have hgi : g i = 0 := le_antisymm
                  (not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hg0 i)
                simp [g', hi, hgi]
            rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib,
              Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        rw [hdecomp b, hdecomp a]
        exact add_le_add (ih g' hg'0 hg'mono hcard')
          (mul_le_mul_of_nonneg_left (hupper S hS_upper) ht_pos.le)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hg_zero : ∀ i, g i = 0 := fun i ↦ le_antisymm
          (not_lt.mp fun hpos ↦ by
            have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
            rw [hS] at hmem; exact Finset.notMem_empty i hmem) (hg0 i)
        simp [hg_zero]
  exact hlayer (Fintype.card ι) g hg0 hgmono (Finset.card_filter_le _ _)

/-- Given a finite type `ι` with a preorder `le` and nonnegative weights `a b : ι → ℝ` such that
`∑ i ∈ U, b i ≤ ∑ i ∈ U, a i` for every upper set `U`, there exists a nonnegative flow
`f : ι × ι → ℝ` supported on `le` with row sums `b` and column sums `≤ a`. -/
private lemma exists_flow_of_upperSet_le {ι : Type*} [Fintype ι]
    (le : ι → ι → Prop) (hle_refl : ∀ i, le i i) (hle_trans : ∀ i j k, le i j → le j k → le i k)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hupper : ∀ U : Finset ι, (∀ i ∈ U, ∀ j, le i j → j ∈ U) →
      ∑ i ∈ U, b i ≤ ∑ i ∈ U, a i) :
    ∃ f : ι × ι → ℝ, (∀ i j, 0 ≤ f (i, j)) ∧ (∀ i j, ¬ le i j → f (i, j) = 0) ∧
      (∀ j, ∑ i, f (i, j) ≤ a j) ∧ (∀ i, ∑ j, f (i, j) = b i) := by
  classical
  let D : Set (ι × ι → ℝ) :=
    {f | (∀ p, 0 ≤ f p) ∧ (∀ p, ¬ le p.1 p.2 → f p = 0) ∧ ∀ j, ∑ i, f (i, j) ≤ a j}
  have hD_conv : Convex ℝ D := by
    rintro f ⟨hf0, hfsupp, hfa⟩ g ⟨hg0, hgsupp, hga⟩ s t hs ht hst
    refine ⟨fun p ↦ add_nonneg (mul_nonneg hs (hf0 p)) (mul_nonneg ht (hg0 p)),
      fun p hp ↦ by simp [hfsupp p hp, hgsupp p hp], fun j ↦ ?_⟩
    calc ∑ i, (s * f (i, j) + t * g (i, j))
        = s * (∑ i, f (i, j)) + t * (∑ i, g (i, j)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ s * a j + t * a j := add_le_add (mul_le_mul_of_nonneg_left (hfa j) hs)
          (mul_le_mul_of_nonneg_left (hga j) ht)
      _ = a j := by rw [← add_mul, hst, one_mul]
  have hD_closed : IsClosed D := by
    have hEq : D = (⋂ p : ι × ι, {f : ι × ι → ℝ | 0 ≤ f p}) ∩
        (⋂ p : {p : ι × ι // ¬ le p.1 p.2}, {f : ι × ι → ℝ | f p.val = 0}) ∩
        (⋂ j : ι, {f : ι × ι → ℝ | ∑ i, f (i, j) ≤ a j}) := by
      ext f
      simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, and_assoc]
    rw [hEq]
    exact ((isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_iInter fun p : {p : ι × ι // ¬ le p.1 p.2} ↦
        isClosed_eq (continuous_apply p.val) continuous_const)).inter
      (isClosed_iInter fun j ↦ isClosed_le
        (by fun_prop : Continuous fun f : ι × ι → ℝ ↦ ∑ i, f (i, j)) continuous_const)
  have hD_compact : IsCompact D :=
    (isCompact_univ_pi fun p : ι × ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := a p.2)).of_isClosed_subset
      hD_closed fun f ⟨hf0, _, hfa⟩ p _ ↦
        ⟨hf0 p, (Finset.single_le_sum (fun i _ ↦ hf0 (i, p.2)) (Finset.mem_univ p.1)).trans
          (hfa p.2)⟩
  let π : (ι × ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ j : ι, ContinuousLinearMap.proj (i, j)
  have hπ_apply : ∀ (f : ι × ι → ℝ) (i : ι), π f i = ∑ j, f (i, j) := fun f i ↦ by simp [π]
  suffices hbK : b ∈ π '' D by
    obtain ⟨f, ⟨hf0, hfsupp, hfa⟩, hfb⟩ := hbK
    exact ⟨f, fun i j ↦ hf0 (i, j), fun i j hij ↦ hfsupp (i, j) hij, hfa,
      fun i ↦ by simpa [hπ_apply] using congrFun hfb i⟩
  by_contra hbK
  obtain ⟨ℓ, u, hKlt, hub⟩ := geometric_hahn_banach_closed_point
    (hD_conv.linear_image π.toLinearMap) (hD_compact.image π.continuous).isClosed hbK
  let c : ι → ℝ := fun i ↦ ℓ (Pi.single i 1)
  have hℓ_eq : ∀ v : ι → ℝ, ℓ v = ∑ i, c i * v i := fun v ↦ by
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let d : ι → ℝ := fun j ↦ Finset.univ.sup' ⟨j, Finset.mem_univ j⟩
    (fun i ↦ if le i j then max (c i) 0 else 0)
  have hd_ge_ite : ∀ i j, (if le i j then max (c i) 0 else 0) ≤ d j := fun i j ↦
    Finset.le_sup' (fun k ↦ if le k j then max (c k) 0 else 0) (Finset.mem_univ i)
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦
    (le_max_right (c j) 0).trans (by simpa [hle_refl j] using hd_ge_ite j j)
  have hc_le_d : ∀ i j, le i j → c i ≤ d j := fun i j hij ↦
    (le_max_left (c i) 0).trans (by simpa [hij] using hd_ge_ite i j)
  have hd_mono : ∀ i j, le i j → d i ≤ d j := fun i j hij ↦ by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    by_cases hki : le k i
    · simpa [hki, hle_trans k i j hki hij] using hd_ge_ite k j
    · simp only [hki, ↓reduceIte]; exact hd_nonneg j
  have hexist_i : ∀ j, 0 < d j → ∃ i, le i j ∧ c i = d j := fun j hjpos ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
      (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset ι).Nonempty)
      (fun k ↦ if le k j then max (c k) 0 else 0)
    by_cases hij : le i j
    · simp only [hij, ↓reduceIte] at hi
      have hcpos : 0 < c i := by
        by_contra hle; push Not at hle; rw [max_eq_right hle] at hi; exact hjpos.ne' hi
      exact ⟨i, hij, by rw [max_eq_left hcpos.le] at hi; exact hi.symm⟩
    · simp only [hij, ↓reduceIte] at hi; exact absurd hi hjpos.ne'
  choose idx hidx_le hidx_eq using hexist_i
  let f₀ : ι × ι → ℝ := fun p ↦
    if h : 0 < d p.2 then (if p.1 = idx p.2 h then a p.2 else 0) else 0
  have hf₀_mem : f₀ ∈ D := by
    refine ⟨fun p ↦ ?_, fun p hp ↦ ?_, fun j ↦ ?_⟩
    · by_cases h : 0 < d p.2
      · by_cases heq : p.1 = idx p.2 h <;> simp [f₀, h, heq, ha p.2]
      · simp [f₀, h]
    · by_cases h : 0 < d p.2
      · simp [f₀, h, show p.1 ≠ idx p.2 h from fun heq ↦ hp (heq ▸ hidx_le p.2 h)]
      · simp [f₀, h]
    · by_cases h : 0 < d j
      · simp only [f₀, h, ↓reduceDIte]
        rw [Finset.sum_eq_single (idx j h) (fun i _ hi ↦ by simp [hi])
          (fun hni ↦ absurd (Finset.mem_univ _) hni)]
        simp
      · simp [f₀, h, ha j]
  have hℓ_f₀ : ℓ (π f₀) = ∑ j, d j * a j := by
    rw [hℓ_eq]
    calc ∑ i, c i * π f₀ i
        = ∑ j, ∑ i, c i * f₀ (i, j) := by
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hπ_apply, Finset.mul_sum]
      _ = ∑ j, d j * a j := Finset.sum_congr rfl fun j _ ↦ by
          by_cases h : 0 < d j
          · simp only [f₀, h, ↓reduceDIte]
            rw [Finset.sum_eq_single (idx j h) (fun i _ hi ↦ by simp [hi])
              (fun hni ↦ absurd (Finset.mem_univ _) hni)]
            simp [hidx_eq j h]
          · simp [f₀, le_antisymm (not_lt.mp h) (hd_nonneg j)]
  have hℓ_b_le : ℓ b ≤ ∑ j, d j * a j := by
    rw [hℓ_eq]
    exact (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hc_le_d i i (hle_refl i)) (hb i)).trans
      (sum_mul_le_of_upperSet_le le hupper hd_nonneg hd_mono)
  linarith [hKlt (π f₀) ⟨f₀, hf₀_mem, rfl⟩]

/-! #### Birkhoff Upper-Set Correspondence and Hopenwasser's Theorem -/

/-- Birkhoff upper-set correspondence for a finite CSL `L`: every upper set `U` in the nonzero
atom preorder (`T₁ ⪯ T₂ ↔ T₂ ⊆ T₁`) is realized as the orthogonal complement of a lattice
element `P ∈ L`, so `‖Pᗮ.proj z‖ ^ 2 = ∑ T ∈ U, ‖atomOfSubset T z‖ ^ 2` for all `z`. -/
private lemma exists_mem_of_upperSet_atomOfSubset {L : Set (ClosedSubmodule ℂ H)} (hL : IsCSL L)
    (FL : Finset (ClosedSubmodule ℂ H)) (hFL : (FL : Set _) = L)
    (Iset : Finset (Finset (ClosedSubmodule ℂ H)))
    (hIset : ∀ T, T ∈ Iset ↔ T ∈ FL.powerset ∧ atomOfSubset hL FL hFL.le T ≠ 0)
    (U : Finset Iset) (hU : ∀ σ ∈ U, ∀ τ : Iset, τ.val ⊆ σ.val → τ ∈ U) :
    ∃ P ∈ L, ∀ z : H, ‖Pᗮ.proj z‖ ^ 2 = ∑ σ ∈ U, ‖atomOfSubset hL FL hFL.le σ.val z‖ ^ 2 := by
  classical
  let A : Finset (ClosedSubmodule ℂ H) → H →L[ℂ] H := atomOfSubset hL FL hFL.le
  have hA_mem : ∀ (T : Finset (ClosedSubmodule ℂ H)) {Q : ClosedSubmodule ℂ H}, Q ∈ FL →
      Q.proj * A T = if Q ∈ T then A T else 0 := fun T Q hQ ↦ by
    by_cases hQT : Q ∈ T
    · simp [hQT, A, proj_mul_atomOfSubset_eq_self hL FL hFL.le hQ hQT]
    · simp [hQT, A, proj_mul_atomOfSubset_eq_zero hL FL hFL.le hQ hQT]
  have hinf_proj : ∀ (s T : Finset (ClosedSubmodule ℂ H)), s ⊆ FL →
      (s.inf id).proj * A T = if s ⊆ T then A T else 0 := fun s T hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert Q s _ ih =>
      rw [Finset.inf_insert, id_eq]
      have hQL : Q ∈ L := hFL ▸ Finset.mem_coe.mpr (hs (Finset.mem_insert_self Q s))
      have hs' : s ⊆ FL := fun _ hR ↦ hs (Finset.mem_insert_of_mem hR)
      have hs_mem : s.inf id ∈ L := finset_inf_mem_of_isSubspaceLattice hL.isSubspaceLattice
        fun _ hR ↦ hFL ▸ Finset.mem_coe.mpr (hs' hR)
      rw [ClosedSubmodule.proj_inf_of_commute (hL.commute hQL hs_mem), mul_assoc, ih hs']
      by_cases hsT : s ⊆ T
      · simp only [hsT, ↓reduceIte, Finset.insert_subset_iff, and_true]
        exact hA_mem T (hs (Finset.mem_insert_self Q s))
      · simp only [hsT, ↓reduceIte, mul_zero, Finset.insert_subset_iff, and_false]
  let P : ClosedSubmodule ℂ H := (Finset.univ.filter fun σ : Iset ↦ σ ∉ U).sup fun σ ↦ σ.val.inf id
  have hpMin_mem : ∀ σ : Iset, σ.val.inf id ∈ L := fun σ ↦
    finset_inf_mem_of_isSubspaceLattice hL.isSubspaceLattice fun _ hQ ↦
      hFL ▸ Finset.mem_coe.mpr (Finset.mem_powerset.mp (hIset σ.val |>.mp σ.property).1 hQ)
  have hPL : P ∈ L := finset_sup_mem_of_isSubspaceLattice hL.isSubspaceLattice fun σ _ ↦ hpMin_mem σ
  have hPFL : P ∈ FL := by rw [← Finset.mem_coe, hFL]; exact hPL
  have hP_proj : ∀ σ : Iset, P.proj * A σ.val = if σ ∈ U then 0 else A σ.val := fun σ ↦ by
    have hsup : ∀ (S : Finset Iset),
        (S.sup fun τ ↦ τ.val.inf id).proj * A σ.val =
            if ∃ τ ∈ S, τ.val ⊆ σ.val then A σ.val else 0 := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert τ S _ ih =>
        rw [Finset.sup_insert]
        have hS_mem : (S.sup fun ρ ↦ ρ.val.inf id) ∈ L :=
          finset_sup_mem_of_isSubspaceLattice hL.isSubspaceLattice fun ρ _ ↦ hpMin_mem ρ
        have hτ_sub : τ.val ⊆ FL := Finset.mem_powerset.mp (hIset τ.val |>.mp τ.property).1
        rw [ClosedSubmodule.proj_sup_of_commute (hL.commute (hpMin_mem τ) hS_mem),
          sub_mul, add_mul, mul_assoc, hinf_proj τ.val σ.val hτ_sub, ih]
        by_cases h1 : τ.val ⊆ σ.val <;> by_cases h2 : ∃ ρ ∈ S, ρ.val ⊆ σ.val
        · simp only [h1, h2, ↓reduceIte, hinf_proj τ.val σ.val hτ_sub, add_sub_cancel_right]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨τ, Finset.mem_insert_self τ S, h1⟩ h).symm
        · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, sub_zero]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨τ, Finset.mem_insert_self τ S, h1⟩ h).symm
        · obtain ⟨ρ, hρS, hρle⟩ := h2
          simp only [h1, ↓reduceIte, zero_add]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ρ, hρS, hρle⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨ρ, Finset.mem_insert_of_mem hρS, hρle⟩ h,
            hinf_proj τ.val σ.val hτ_sub, ite_eq_right_iff.mpr fun h ↦ absurd h h1, sub_zero]
        · have h12 : ¬ ∃ ρ ∈ insert τ S, ρ.val ⊆ σ.val := fun ⟨ρ, hρ, hρle⟩ ↦
            (Finset.mem_insert.mp hρ).elim (fun h ↦ h1 (h ▸ hρle)) (fun hρS ↦ h2 ⟨ρ, hρS, hρle⟩)
          simp only [h1, h2, h12, ↓reduceIte, mul_zero, add_zero, sub_zero]
    rw [hsup]
    have hiff : (∃ τ ∈ Finset.univ.filter (fun ρ : Iset ↦ ρ ∉ U), τ.val ⊆ σ.val) ↔ σ ∉ U :=
      ⟨fun ⟨τ, hτ, hle⟩ hσU ↦ (Finset.mem_filter.mp hτ).2 (hU σ hσU τ hle),
        fun hσU ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσU⟩, Finset.Subset.refl _⟩⟩
    by_cases hσU : σ ∈ U
    · rw [ite_eq_right_iff.mpr fun hex ↦ absurd hσU (hiff.mp hex),
        ite_eq_left_iff.mpr fun h ↦ absurd hσU h]
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hiff.mpr hσU) hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h hσU]
  have hP_iff : ∀ σ : Iset, P ∉ σ.val ↔ σ ∈ U := fun σ ↦ by
    have heq := (hA_mem σ.val hPFL).symm.trans (hP_proj σ)
    have hAne : A σ.val ≠ 0 := (hIset σ.val |>.mp σ.property).2
    by_cases hPσ : P ∈ σ.val <;> by_cases hσU : σ ∈ U
    · simp only [hPσ, hσU, ↓reduceIte] at heq; exact absurd heq hAne
    · simp [hPσ, hσU]
    · simp [hPσ, hσU]
    · simp only [hPσ, hσU, ↓reduceIte] at heq; exact absurd heq.symm hAne
  refine ⟨P, hPL, fun z ↦ ?_⟩
  have hsum_all : Pᗮ.proj z = ∑ T ∈ FL.powerset.filter (fun T ↦ P ∉ T), A T z := by
    simpa only [sum_apply, A] using
      DFunLike.congr_fun (proj_orthogonal_eq_sum_atomOfSubset hL FL hFL.le hPFL) z
  have hsum_U : Pᗮ.proj z = ∑ σ ∈ U, A σ.val z := by
    rw [hsum_all]
    let s₀ : Finset (Finset (ClosedSubmodule ℂ H)) :=
      FL.powerset.filter fun T ↦ P ∉ T ∧ A T ≠ 0
    have hfilt : ∑ T ∈ FL.powerset.filter (fun T ↦ P ∉ T), A T z = ∑ T ∈ s₀, A T z := by
      symm; refine Finset.sum_subset (fun T hT ↦ ?_) fun T hT hnot ↦ ?_
      · have h := Finset.mem_filter.mp hT; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
      · have h := Finset.mem_filter.mp hT
        have hA0 : A T = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨h.1, h.2, hne⟩)
        simp [hA0]
    rw [hfilt]
    exact Finset.sum_bij (fun T hT ↦
        ⟨T, (hIset T).mpr ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.2⟩⟩)
      (fun T hT ↦ (hP_iff _).mp (Finset.mem_filter.mp hT).2.1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun σ hσ ↦ ⟨σ.val, Finset.mem_filter.mpr
        ⟨(hIset σ.val |>.mp σ.property).1, (hP_iff σ).mpr hσ,
            (hIset σ.val |>.mp σ.property).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_U]
  exact norm_sum_sq_of_orthogonal_finset U fun σ _ τ _ hne ↦
    inner_atomOfSubset_of_ne hL FL hFL.le (hIset σ.val |>.mp σ.property).1
        (hIset τ.val |>.mp τ.property).1
      (Subtype.coe_ne_coe.mpr hne) z z

/-- **Hopenwasser's single-equation interpolation theorem for finite CSLs**: for any finite
commutative subspace lattice `L` on a complex Hilbert space `H` and vectors `x, y : H`, there
exists a contraction `T ∈ nestAlgebra L` with `‖T‖ ≤ 1` and `T x = y` if and only if
`‖Pᗮ.proj y‖ ≤ ‖Pᗮ.proj x‖` for every `P ∈ L`. -/
theorem exists_contraction_apply_eq_of_isCSL_finite {L : Set (ClosedSubmodule ℂ H)}
    (hL : IsCSL L) (hfin : L.Finite) (x y : H) :
    (∃ T ∈ nestAlgebra L, ‖T‖ ≤ 1 ∧ T x = y) ↔
      ∀ P ∈ L, ‖Pᗮ.proj y‖ ≤ ‖Pᗮ.proj x‖ := by
  classical
  constructor
  · rintro ⟨T, hTL, hTnorm, rfl⟩ P hPL
    have hcomm : Pᗮ.proj * T = Pᗮ.proj * T * Pᗮ.proj := by
      have h0 := (mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero.mp hTL) P hPL
      calc Pᗮ.proj * T
          = Pᗮ.proj * T * (P.proj + Pᗮ.proj) := by
            rw [ClosedSubmodule.proj_orthogonal, add_sub_cancel, mul_one]
        _ = Pᗮ.proj * T * P.proj + Pᗮ.proj * T * Pᗮ.proj := by rw [mul_add]
        _ = Pᗮ.proj * T * Pᗮ.proj := by rw [h0, zero_add]
    rw [show Pᗮ.proj (T x) = Pᗮ.proj (T (Pᗮ.proj x)) by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x]
    exact (Pᗮ.norm_proj_apply_le _).trans <| (T.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)).trans_eq (one_mul _)
  · intro hbound
    let FL : Finset (ClosedSubmodule ℂ H) := hfin.toFinset
    have hFL : (FL : Set (ClosedSubmodule ℂ H)) = L := hfin.coe_toFinset
    let A : Finset (ClosedSubmodule ℂ H) → H →L[ℂ] H := atomOfSubset hL FL hFL.le
    have hA_proj : ∀ T, IsStarProjection (A T) := isStarProjection_atomOfSubset hL FL hFL.le
    let Iset : Finset (Finset (ClosedSubmodule ℂ H)) := FL.powerset.filter fun T ↦ A T ≠ 0
    have hIset : ∀ T, T ∈ Iset ↔ T ∈ FL.powerset ∧ A T ≠ 0 := fun T ↦ Finset.mem_filter
    let le : Iset → Iset → Prop := fun σ τ ↦ τ.val ⊆ σ.val
    have hupper_sq : ∀ U : Finset Iset, (∀ σ ∈ U, ∀ τ : Iset, le σ τ → τ ∈ U) →
        ∑ σ ∈ U, ‖A σ.val y‖ ^ 2 ≤ ∑ σ ∈ U, ‖A σ.val x‖ ^ 2 := fun U hU ↦ by
      obtain ⟨P, hPL, hPnorm⟩ := exists_mem_of_upperSet_atomOfSubset hL FL hFL Iset hIset U hU
      rw [← hPnorm y, ← hPnorm x]; exact pow_le_pow_left₀ (norm_nonneg _) (hbound P hPL) 2
    obtain ⟨f, hf_nonneg, hf_supp, hf_col, hf_row⟩ :=
      exists_flow_of_upperSet_le le (fun _ ↦ Finset.Subset.refl _)
        (fun _ _ _ h1 h2 ↦ h2.trans h1)
        (fun σ ↦ sq_nonneg ‖A σ.val x‖) (fun σ ↦ sq_nonneg ‖A σ.val y‖) hupper_sq
    let a : Iset → ℝ := fun σ ↦ ‖A σ.val x‖
    let b : Iset → ℝ := fun σ ↦ ‖A σ.val y‖
    let e : Iset → H := fun τ ↦ if a τ = 0 then 0 else ((a τ)⁻¹ : ℂ) • A τ.val x
    let v : Iset → H := fun σ ↦ if b σ = 0 then 0 else ((b σ)⁻¹ : ℂ) • A σ.val y
    let m : Iset → Iset → ℝ := fun σ τ ↦
      if a τ = 0 ∨ b σ = 0 then 0 else f (σ, τ) / (a τ * b σ)
    let T : H →L[ℂ] H := ∑ σ : Iset, ∑ τ : Iset, (m σ τ : ℂ) • rankOne ℂ (v σ) (e τ)
    have hsum_I : ∀ z : H, ∑ σ : Iset, A σ.val z = z := fun z ↦ by
      have h1 : ∑ T ∈ FL.powerset, A T z = z := by
        simpa only [sum_apply, one_apply_eq_self] using
          DFunLike.congr_fun (sum_atomOfSubset_eq_one hL FL hFL.le) z
      have hfilt : ∑ T ∈ Iset, A T z = ∑ T ∈ FL.powerset, A T z :=
        Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot ↦ by
          have hA0 : A T = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hT, hne⟩)
          simp [hA0]
      have hatt : ∑ σ : Iset, A σ.val z = ∑ T ∈ Iset, A T z := by
        simpa only [Finset.univ_eq_attach] using Finset.sum_attach Iset (fun T ↦ A T z)
      exact (hatt.trans hfilt).trans h1
    have hv_mem : ∀ σ : Iset, A σ.val (v σ) = v σ := fun σ ↦ by
      by_cases hb0 : b σ = 0
      · simp [v, hb0]
      · simp only [v, hb0, ↓reduceIte, map_smul]
        congr 1; exact DFunLike.congr_fun (hA_proj σ.val).isIdempotentElem.eq y
    have he_mem : ∀ τ : Iset, A τ.val (e τ) = e τ := fun τ ↦ by
      by_cases ha0 : a τ = 0
      · simp [e, ha0]
      · simp only [e, ha0, ↓reduceIte, map_smul]
        congr 1; exact DFunLike.congr_fun (hA_proj τ.val).isIdempotentElem.eq x
    have hv_orth : ∀ σ₁ σ₂ : Iset, σ₁ ≠ σ₂ → ⟪v σ₁, v σ₂⟫_ℂ = 0 := fun σ₁ σ₂ hne ↦ by
      rw [← hv_mem σ₁, ← hv_mem σ₂]
      exact inner_atomOfSubset_of_ne hL FL hFL.le
        (hIset σ₁.val |>.mp σ₁.property).1 (hIset σ₂.val |>.mp σ₂.property).1
            (Subtype.coe_ne_coe.mpr hne) _ _
    have hv_norm_le : ∀ σ : Iset, ‖v σ‖ ≤ 1 := fun σ ↦ by
      by_cases hb0 : b σ = 0
      · simp [v, hb0]
      · simp only [v, hb0, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (norm_nonneg _), show ‖A σ.val y‖ = b σ from rfl, inv_mul_cancel₀ hb0]
    have he_norm_le : ∀ τ : Iset, ‖e τ‖ ≤ 1 := fun τ ↦ by
      by_cases ha0 : a τ = 0
      · simp [e, ha0]
      · simp only [e, ha0, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (norm_nonneg _), show ‖A τ.val x‖ = a τ from rfl, inv_mul_cancel₀ ha0]
    have hT_mem : T ∈ nestAlgebra L := by
      refine Subalgebra.sum_mem _ fun σ _ ↦ Subalgebra.sum_mem _ fun τ _ ↦ ?_
      by_cases hle : le σ τ
      · refine Subalgebra.smul_mem _ ?_ _
        rw [mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero]
        intro P hPL
        have hPFL : P ∈ FL := by rw [← Finset.mem_coe, hFL]; exact hPL
        rw [proj_mul_rankOne_mul_proj, rankOne_eq_zero]
        by_cases hPτ : P ∈ τ.val
        · left; rw [← hv_mem σ, ← mul_apply_eq_comp,
            proj_orthogonal_mul_atomOfSubset_eq_zero hL FL hFL.le hPFL (hle hPτ), zero_apply]
        · right; rw [← he_mem τ, ← mul_apply_eq_comp,
            proj_mul_atomOfSubset_eq_zero hL FL hFL.le hPFL hPτ, zero_apply]
      · simp only [m, hf_supp σ τ hle, zero_div, ite_self, Complex.ofReal_zero, zero_smul]
        exact zero_mem _
    have hTx : T x = y := by
      have hinner_ex : ∀ τ : Iset, ⟪e τ, x⟫_ℂ = (a τ : ℂ) := fun τ ↦ by
        by_cases ha0 : a τ = 0
        · simp [e, ha0]
        · simp only [e, ha0, ↓reduceIte, inner_smul_left, map_inv₀, Complex.conj_ofReal]
          have hAx : ⟪A τ.val x, x⟫_ℂ = ((a τ : ℂ) ^ 2) := by
            calc ⟪A τ.val x, x⟫_ℂ
                = ⟪A τ.val (A τ.val x), x⟫_ℂ := by
                  rw [← mul_apply_eq_comp, DFunLike.congr_fun (hA_proj τ.val).isIdempotentElem.eq x]
              _ = ⟪A τ.val x, A τ.val x⟫_ℂ := by
                  rw [← ContinuousLinearMap.adjoint_inner_right,
                    ← ContinuousLinearMap.star_eq_adjoint, (hA_proj τ.val).isSelfAdjoint.star_eq]
              _ = ((a τ : ℂ) ^ 2) := by
                  exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (A τ.val x)
          rw [hAx, sq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha0), one_mul]
      rw [← hsum_I y]
      simp only [T, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply, hinner_ex,
        smul_smul, ← Finset.sum_smul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hb0 : b σ = 0
      · simp [v, hb0, norm_eq_zero.mp hb0]
      · have hcoeff : ∑ τ : Iset, (m σ τ : ℂ) * (a τ : ℂ) = (b σ : ℂ) := by
          have hreal : ∑ τ : Iset, m σ τ * a τ = b σ := by
            have hterm : ∀ τ : Iset, m σ τ * a τ = f (σ, τ) / b σ := fun τ ↦ by
              by_cases ha0 : a τ = 0
              · have h1 := Finset.single_le_sum (f := fun σ' ↦ f (σ', τ))
                  (fun σ' _ ↦ hf_nonneg σ' τ) (Finset.mem_univ σ)
                have h2 := hf_col τ; simp only [a] at ha0; rw [ha0] at h2
                have hf0 : f (σ, τ) = 0 := le_antisymm (by linarith) (hf_nonneg σ τ)
                simp [m, hf0]
              · simp only [m, ha0, hb0, or_self, ↓reduceIte]; field_simp
            simp_rw [hterm, ← Finset.sum_div, hf_row σ]
            change b σ ^ 2 / b σ = b σ; field_simp
          exact_mod_cast hreal
        rw [hcoeff]
        simp only [v, hb0, ↓reduceIte, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb0), one_smul]
    have hTnorm : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      have hTu : T u = ∑ σ : Iset, (∑ τ : Iset, (m σ τ : ℂ) * ⟪e τ, u⟫_ℂ) • v σ := by
        simp only [T, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
          ← Finset.sum_smul, smul_smul]
      have hsq : ‖T u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [hTu, norm_sum_sq_of_orthogonal_finset Finset.univ fun σ₁ _ σ₂ _ hne ↦ by
          rw [inner_smul_left, inner_smul_right, hv_orth σ₁ σ₂ hne, mul_zero, mul_zero]]
        have hcs_term : ∀ σ : Iset,
            ‖(∑ τ : Iset, (m σ τ : ℂ) * ⟪e τ, u⟫_ℂ) • v σ‖ ^ 2 ≤
              ∑ τ : Iset, (if a τ = 0 then 0 else f (σ, τ) / a τ ^ 2) * ‖⟪e τ, u⟫_ℂ‖ ^ 2 :=
          fun σ ↦ by
            by_cases hb0 : b σ = 0
            · simp only [v, hb0, ↓reduceIte, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              refine Finset.sum_nonneg fun τ _ ↦ ?_
              by_cases ha0 : a τ = 0
              · simp [ha0]
              · simp only [ha0, ↓reduceIte]
                exact mul_nonneg (div_nonneg (hf_nonneg σ τ) (sq_nonneg _)) (sq_nonneg _)
            · have hnorm_smul : ‖(∑ τ : Iset, (m σ τ : ℂ) * ⟪e τ, u⟫_ℂ) • v σ‖ ^ 2 ≤
                  (∑ τ : Iset, m σ τ * ‖⟪e τ, u⟫_ℂ‖) ^ 2 := by
                rw [norm_smul, mul_pow]
                have hv1 : ‖v σ‖ ^ 2 ≤ 1 := by
                  simpa using pow_le_pow_left₀ (norm_nonneg _) (hv_norm_le σ) 2
                have htri : ‖∑ τ : Iset, (m σ τ : ℂ) * ⟪e τ, u⟫_ℂ‖ ≤
                    ∑ τ : Iset, m σ τ * ‖⟪e τ, u⟫_ℂ‖ :=
                  (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun τ _ ↦ by
                    have hm_nn : 0 ≤ m σ τ := by
                      by_cases h0 : a τ = 0 ∨ b σ = 0
                      · simp [m, h0]
                      · simp only [m, h0, ↓reduceIte]
                        exact div_nonneg (hf_nonneg σ τ)
                          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm_nn]
                exact (mul_le_mul_of_nonneg_left hv1 (sq_nonneg _)).trans <|
                  (mul_one _).le.trans (pow_le_pow_left₀ (norm_nonneg _) htri 2)
              let p : Iset → ℝ := fun τ ↦ Real.sqrt (f (σ, τ))
              let q : Iset → ℝ := fun τ ↦
                if a τ = 0 then 0 else Real.sqrt (f (σ, τ)) / a τ * ‖⟪e τ, u⟫_ℂ‖
              have hfac : ∀ τ : Iset, m σ τ * ‖⟪e τ, u⟫_ℂ‖ = (p τ * q τ) / b σ := fun τ ↦ by
                by_cases ha0 : a τ = 0
                · simp [m, q, ha0]
                · simp only [m, p, q, ha0, hb0, or_self, ↓reduceIte]; field_simp
                  rw [Real.sq_sqrt (hf_nonneg σ τ), mul_comm]
              have hp_sq : ∑ τ : Iset, p τ ^ 2 = b σ ^ 2 := by
                simp_rw [show ∀ τ, p τ ^ 2 = f (σ, τ) from fun τ ↦ Real.sq_sqrt (hf_nonneg σ τ)]
                exact hf_row σ
              have hq_sq : ∑ τ : Iset, q τ ^ 2 =
                  ∑ τ : Iset, (if a τ = 0 then 0 else f (σ, τ) / a τ ^ 2) * ‖⟪e τ, u⟫_ℂ‖ ^ 2 :=
                Finset.sum_congr rfl fun τ _ ↦ by
                  by_cases ha0 : a τ = 0
                  · simp [q, ha0]
                  · simp [q, ha0, mul_pow, div_pow, Real.sq_sqrt (hf_nonneg σ τ)]
              refine hnorm_smul.trans ?_
              simp_rw [hfac, ← Finset.sum_div, div_pow]
              rw [div_le_iff₀ (sq_pos_of_ne_zero hb0), ← hq_sq, mul_comm _ (b σ ^ 2), ← hp_sq]
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
        have hbessel : ∑ τ : Iset, ‖⟪e τ, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          have hsum_A : ∑ τ : Iset, ‖A τ.val u‖ ^ 2 = ‖u‖ ^ 2 := by
            conv_rhs => rw [← hsum_I u]
            exact (norm_sum_sq_of_orthogonal_finset Finset.univ fun τ₁ _ τ₂ _ hne ↦
              inner_atomOfSubset_of_ne hL FL hFL.le (hIset τ₁.val |>.mp τ₁.property).1
                (hIset τ₂.val |>.mp τ₂.property).1 (Subtype.coe_ne_coe.mpr hne) u u).symm
          rw [← hsum_A]
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          have hinner_eq : ⟪e τ, u⟫_ℂ = ⟪e τ, A τ.val u⟫_ℂ := by
            rw [← he_mem τ, ← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint,
                  (hA_proj τ.val).isSelfAdjoint.star_eq, he_mem τ]
          rw [hinner_eq]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_inner_le_norm _ _).trans <|
              (mul_le_mul_of_nonneg_right (he_norm_le τ) (norm_nonneg _)).trans_eq (one_mul _)) 2
        refine ((Finset.sum_le_sum fun σ _ ↦ hcs_term σ).trans_eq Finset.sum_comm).trans
          ((Finset.sum_le_sum fun τ _ ↦ ?_).trans hbessel)
        rw [← Finset.sum_mul]
        by_cases ha0 : a τ = 0
        · simp [ha0]
        · simp only [ha0, ↓reduceIte, ← Finset.sum_div]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            ((div_le_one (sq_pos_of_ne_zero ha0)).mpr (hf_col τ)) (sq_nonneg _)
      exact le_of_sq_le_sq hsq (norm_nonneg u)
    exact ⟨T, hT_mem, hTnorm, hTx⟩

/-- Dual form of Hopenwasser's single-equation interpolation theorem for finite CSLs: for a finite
CSL `L` on a complex Hilbert space `H` and vectors `x, y : H`, there exists a contraction
`T ∈ nestAlgebra (perpSet L)` with `‖T‖ ≤ 1` and `T y = x` if and only if
`‖P.proj x‖ ≤ ‖P.proj y‖` for every `P ∈ L`. -/
theorem exists_contraction_adjoint_apply_eq_of_isCSL_finite {L : Set (ClosedSubmodule ℂ H)}
    (hL : IsCSL L) (hfin : L.Finite) (x y : H) :
    (∃ T ∈ nestAlgebra (perpSet L), ‖T‖ ≤ 1 ∧ T y = x) ↔
      ∀ P ∈ L, ‖P.proj x‖ ≤ ‖P.proj y‖ := by
  rw [exists_contraction_apply_eq_of_isCSL_finite (isCSL_perpSet hL)
    (hfin.image ClosedSubmodule.orthogonal) y x]
  refine ⟨fun h P hPL ↦ ?_, fun h Q hQL ↦ h Qᗮ (mem_perpSet_iff.mp hQL)⟩
  simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using
    h Pᗮ (orthogonal_mem_perpSet_iff.mpr hPL)

end HopenwasserFiniteCSL

end NestAlgebra

/-! ### Nontrivial Positive and Negative Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

namespace SubspaceLattice

section Fin2CSLWitnesses

/-- Positive `[Nontrivial]` witness: `{⊥, fin2Axis0 ℂ, ⊤}` is a commutative subspace lattice on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isCSL_fin2Chain :
    IsCSL ({⊥, fin2Axis0 ℂ, ⊤} : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))) :=
  isCSL_of_isNest (isNest_fin2Chain ℂ)

/-- Positive `[Nontrivial]` witness: the upper-triangular nest `{⊥, fin2Axis0 ℂ, ⊤}` on
`EuclideanSpace ℂ (Fin 2)` is reflexive: `latOp (nestAlgebra L) = L`. -/
theorem latOp_nestAlgebra_fin2Chain :
    let L : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) := {⊥, fin2Axis0 ℂ, ⊤}
    latOp (nestAlgebra L : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = L := by
  intro L
  refine Set.Subset.antisymm (fun P hP ↦ ?_) (subset_nestAlgebra_iff_subset_latOp.mp subset_rfl)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hR00 : rankOne ℂ e₀ e₀ ∈ nestAlgebra L := by
    rintro Q (rfl | rfl | rfl) x hx
    · rw [ClosedSubmodule.mem_bot] at hx; subst hx; simp
    · rw [mem_fin2Axis0_iff, rankOne_apply, PiLp.smul_apply, smul_eq_mul]; simp [e₀]
    · trivial
  have hR01 : rankOne ℂ e₀ e₁ ∈ nestAlgebra L := (rankOne_upper_mem_nestAlgebra_fin2Chain ℂ).2
  have hR11 : rankOne ℂ e₁ e₁ ∈ nestAlgebra L := by
    rintro Q (rfl | rfl | rfl) x hx
    · rw [ClosedSubmodule.mem_bot] at hx; subst hx; simp
    · rw [mem_fin2Axis0_iff] at hx ⊢
      rw [rankOne_apply, show ⟪e₁, x⟫_ℂ = 0 by simp [e₁, PiLp.inner_apply, hx], zero_smul]; rfl
    · trivial
  by_cases hsub : P ≤ fin2Axis0 ℂ
  · by_cases hbot : P = ⊥
    · exact Or.inl hbot
    · right; left; refine le_antisymm hsub fun x hx ↦ ?_
      have hne : ∃ v ∈ P, v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (le_bot_iff.mp fun v hv ↦ ClosedSubmodule.mem_bot.mpr (hall v hv))
      obtain ⟨v, hvP, hvne⟩ := hne
      have hv1 : v 1 = 0 := mem_fin2Axis0_iff.mp (hsub hvP)
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hvne (by ext i; fin_cases i <;> assumption)
      have h1 := hP (rankOne ℂ e₀ e₀) hR00 v hvP
      rw [rankOne_apply, show ⟪e₀, v⟫_ℂ = v 0 by simp [e₀, PiLp.inner_apply]] at h1
      have he₀P : e₀ ∈ P := by simpa [smul_smul, inv_mul_cancel₀ hv0] using P.smul_mem (v 0)⁻¹ h1
      rw [show x = (x 0) • e₀ by ext i; fin_cases i <;> simp [e₀, mem_fin2Axis0_iff.mp hx]]
      exact P.smul_mem (x 0) he₀P
  · right; right
    have hnot : ∃ v ∈ P, v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsub fun v hv ↦ mem_fin2Axis0_iff.mpr (hall v hv)
    obtain ⟨v, hvP, hv1⟩ := hnot
    have hinner1 : ⟪e₁, v⟫_ℂ = v 1 := by simp [e₁, PiLp.inner_apply]
    have h1 := hP (rankOne ℂ e₀ e₁) hR01 v hvP; rw [rankOne_apply, hinner1] at h1
    have he₀P : e₀ ∈ P := by simpa [smul_smul, inv_mul_cancel₀ hv1] using P.smul_mem (v 1)⁻¹ h1
    have h2 := hP (rankOne ℂ e₁ e₁) hR11 v hvP; rw [rankOne_apply, hinner1] at h2
    have he₁P : e₁ ∈ P := by simpa [smul_smul, inv_mul_cancel₀ hv1] using P.smul_mem (v 1)⁻¹ h2
    refine top_unique fun x _ ↦ ?_
    rw [show x = (x 0) • e₀ + (x 1) • e₁ by ext i; fin_cases i <;> simp [e₀, e₁]]
    exact P.add_mem (P.smul_mem (x 0) he₀P) (P.smul_mem (x 1) he₁P)

end Fin2CSLWitnesses

end SubspaceLattice

namespace NestAlgebra

section Fin2HopenwasserWitnesses

private lemma proj_fin2Axis0_orthogonal_apply (x : EuclideanSpace ℂ (Fin 2)) :
    (fin2Axis0 ℂ)ᗮ.proj x = (x 1) • EuclideanSpace.single 1 (1 : ℂ) := by
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hmem : (x 1) • e₁ ∈ (fin2Axis0 ℂ)ᗮ := by
    rw [ClosedSubmodule.mem_orthogonal]
    intro w hw; rw [mem_fin2Axis0_iff] at hw; simp [e₁, PiLp.inner_apply, hw]
  have hdiff : x - (x 1) • e₁ ∈ fin2Axis0 ℂ := by rw [mem_fin2Axis0_iff]; simp [e₁]
  have h := (ClosedSubmodule.proj_apply_eq_self_iff (fin2Axis0 ℂ)ᗮ).mpr hmem
  have h0 := (ClosedSubmodule.proj_apply_eq_zero_iff (fin2Axis0 ℂ)ᗮ).mpr
    (by rwa [ClosedSubmodule.orthogonal_orthogonal_eq])
  conv_lhs => rw [show x = (x - (x 1) • e₁) + (x 1) • e₁ by abel]
  rw [map_add, h0, h, zero_add]

/-- Positive `[Nontrivial]` Hopenwasser witness: on `EuclideanSpace ℂ (Fin 2)` with the
upper-triangular CSL `{⊥, fin2Axis0 ℂ, ⊤}`, there exists a contraction `T ∈ nestAlgebra L`
mapping `e₁` to `e₀`. -/
theorem exists_contraction_apply_eq_fin2Chain_witness :
    let L : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) := {⊥, fin2Axis0 ℂ, ⊤}
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    ∃ T ∈ nestAlgebra L, ‖T‖ ≤ 1 ∧ T e₁ = e₀ := by
  intro L e₀ e₁
  rw [exists_contraction_apply_eq_of_isCSL_finite isCSL_fin2Chain
    (((Set.finite_singleton _).insert _).insert _) e₁ e₀]
  rintro P (rfl | rfl | rfl)
  · simp [e₀, e₁]
  · rw [proj_fin2Axis0_orthogonal_apply e₀, proj_fin2Axis0_orthogonal_apply e₁]; simp [e₀, e₁]
  · simp

/-- Negative `[Nontrivial]` Hopenwasser witness: on `EuclideanSpace ℂ (Fin 2)` with the
upper-triangular CSL `{⊥, fin2Axis0 ℂ, ⊤}`, no contraction in `nestAlgebra L` maps `e₀` to `e₁`. -/
theorem not_exists_contraction_apply_eq_fin2Chain_witness :
    let L : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) := {⊥, fin2Axis0 ℂ, ⊤}
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    ¬ ∃ T ∈ nestAlgebra L, ‖T‖ ≤ 1 ∧ T e₀ = e₁ := by
  intro L e₀ e₁
  rw [exists_contraction_apply_eq_of_isCSL_finite isCSL_fin2Chain
    (((Set.finite_singleton _).insert _).insert _) e₀ e₁]
  intro h
  have h1 := h (fin2Axis0 ℂ) (by simp)
  rw [proj_fin2Axis0_orthogonal_apply e₁, proj_fin2Axis0_orthogonal_apply e₀] at h1
  have h1' : (1 : ℝ) ≤ 0 := by simpa [e₀, e₁] using h1
  norm_num at h1'

end Fin2HopenwasserWitnesses

end NestAlgebra
