module

public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Mathlib.Order.CompleteSublattice
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet

/-!
# Subspace Lattices, Nests, and Strong-Operator Projection Topology

This module develops the lattice-theoretic and strong-operator-topological theory of closed
subspaces, subspace lattices, nests, and continuous nests on a complete real or complex Hilbert
space $H$, modeled directly on Mathlib's canonical carrier `ClosedSubmodule 𝕜 H`.

In operator theory (Ringrose, Davidson, Longstaff), a *subspace lattice* is a strongly closed
complete sublattice of `ClosedSubmodule 𝕜 H` containing $0$ and $I$ (equivalently, a strongly
closed binary lattice containing $0$ and $I$). A *nest* is a totally ordered subspace lattice;
every complete chain is automatically SOT-closed. For a nest $\mathcal{L}$ and $P \in \mathcal{L}$,
$P_- = \bigvee \{Q \in \mathcal{L} : Q < P\}$ and $P_+ = \bigwedge \{Q \in \mathcal{L} : P < Q\}$
govern atomic gaps, and $\mathcal{L}$ is *continuous* when $P_- = P$ for all $P \in \mathcal{L}$.
On separable Hilbert spaces, Buhagiar–Chetcuti–Weber countable cofinality realizes any non-atomic
$P = P_- > 0$ as the supremum of a strictly increasing sequence in $\mathcal{L}$ (and dually).

## Main declarations

- `ClosedSubmodule.orthogonal_involutive`, `ClosedSubmodule.orthogonal_le_orthogonal_iff`,
  `ClosedSubmodule.orthogonal_lt_orthogonal_iff`, `ClosedSubmodule.iSup_orthogonal`,
  `ClosedSubmodule.sSup_orthogonal`, `ClosedSubmodule.sSup_image_orthogonal`,
  `ClosedSubmodule.sInf_image_orthogonal`, `ClosedSubmodule.exists_norm_eq_one_of_lt`: De Morgan,
  order-reversing, and strict-gap unit-vector calculus on `ClosedSubmodule 𝕜 H`.
- `ClosedSubmodule.proj`, `ClosedSubmodule.projOrderIso`, `ClosedSubmodule.toSOT`: projection
  API, order isomorphism onto `StarProjection.starProjectionSet (H →L[𝕜] H)`, and SOT embedding.
- `ClosedSubmodule.tendsto_proj_iSup_of_directed`, `ClosedSubmodule.tendsto_proj_iInf_of_directed`,
  `ClosedSubmodule.tendsto_proj_iSup`, `ClosedSubmodule.tendsto_proj_iInf`: monotone/antitone
  directed-net and sequential SOT convergence of orthogonal projections.
- `SubspaceLattice.IsSubspaceLattice`, `SubspaceLattice.IsSubspaceLattice.of_isChain_complete`,
  `SubspaceLattice.isSubspaceLattice_iff_lattice_and_isClosed_toSOT`,
  `SubspaceLattice.IsSubspaceLattice.toCompleteSublattice`: subspace lattices, binary-lattice +
  SOT-closedness equivalence, automatic SOT-closedness of complete chains, and bundling.
- `SubspaceLattice.perpSet`, `SubspaceLattice.IsNest`, `SubspaceLattice.predProj`,
  `SubspaceLattice.succProj`, `SubspaceLattice.IsContinuousNest`: orthogonal dual lattices, nests,
  predecessor/successor projections $P_-$ and $P_+$, and continuous nests.
- `SubspaceLattice.IsNest.exists_strictMono_iSup_eq_of_predProj_eq`,
  `SubspaceLattice.IsNest.exists_strictAnti_iInf_eq_of_succProj_eq`: Buhagiar–Chetcuti–Weber
  countable cofinality and coinitiality on separable Hilbert spaces.
- `SubspaceLattice.not_isSubspaceLattice_singleton_bot`,
  `SubspaceLattice.not_isContinuousNest_of_finiteDimensional`, `SubspaceLattice.isNest_fin2Chain`,
  `SubspaceLattice.isSubspaceLattice_fin2Boolean`, `SubspaceLattice.not_isNest_fin2Boolean`:
  nontrivial positive and negative witnesses.
-/

@[expose] public section

open Filter Topology TopologicalSpace
open scoped InnerProductSpace

namespace ClosedSubmodule

/-! ### Orthogonal Complement Lattice Identities -/

section OrthogonalPreHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The infimum of the image of a set under orthogonal complementation is `(sSup s)ᗮ`. -/
theorem sInf_image_orthogonal (s : Set (ClosedSubmodule 𝕜 H)) :
    sInf ((fun K : ClosedSubmodule 𝕜 H ↦ Kᗮ) '' s) = (sSup s)ᗮ := by
  rw [sInf_image, ClosedSubmodule.sInf_orthogonal]

end OrthogonalPreHilbert

section OrthogonalLattice

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {K K₁ K₂ P Q : ClosedSubmodule 𝕜 H}

/-- Orthogonal complementation on `ClosedSubmodule 𝕜 H` is involutive. -/
theorem orthogonal_involutive : Function.Involutive (fun K : ClosedSubmodule 𝕜 H ↦ Kᗮ) :=
  fun K ↦ K.orthogonal_orthogonal_eq

@[simp, grind =] theorem orthogonal_eq_bot_iff : Kᗮ = ⊥ ↔ K = ⊤ := by
  rw [← ClosedSubmodule.top_orthogonal_eq_bot, ClosedSubmodule.orthogonal_eq_orthogonal_iff]

@[simp, grind =] theorem orthogonal_le_orthogonal_iff : K₁ᗮ ≤ K₂ᗮ ↔ K₂ ≤ K₁ :=
  ⟨fun h ↦ by simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using
    ClosedSubmodule.orthogonal_le h, ClosedSubmodule.orthogonal_le⟩

@[simp, grind =] theorem orthogonal_lt_orthogonal_iff : K₁ᗮ < K₂ᗮ ↔ K₂ < K₁ := by
  simp only [lt_iff_le_not_ge, orthogonal_le_orthogonal_iff]

@[simp] theorem sup_orthogonal_eq_top (K : ClosedSubmodule 𝕜 H) : K ⊔ Kᗮ = ⊤ := by
  rw [← orthogonal_eq_bot_iff, ← ClosedSubmodule.inf_orthogonal,
    ClosedSubmodule.orthogonal_orthogonal_eq, inf_comm, ClosedSubmodule.inf_orthogonal_eq_bot]

/-- De Morgan law for indexed suprema of orthogonal complements on `ClosedSubmodule 𝕜 H`. -/
theorem iSup_orthogonal {ι : Type*} (K : ι → ClosedSubmodule 𝕜 H) :
    ⨆ i, (K i)ᗮ = (⨅ i, K i)ᗮ := by
  apply ClosedSubmodule.orthogonal_injective; dsimp only
  rw [ClosedSubmodule.orthogonal_orthogonal_eq, ← ClosedSubmodule.iInf_orthogonal]
  simp only [ClosedSubmodule.orthogonal_orthogonal_eq]

/-- The supremum of the image of a set under orthogonal complementation is `(sInf s)ᗮ`. -/
theorem sSup_image_orthogonal (s : Set (ClosedSubmodule 𝕜 H)) :
    sSup ((fun K : ClosedSubmodule 𝕜 H ↦ Kᗮ) '' s) = (sInf s)ᗮ := by
  apply ClosedSubmodule.orthogonal_injective; dsimp only
  rw [ClosedSubmodule.orthogonal_orthogonal_eq, ← ClosedSubmodule.sInf_orthogonal, iInf_image]
  simp only [ClosedSubmodule.orthogonal_orthogonal_eq, sInf_eq_iInf]

/-- De Morgan law for bi-indexed suprema of orthogonal complements on `ClosedSubmodule 𝕜 H`. -/
theorem sSup_orthogonal (s : Set (ClosedSubmodule 𝕜 H)) : ⨆ K ∈ s, Kᗮ = (sInf s)ᗮ := by
  rw [← sSup_image, sSup_image_orthogonal]

/-- Whenever `P < Q` in `ClosedSubmodule 𝕜 H`, there is a unit vector in `Q ⊓ Pᗮ`. -/
theorem exists_norm_eq_one_of_lt (h : P < Q) : ∃ x : H, x ∈ Q ∧ x ∈ Pᗮ ∧ ‖x‖ = 1 := by
  obtain ⟨y, hyQ, hyP⟩ := not_le_iff_exists_mem_notMem.mp (not_le_of_gt h)
  set z : H := y - P.toSubmodule.starProjection y
  have hzP : z ∈ Pᗮ := P.toSubmodule.sub_starProjection_mem_orthogonal y
  have hzQ : z ∈ Q := Q.sub_mem hyQ (h.le (P.toSubmodule.starProjection_apply_mem y))
  have hz0 : z ≠ 0 := fun h0 ↦ hyP (sub_eq_zero.mp h0 ▸ P.toSubmodule.starProjection_apply_mem y)
  refine ⟨(‖z‖⁻¹ : 𝕜) • z, Q.smul_mem _ hzQ, Pᗮ.smul_mem _ hzP, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]

end OrthogonalLattice

/-! ### Orthogonal Projection Operator API and Order Isomorphism -/

section ProjectionAPI

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {K₁ K₂ : ClosedSubmodule 𝕜 H}

/-- The orthogonal projection operator `H →L[𝕜] H` onto a closed subspace `K`. -/
noncomputable def proj (K : ClosedSubmodule 𝕜 H) : H →L[𝕜] H := K.toSubmodule.starProjection

lemma proj_def (K : ClosedSubmodule 𝕜 H) : K.proj = K.toSubmodule.starProjection := rfl

/-- The orthogonal projection `K.proj` is a $*$-projection in `H →L[𝕜] H`. -/
theorem isStarProjection_proj (K : ClosedSubmodule 𝕜 H) : IsStarProjection K.proj :=
  isStarProjection_starProjection

@[simp] lemma proj_idem (K : ClosedSubmodule 𝕜 H) : K.proj * K.proj = K.proj :=
  (isStarProjection_proj K).isIdempotentElem.eq

@[simp, grind =] lemma proj_apply_idem (K : ClosedSubmodule 𝕜 H) (x : H) :
    K.proj (K.proj x) = K.proj x := DFunLike.congr_fun K.proj_idem x

lemma proj_selfAdjoint (K : ClosedSubmodule 𝕜 H) : IsSelfAdjoint K.proj :=
  (isStarProjection_proj K).isSelfAdjoint

@[simp] lemma star_proj (K : ClosedSubmodule 𝕜 H) : star K.proj = K.proj :=
  K.proj_selfAdjoint.star_eq

lemma inner_proj_left_eq_right (K : ClosedSubmodule 𝕜 H) (x y : H) :
    ⟪K.proj x, y⟫_𝕜 = ⟪x, K.proj y⟫_𝕜 := K.toSubmodule.inner_starProjection_left_eq_right x y

@[simp] lemma proj_apply_mem (K : ClosedSubmodule 𝕜 H) (x : H) : K.proj x ∈ K :=
  K.toSubmodule.starProjection_apply_mem x

@[simp] lemma proj_range (K : ClosedSubmodule 𝕜 H) : K.proj.range = K.toSubmodule :=
  K.toSubmodule.range_starProjection

@[simp] lemma proj_ker (K : ClosedSubmodule 𝕜 H) : K.proj.ker = Kᗮ.toSubmodule :=
  K.toSubmodule.ker_starProjection

/-- The map `K ↦ K.proj` from `ClosedSubmodule 𝕜 H` to `H →L[𝕜] H` is injective. -/
theorem proj_injective : Function.Injective (ClosedSubmodule.proj (𝕜 := 𝕜) (H := H)) :=
  fun K₁ K₂ h ↦ ClosedSubmodule.toSubmodule_injective (by rw [← K₁.proj_range, ← K₂.proj_range, h])

@[simp, grind =] lemma proj_eq_iff : K₁.proj = K₂.proj ↔ K₁ = K₂ := proj_injective.eq_iff

@[simp] lemma proj_bot : (⊥ : ClosedSubmodule 𝕜 H).proj = 0 := Submodule.starProjection_bot

@[simp] lemma proj_top : (⊤ : ClosedSubmodule 𝕜 H).proj = 1 := Submodule.starProjection_top'

@[simp] lemma proj_orthogonal (K : ClosedSubmodule 𝕜 H) : Kᗮ.proj = 1 - K.proj :=
  K.toSubmodule.starProjection_orthogonal

@[grind =] lemma proj_orthogonal_apply (K : ClosedSubmodule 𝕜 H) (x : H) :
    Kᗮ.proj x = x - K.proj x := by simp [proj_orthogonal]

@[simp] lemma proj_apply_eq_self_iff (K : ClosedSubmodule 𝕜 H) {x : H} :
    K.proj x = x ↔ x ∈ K := K.toSubmodule.starProjection_eq_self_iff

@[simp] lemma proj_apply_eq_zero_iff (K : ClosedSubmodule 𝕜 H) {x : H} :
    K.proj x = 0 ↔ x ∈ Kᗮ := K.toSubmodule.starProjection_apply_eq_zero_iff

lemma proj_apply_eq_zero_iff_proj_orthogonal_eq_self (K : ClosedSubmodule 𝕜 H) {x : H} :
    K.proj x = 0 ↔ Kᗮ.proj x = x := by rw [proj_apply_eq_zero_iff, proj_apply_eq_self_iff]

/-- Inclusion `K₁ ≤ K₂` is equivalent to left absorption `K₁.proj * K₂.proj = K₁.proj`. -/
theorem proj_le_iff_mul_eq_left : K₁ ≤ K₂ ↔ K₁.proj * K₂.proj = K₁.proj := by
  rw [← StarProjection.projLe_iff, ← ClosedSubmodule.toSubmodule_le_toSubmodule, proj_def,
    proj_def, Submodule.projLe_starProjection_iff]

/-- Inclusion `K₁ ≤ K₂` is equivalent to right absorption `K₂.proj * K₁.proj = K₁.proj`. -/
theorem proj_le_iff_mul_eq_right : K₁ ≤ K₂ ↔ K₂.proj * K₁.proj = K₁.proj := by
  rw [proj_le_iff_mul_eq_left, ← StarProjection.projLe_iff,
    StarProjection.projLe_iff_mul_eq_right (isStarProjection_proj K₁) (isStarProjection_proj K₂)]

lemma norm_proj_le (K : ClosedSubmodule 𝕜 H) : ‖K.proj‖ ≤ 1 := K.toSubmodule.starProjection_norm_le

lemma norm_proj_apply_le (K : ClosedSubmodule 𝕜 H) (x : H) : ‖K.proj x‖ ≤ ‖x‖ :=
  K.toSubmodule.norm_starProjection_apply_le x

/-- Inclusion `K₁ ≤ K₂` is equivalent to `‖K₁.proj x‖ ≤ ‖K₂.proj x‖` for all `x : H`. -/
theorem proj_le_iff_norm_apply_le : K₁ ≤ K₂ ↔ ∀ x : H, ‖K₁.proj x‖ ≤ ‖K₂.proj x‖ := by
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← DFunLike.congr_fun (proj_le_iff_mul_eq_left.mp h) x]; exact norm_proj_apply_le K₁ _
  · exact (K₂.toSubmodule.mem_iff_norm_starProjection x).mpr (le_antisymm (norm_proj_apply_le K₂ x)
      (show ‖x‖ ≤ ‖K₂.proj x‖ by simpa only [(proj_apply_eq_self_iff K₁).mpr hx] using h x))

/-- If `K₁ ≤ K₂`, then `K₂.proj - K₁.proj` is a $*$-projection. -/
theorem proj_sub_proj_isStarProjection_of_le (h : K₁ ≤ K₂) :
    IsStarProjection (K₂.proj - K₁.proj) :=
  StarProjection.ProjLe.isStarProjection_sub (isStarProjection_proj K₁) (isStarProjection_proj K₂)
    (proj_le_iff_mul_eq_left.mp h)

lemma proj_mul_proj_eq_left_of_le (h : K₁ ≤ K₂) : K₁.proj * K₂.proj = K₁.proj :=
  proj_le_iff_mul_eq_left.mp h

lemma proj_mul_proj_eq_right_of_le (h : K₁ ≤ K₂) : K₂.proj * K₁.proj = K₁.proj :=
  proj_le_iff_mul_eq_right.mp h

/-- Orthogonality of projections `K₁.proj * K₂.proj = 0` holds iff `K₁ ≤ K₂ᗮ`. -/
theorem proj_mul_proj_eq_zero_iff : K₁.proj * K₂.proj = 0 ↔ K₁ ≤ K₂ᗮ :=
  Submodule.starProjection_mul_starProjection_eq_zero_iff

lemma proj_orthogonal_mul_proj_eq_zero_of_le (h : K₁ ≤ K₂) : K₂ᗮ.proj * K₁.proj = 0 :=
  proj_mul_proj_eq_zero_iff.mpr (ClosedSubmodule.orthogonal_le h)

lemma proj_mul_proj_orthogonal_eq_zero_of_le (h : K₁ ≤ K₂) : K₁.proj * K₂ᗮ.proj = 0 := by
  rw [proj_mul_proj_eq_zero_iff, ClosedSubmodule.orthogonal_orthogonal_eq]; exact h

/-- `K.proj * T = 0` holds if and only if the range of `T` is contained in `Kᗮ`. -/
theorem proj_mul_eq_zero_iff_range_le_orthogonal (K : ClosedSubmodule 𝕜 H) (T : H →L[𝕜] H) :
    K.proj * T = 0 ↔ T.range ≤ Kᗮ.toSubmodule :=
  ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ (proj_apply_eq_zero_iff K).mp (DFunLike.congr_fun h x),
    fun h ↦ ContinuousLinearMap.ext fun x ↦ (proj_apply_eq_zero_iff K).mpr (h ⟨x, rfl⟩)⟩

/-- `T * K.proj = 0` holds if and only if `K` is contained in `T.ker`. -/
theorem mul_proj_eq_zero_iff_le_ker (K : ClosedSubmodule 𝕜 H) (T : H →L[𝕜] H) :
    T * K.proj = 0 ↔ K.toSubmodule ≤ T.ker := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun x ↦ h (proj_apply_mem K x)⟩
  have hx' : T (K.proj x) = 0 := DFunLike.congr_fun h x
  rwa [(proj_apply_eq_self_iff K).mpr hx] at hx'

/-- Closed range of an orthogonal projection in `StarProjection.starProjectionSet (H →L[𝕜] H)`. -/
def ofStarProjection (p : StarProjection.starProjectionSet (H →L[𝕜] H)) : ClosedSubmodule 𝕜 H :=
  ⟨p.val.range, ContinuousLinearMap.IsIdempotentElem.isClosed_range p.property.isIdempotentElem⟩

@[simp] lemma toSubmodule_ofStarProjection (p : StarProjection.starProjectionSet (H →L[𝕜] H)) :
    (ofStarProjection p).toSubmodule = p.val.range := rfl

@[simp] lemma proj_ofStarProjection (p : StarProjection.starProjectionSet (H →L[𝕜] H)) :
    (ofStarProjection p).proj = p.val := by
  obtain ⟨_, hp⟩ := isStarProjection_iff_eq_starProjection_range.mp p.property; exact hp.symm

/-- Canonical order isomorphism between `ClosedSubmodule 𝕜 H` and
`StarProjection.starProjectionSet (H →L[𝕜] H)` under `StarProjection.starProjectionPartialOrder`. -/
noncomputable def projOrderIso :
    @OrderIso (ClosedSubmodule 𝕜 H) (StarProjection.starProjectionSet (H →L[𝕜] H))
      _ (StarProjection.starProjectionPartialOrder (H →L[𝕜] H)).toLE :=
  let _ : PartialOrder (StarProjection.starProjectionSet (H →L[𝕜] H)) :=
    StarProjection.starProjectionPartialOrder (H →L[𝕜] H)
  { toFun := fun K ↦ ⟨K.proj, isStarProjection_proj K⟩
    invFun := ofStarProjection
    left_inv := fun K ↦ ClosedSubmodule.toSubmodule_injective K.proj_range
    right_inv := fun p ↦ Subtype.ext (proj_ofStarProjection p)
    map_rel_iff' := fun {_ _} ↦ proj_le_iff_mul_eq_left.symm }

@[simp, grind =] lemma projOrderIso_apply (K : ClosedSubmodule 𝕜 H) :
    (projOrderIso K : H →L[𝕜] H) = K.proj := rfl

@[simp] lemma projOrderIso_toEquiv_symm_apply
    (p : StarProjection.starProjectionSet (H →L[𝕜] H)) :
    (projOrderIso.toEquiv.symm p) = ofStarProjection p := rfl

end ProjectionAPI

/-! ### Strong Operator Topology Embedding and Directed Projection Limits -/

section StrongOperatorTopology

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Embedding of `ClosedSubmodule 𝕜 H` into `H →Lₚₜ[𝕜] H` via its orthogonal projection. -/
noncomputable def toSOT (K : ClosedSubmodule 𝕜 H) : H →Lₚₜ[𝕜] H :=
  ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H K.proj

lemma toSOT_def (K : ClosedSubmodule 𝕜 H) :
    K.toSOT = ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H K.proj := rfl

@[simp, grind =] lemma toSOT_apply (K : ClosedSubmodule 𝕜 H) (x : H) : K.toSOT x = K.proj x := rfl

/-- The strong-operator-topology embedding `ClosedSubmodule.toSOT` is injective. -/
theorem toSOT_injective : Function.Injective (ClosedSubmodule.toSOT (𝕜 := 𝕜) (H := H)) :=
  fun _ _ h ↦ proj_injective (ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x)

@[simp, grind =] lemma toSOT_eq_iff {K₁ K₂ : ClosedSubmodule 𝕜 H} :
    K₁.toSOT = K₂.toSOT ↔ K₁ = K₂ := toSOT_injective.eq_iff

@[simp] lemma toSOT_bot : (⊥ : ClosedSubmodule 𝕜 H).toSOT = 0 := by
  rw [toSOT_def, proj_bot, map_zero]

lemma toSOT_orthogonal (K : ClosedSubmodule 𝕜 H) :
    Kᗮ.toSOT = (⊤ : ClosedSubmodule 𝕜 H).toSOT - K.toSOT := by
  simp only [toSOT_def, proj_orthogonal, map_sub, proj_top]

/-- Monotone directed-net SOT convergence of orthogonal projections to `(⨆ i, P i).proj`. -/
theorem tendsto_proj_iSup_of_directed {ι : Type*} [Preorder ι]
    {P : ι → ClosedSubmodule 𝕜 H} (hP : Monotone P) (x : H) :
    Tendsto (fun i ↦ (P i).proj x) atTop (𝓝 ((⨆ i, P i).proj x)) := by
  have hsub : (⨆ i, P i).toSubmodule = (⨆ i, (P i).toSubmodule).topologicalClosure :=
    ClosedSubmodule.toSubmodule_iSup P
  have hproj : (⨆ i, P i).proj x = (⨆ i, (P i).toSubmodule).topologicalClosure.starProjection x :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (by rw [← hsub]; exact (⨆ i, P i).toSubmodule.starProjection_apply_mem x)
      fun w hw ↦ (⨆ i, P i).toSubmodule.starProjection_inner_eq_zero x w (by rwa [hsub])).symm
  rw [hproj]
  exact Submodule.starProjection_tendsto_closure_iSup (fun i ↦ (P i).toSubmodule)
    (fun _ _ h ↦ hP h) x

/-- Monotone directed-net convergence in `H →Lₚₜ[𝕜] H` to `(⨆ i, P i).toSOT`. -/
theorem tendsto_toSOT_iSup_of_directed {ι : Type*} [Preorder ι]
    {P : ι → ClosedSubmodule 𝕜 H} (hP : Monotone P) :
    Tendsto (fun i ↦ (P i).toSOT) atTop (𝓝 ((⨆ i, P i).toSOT)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun x ↦ tendsto_proj_iSup_of_directed hP x

/-- Antitone directed-net SOT convergence of orthogonal projections to `(⨅ i, P i).proj`. -/
theorem tendsto_proj_iInf_of_directed {ι : Type*} [Preorder ι]
    {P : ι → ClosedSubmodule 𝕜 H} (hP : Antitone P) (x : H) :
    Tendsto (fun i ↦ (P i).proj x) atTop (𝓝 ((⨅ i, P i).proj x)) := by
  have h := tendsto_const_nhds (x := x) |>.sub
    (tendsto_proj_iSup_of_directed (P := fun i ↦ (P i)ᗮ)
      (fun _ _ h ↦ ClosedSubmodule.orthogonal_le (hP h)) x)
  simpa only [proj_orthogonal_apply, sub_sub_cancel, iSup_orthogonal] using h

/-- Antitone directed-net convergence in `H →Lₚₜ[𝕜] H` to `(⨅ i, P i).toSOT`. -/
theorem tendsto_toSOT_iInf_of_directed {ι : Type*} [Preorder ι]
    {P : ι → ClosedSubmodule 𝕜 H} (hP : Antitone P) :
    Tendsto (fun i ↦ (P i).toSOT) atTop (𝓝 ((⨅ i, P i).toSOT)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun x ↦ tendsto_proj_iInf_of_directed hP x

/-- Sequential monotone SOT convergence of orthogonal projections to `(⨆ n, P n).proj`. -/
theorem tendsto_proj_iSup {P : ℕ → ClosedSubmodule 𝕜 H} (hP : Monotone P) (x : H) :
    Tendsto (fun n ↦ (P n).proj x) atTop (𝓝 ((⨆ n, P n).proj x)) :=
  tendsto_proj_iSup_of_directed hP x

/-- Sequential antitone SOT convergence of orthogonal projections to `(⨅ n, P n).proj`. -/
theorem tendsto_proj_iInf {P : ℕ → ClosedSubmodule 𝕜 H} (hP : Antitone P) (x : H) :
    Tendsto (fun n ↦ (P n).proj x) atTop (𝓝 ((⨅ n, P n).proj x)) :=
  tendsto_proj_iInf_of_directed hP x

/-- Sequential monotone SOT convergence in `H →Lₚₜ[𝕜] H` to `(⨆ n, P n).toSOT`. -/
theorem tendsto_toSOT_iSup {P : ℕ → ClosedSubmodule 𝕜 H} (hP : Monotone P) :
    Tendsto (fun n ↦ (P n).toSOT) atTop (𝓝 ((⨆ n, P n).toSOT)) :=
  tendsto_toSOT_iSup_of_directed hP

/-- Sequential antitone SOT convergence in `H →Lₚₜ[𝕜] H` to `(⨅ n, P n).toSOT`. -/
theorem tendsto_toSOT_iInf {P : ℕ → ClosedSubmodule 𝕜 H} (hP : Antitone P) :
    Tendsto (fun n ↦ (P n).toSOT) atTop (𝓝 ((⨅ n, P n).toSOT)) :=
  tendsto_toSOT_iInf_of_directed hP

end StrongOperatorTopology

end ClosedSubmodule

/-! ### Subspace Lattices, Nests, Predecessor/Successor Projections, and Continuous Nests -/

namespace SubspaceLattice

section Core

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L L₁ L₂ S : Set (ClosedSubmodule 𝕜 H)} {P Q : ClosedSubmodule 𝕜 H}

/-- A **subspace lattice** on a Hilbert space $H$ is a set of closed subspaces containing `⊥` and
`⊤`, closed under arbitrary suprema and infima, and closed in the strong operator topology. -/
def IsSubspaceLattice (L : Set (ClosedSubmodule 𝕜 H)) : Prop :=
  ⊥ ∈ L ∧ ⊤ ∈ L ∧ (∀ S ⊆ L, sSup S ∈ L) ∧ (∀ S ⊆ L, sInf S ∈ L) ∧
    IsClosed (ClosedSubmodule.toSOT '' L)

lemma isSubspaceLattice_def (L : Set (ClosedSubmodule 𝕜 H)) :
    IsSubspaceLattice L = (⊥ ∈ L ∧ ⊤ ∈ L ∧ (∀ S ⊆ L, sSup S ∈ L) ∧ (∀ S ⊆ L, sInf S ∈ L) ∧
      IsClosed (ClosedSubmodule.toSOT '' L)) := rfl

@[grind =] lemma isSubspaceLattice_iff :
    IsSubspaceLattice L ↔ ⊥ ∈ L ∧ ⊤ ∈ L ∧ (∀ S ⊆ L, sSup S ∈ L) ∧ (∀ S ⊆ L, sInf S ∈ L) ∧
      IsClosed (ClosedSubmodule.toSOT '' L) := Iff.rfl

lemma IsSubspaceLattice.bot_mem (hL : IsSubspaceLattice L) : ⊥ ∈ L := hL.1

lemma IsSubspaceLattice.top_mem (hL : IsSubspaceLattice L) : ⊤ ∈ L := hL.2.1

lemma IsSubspaceLattice.sSup_mem (hL : IsSubspaceLattice L) (hS : S ⊆ L) : sSup S ∈ L :=
  hL.2.2.1 S hS

lemma IsSubspaceLattice.sInf_mem (hL : IsSubspaceLattice L) (hS : S ⊆ L) : sInf S ∈ L :=
  hL.2.2.2.1 S hS

lemma IsSubspaceLattice.isClosed_toSOT_image (hL : IsSubspaceLattice L) :
    IsClosed (ClosedSubmodule.toSOT '' L) := hL.2.2.2.2

lemma IsSubspaceLattice.sup_mem (hL : IsSubspaceLattice L) (hP : P ∈ L) (hQ : Q ∈ L) :
    P ⊔ Q ∈ L := by simpa only [sSup_pair] using hL.sSup_mem (Set.pair_subset hP hQ)

lemma IsSubspaceLattice.inf_mem (hL : IsSubspaceLattice L) (hP : P ∈ L) (hQ : Q ∈ L) :
    P ⊓ Q ∈ L := by simpa only [sInf_pair] using hL.sInf_mem (Set.pair_subset hP hQ)

lemma IsSubspaceLattice.iSup_mem (hL : IsSubspaceLattice L) {ι : Sort*}
    {f : ι → ClosedSubmodule 𝕜 H} (hf : ∀ i, f i ∈ L) : (⨆ i, f i) ∈ L :=
  hL.sSup_mem (Set.range_subset_iff.mpr hf)

lemma IsSubspaceLattice.iInf_mem (hL : IsSubspaceLattice L) {ι : Sort*}
    {f : ι → ClosedSubmodule 𝕜 H} (hf : ∀ i, f i ∈ L) : (⨅ i, f i) ∈ L :=
  hL.sInf_mem (Set.range_subset_iff.mpr hf)

lemma IsSubspaceLattice.biSup_mem (hL : IsSubspaceLattice L) {ι : Type*} {p : ι → Prop}
    {f : ι → ClosedSubmodule 𝕜 H} (hf : ∀ i, p i → f i ∈ L) : (⨆ i, ⨆ (_ : p i), f i) ∈ L :=
  hL.iSup_mem fun i ↦ hL.iSup_mem fun hi ↦ hf i hi

lemma IsSubspaceLattice.biInf_mem (hL : IsSubspaceLattice L) {ι : Type*} {p : ι → Prop}
    {f : ι → ClosedSubmodule 𝕜 H} (hf : ∀ i, p i → f i ∈ L) : (⨅ i, ⨅ (_ : p i), f i) ∈ L :=
  hL.iInf_mem fun i ↦ hL.iInf_mem fun hi ↦ hf i hi

/-- Bundle a subspace lattice as a Mathlib `CompleteSublattice (ClosedSubmodule 𝕜 H)`. -/
def IsSubspaceLattice.toCompleteSublattice (hL : IsSubspaceLattice L) :
    CompleteSublattice (ClosedSubmodule 𝕜 H) :=
  CompleteSublattice.mk' L (fun _ hS ↦ hL.sSup_mem hS) (fun _ hS ↦ hL.sInf_mem hS)

@[simp, grind =] lemma mem_toCompleteSublattice_iff (hL : IsSubspaceLattice L) :
    P ∈ hL.toCompleteSublattice ↔ P ∈ L := Iff.rfl

private lemma sSup_mem_of_sup_isClosed_toSOT (hbot : ⊥ ∈ L)
    (hsup : ∀ P ∈ L, ∀ Q ∈ L, P ⊔ Q ∈ L) (hclosed : IsClosed (ClosedSubmodule.toSOT '' L))
    (hS : S ⊆ L) : sSup S ∈ L := by
  classical
  let f : Finset S → ClosedSubmodule 𝕜 H := fun F ↦ ⨆ p ∈ F, p.val
  have hf_mem : ∀ F : Finset S, f F ∈ L := fun F ↦ Finset.induction_on F (by simpa [f] using hbot)
    fun a F _ ih ↦ by
      have hstep : f (insert a F) = a.val ⊔ f F :=
        le_antisymm (iSup₂_le fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ le_sup_left)
            fun hpF ↦ le_sup_of_le_right (le_biSup (fun q : S ↦ q.val) hpF))
          (sup_le (le_biSup (fun q : S ↦ q.val) (Finset.mem_insert_self a F))
            (biSup_mono (Finset.subset_insert a F)))
      rw [hstep]; exact hsup a.val (hS a.property) (f F) ih
  have hf_sup : ⨆ F : Finset S, f F = sSup S :=
    le_antisymm (iSup_le fun _ ↦ iSup₂_le fun a _ ↦ le_sSup a.property)
      (sSup_le fun P hP ↦ le_iSup_of_le ({⟨P, hP⟩} : Finset S)
        (le_biSup (fun q : S ↦ q.val) (Finset.mem_singleton_self ⟨P, hP⟩)))
  have htend : Tendsto (fun F : Finset S ↦ (f F).toSOT) atTop (𝓝 ((sSup S).toSOT)) := by
    rw [← hf_sup]; exact ClosedSubmodule.tendsto_toSOT_iSup_of_directed fun _ _ hF ↦ biSup_mono hF
  obtain ⟨R, hRL, hReq⟩ :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall fun F ↦ ⟨f F, hf_mem F, rfl⟩)
  exact (ClosedSubmodule.toSOT_injective hReq) ▸ hRL

/-- A set of closed subspaces is a subspace lattice if and only if it contains `⊥` and `⊤`, is
closed under binary joins and meets, and has strongly closed projection image. -/
theorem isSubspaceLattice_iff_lattice_and_isClosed_toSOT :
    IsSubspaceLattice L ↔ ⊥ ∈ L ∧ ⊤ ∈ L ∧ (∀ P ∈ L, ∀ Q ∈ L, P ⊔ Q ∈ L ∧ P ⊓ Q ∈ L) ∧
      IsClosed (ClosedSubmodule.toSOT '' L) := by
  refine ⟨fun hL ↦ ⟨hL.bot_mem, hL.top_mem, fun _ hP _ hQ ↦ ⟨hL.sup_mem hP hQ, hL.inf_mem hP hQ⟩,
    hL.isClosed_toSOT_image⟩, fun ⟨hbot, htop, hlat, hclosed⟩ ↦ ⟨hbot, htop,
      fun _ hS ↦ sSup_mem_of_sup_isClosed_toSOT hbot (fun P hP Q hQ ↦ (hlat P hP Q hQ).1)
        hclosed hS, fun S hS ↦ ?_, hclosed⟩⟩
  let L' : Set (ClosedSubmodule 𝕜 H) := (fun K : ClosedSubmodule 𝕜 H ↦ Kᗮ) '' L
  have hbot' : ⊥ ∈ L' := ⟨⊤, htop, ClosedSubmodule.top_orthogonal_eq_bot⟩
  have hsup' : ∀ P ∈ L', ∀ Q ∈ L', P ⊔ Q ∈ L' := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact ⟨P ⊓ Q, (hlat P hP Q hQ).2, (ClosedSubmodule.sup_orthogonal P Q).symm⟩
  have hclosed' : IsClosed (ClosedSubmodule.toSOT '' L') := by
    have hEq : ClosedSubmodule.toSOT '' L' =
        (fun T : H →Lₚₜ[𝕜] H ↦ (⊤ : ClosedSubmodule 𝕜 H).toSOT - T) ⁻¹'
          (ClosedSubmodule.toSOT '' L) := by
      ext T; refine ⟨fun ⟨_, ⟨Q, hQL, rfl⟩, hQT⟩ ↦ ⟨Q, hQL, ?_⟩,
        fun ⟨Q, hQL, hQT⟩ ↦ ⟨Qᗮ, ⟨Q, hQL, rfl⟩, ?_⟩⟩
      · dsimp only; rw [← hQT, ClosedSubmodule.toSOT_orthogonal, sub_sub_cancel]
      · dsimp only at hQT; rw [ClosedSubmodule.toSOT_orthogonal, hQT, sub_sub_cancel]
    rw [hEq]; exact hclosed.preimage (continuous_const.sub continuous_id)
  have hmem' := sSup_mem_of_sup_isClosed_toSOT hbot' hsup' hclosed' (Set.image_mono hS)
  rw [ClosedSubmodule.sSup_image_orthogonal] at hmem'
  obtain ⟨R, hRL, hReq⟩ := hmem'; exact (ClosedSubmodule.orthogonal_injective hReq) ▸ hRL

private lemma le_of_eventually_le_toSOT {l : Filter (H →Lₚₜ[𝕜] H)} [l.NeBot]
    (hlim : l ≤ 𝓝 P.toSOT)
    (hev : ∀ᶠ S in l, ∃ R : ClosedSubmodule 𝕜 H, R ≤ Q ∧ R.toSOT = S) : P ≤ Q := by
  rw [ClosedSubmodule.proj_le_iff_mul_eq_left]; ext x
  have heq : (fun S : H →Lₚₜ[𝕜] H ↦ S (Q.proj x)) =ᶠ[l] (fun S ↦ S x) := by
    filter_upwards [hev] with S ⟨R, hRQ, hRS⟩
    subst hRS; exact DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_left_of_le hRQ) x
  exact tendsto_nhds_unique
    ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim (Q.proj x)).congr' heq)
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim x)

private lemma ge_of_eventually_ge_toSOT {l : Filter (H →Lₚₜ[𝕜] H)} [l.NeBot]
    (hlim : l ≤ 𝓝 P.toSOT)
    (hev : ∀ᶠ S in l, ∃ R : ClosedSubmodule 𝕜 H, Q ≤ R ∧ R.toSOT = S) : Q ≤ P := by
  rw [ClosedSubmodule.proj_le_iff_mul_eq_right]; ext x
  have heq : (fun S : H →Lₚₜ[𝕜] H ↦ S (Q.proj x)) =ᶠ[l] (fun _ ↦ Q.proj x) := by
    filter_upwards [hev] with S ⟨R, hQR, hRS⟩
    subst hRS; exact DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_right_of_le hQR) x
  exact tendsto_nhds_unique
    ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim (Q.proj x)).congr' heq)
    tendsto_const_nhds

/-- Every totally ordered complete sublattice of `ClosedSubmodule 𝕜 H` is automatically closed in
the strong operator topology, and hence is a subspace lattice. -/
theorem IsSubspaceLattice.of_isChain_complete (hSup : ∀ S ⊆ L, sSup S ∈ L)
    (hInf : ∀ S ⊆ L, sInf S ∈ L) (hchain : IsChain (· ≤ ·) L) : IsSubspaceLattice L := by
  refine ⟨by simpa only [sSup_empty] using hSup ∅ (Set.empty_subset L),
    by simpa only [sInf_empty] using hInf ∅ (Set.empty_subset L), hSup, hInf, ?_⟩
  rw [isClosed_iff_ultrafilter]; intro T u hu hmem
  have hstar_set : ClosedSubmodule.toSOT '' L ⊆
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
        {p : H →L[𝕜] H | IsStarProjection p} :=
    fun _ ⟨R, _, hR⟩ ↦ ⟨R.proj, ClosedSubmodule.isStarProjection_proj R, hR⟩
  rcases (isClosed_iff_ultrafilter.mp
      PointwiseConvergenceCLM.isClosed_image_toPointwiseConvergenceCLM_setOf_isStarProjection)
      T u hu (Filter.mem_of_superset hmem hstar_set) with ⟨p, hp, rfl⟩
  let P : ClosedSubmodule 𝕜 H := ClosedSubmodule.ofStarProjection ⟨p, hp⟩
  have hP_toSOT : P.toSOT =
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H p := by
    rw [ClosedSubmodule.toSOT_def, ClosedSubmodule.proj_ofStarProjection]
  rw [← hP_toSOT] at hu ⊢
  have hcomp : ∀ Q ∈ L, P ≤ Q ∨ Q ≤ P := fun Q hQ ↦
    ((Ultrafilter.union_mem_iff (f := u)).mp (Filter.mem_of_superset hmem
      (fun _ ⟨R, hRL, hR⟩ ↦ (hchain.total hRL hQ).elim (fun h ↦ Or.inl ⟨R, h, hR⟩)
        fun h ↦ Or.inr ⟨R, h, hR⟩ :
        ClosedSubmodule.toSOT '' L ⊆ {S | ∃ R : ClosedSubmodule 𝕜 H, R ≤ Q ∧ R.toSOT = S} ∪
          {S | ∃ R : ClosedSubmodule 𝕜 H, Q ≤ R ∧ R.toSOT = S}))).elim
      (fun hA ↦ Or.inl (le_of_eventually_le_toSOT hu hA))
      fun hB ↦ Or.inr (ge_of_eventually_ge_toSOT hu hB)
  let Pinf : ClosedSubmodule 𝕜 H := sSup {Q ∈ L | Q ≤ P}
  let Psup : ClosedSubmodule 𝕜 H := sInf {Q ∈ L | P ≤ Q}
  rcases (Ultrafilter.union_mem_iff (f := u)).mp (Filter.mem_of_superset hmem
    (fun _ ⟨R, hRL, hR⟩ ↦ (hcomp R hRL).elim (fun h ↦ Or.inr ⟨R, sInf_le ⟨hRL, h⟩, hR⟩)
      fun h ↦ Or.inl ⟨R, le_sSup ⟨hRL, h⟩, hR⟩ :
      ClosedSubmodule.toSOT '' L ⊆ {S | ∃ R : ClosedSubmodule 𝕜 H, R ≤ Pinf ∧ R.toSOT = S} ∪
        {S | ∃ R : ClosedSubmodule 𝕜 H, Psup ≤ R ∧ R.toSOT = S})) with hA' | hB'
  · have hP_eq : P = Pinf := le_antisymm (le_of_eventually_le_toSOT hu hA') (sSup_le fun _ h ↦ h.2)
    exact ⟨Pinf, hSup _ fun _ h ↦ h.1, congrArg ClosedSubmodule.toSOT hP_eq.symm⟩
  · have hP_eq : P = Psup := le_antisymm (le_sInf fun _ h ↦ h.2) (ge_of_eventually_ge_toSOT hu hB')
    exact ⟨Psup, hInf _ fun _ h ↦ h.1, congrArg ClosedSubmodule.toSOT hP_eq.symm⟩

/-- The full set `Set.univ` of all closed subspaces is a subspace lattice. -/
theorem isSubspaceLattice_univ : IsSubspaceLattice (Set.univ : Set (ClosedSubmodule 𝕜 H)) := by
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, ?_⟩
  have hEq : ClosedSubmodule.toSOT '' (Set.univ : Set (ClosedSubmodule 𝕜 H)) =
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
        {p : H →L[𝕜] H | IsStarProjection p} := by
    ext T; refine ⟨fun ⟨K, _, hK⟩ ↦ ⟨K.proj, ClosedSubmodule.isStarProjection_proj K, hK⟩,
      fun ⟨p, hp, hpT⟩ ↦ ⟨ClosedSubmodule.ofStarProjection ⟨p, hp⟩, Set.mem_univ _, ?_⟩⟩
    rw [ClosedSubmodule.toSOT_def, ClosedSubmodule.proj_ofStarProjection, hpT]
  rw [hEq]
  exact PointwiseConvergenceCLM.isClosed_image_toPointwiseConvergenceCLM_setOf_isStarProjection

/-- The trivial pair `{⊥, ⊤}` is a subspace lattice. -/
theorem isSubspaceLattice_pair_bot_top :
    IsSubspaceLattice ({⊥, ⊤} : Set (ClosedSubmodule 𝕜 H)) := by
  rw [isSubspaceLattice_iff_lattice_and_isClosed_toSOT]
  refine ⟨by simp, by simp, fun P hP Q hQ ↦ by rcases hP with rfl | rfl <;>
    rcases hQ with rfl | rfl <;> simp, (((Set.finite_singleton
      (⊤ : ClosedSubmodule 𝕜 H)).insert ⊥).image ClosedSubmodule.toSOT).isClosed⟩

/-- The intersection of two subspace lattices is a subspace lattice. -/
theorem IsSubspaceLattice.inter (h₁ : IsSubspaceLattice L₁) (h₂ : IsSubspaceLattice L₂) :
    IsSubspaceLattice (L₁ ∩ L₂) := by
  refine ⟨⟨h₁.bot_mem, h₂.bot_mem⟩, ⟨h₁.top_mem, h₂.top_mem⟩,
    fun _ hS ↦ ⟨h₁.sSup_mem (hS.trans Set.inter_subset_left),
      h₂.sSup_mem (hS.trans Set.inter_subset_right)⟩,
    fun _ hS ↦ ⟨h₁.sInf_mem (hS.trans Set.inter_subset_left),
      h₂.sInf_mem (hS.trans Set.inter_subset_right)⟩, ?_⟩
  rw [Set.image_inter ClosedSubmodule.toSOT_injective]
  exact h₁.isClosed_toSOT_image.inter h₂.isClosed_toSOT_image

/-- An arbitrary indexed intersection of subspace lattices is a subspace lattice. -/
theorem isSubspaceLattice_iInter {ι : Sort*} {L : ι → Set (ClosedSubmodule 𝕜 H)}
    (hL : ∀ i, IsSubspaceLattice (L i)) : IsSubspaceLattice (⋂ i, L i) := by
  refine ⟨Set.mem_iInter.mpr fun i ↦ (hL i).bot_mem, Set.mem_iInter.mpr fun i ↦ (hL i).top_mem,
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hL i).sSup_mem (hS.trans (Set.iInter_subset L i)),
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hL i).sInf_mem (hS.trans (Set.iInter_subset L i)), ?_⟩
  by_cases hne : Nonempty ι
  · have hEq : ClosedSubmodule.toSOT '' (⋂ i, L i) = ⋂ i, ClosedSubmodule.toSOT '' (L i) := by
      ext T
      refine ⟨fun ⟨K, hK, hKT⟩ ↦ Set.mem_iInter.mpr fun i ↦ ⟨K, Set.mem_iInter.mp hK i, hKT⟩,
        fun hT ↦ ?_⟩
      rcases hne with ⟨i₀⟩; rcases Set.mem_iInter.mp hT i₀ with ⟨K, _, hKT⟩
      refine ⟨K, Set.mem_iInter.mpr fun i ↦ ?_, hKT⟩
      rcases Set.mem_iInter.mp hT i with ⟨K', hK', hK'T⟩
      exact (ClosedSubmodule.toSOT_injective (hKT.trans hK'T.symm)) ▸ hK'
    rw [hEq]; exact isClosed_iInter fun i ↦ (hL i).isClosed_toSOT_image
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Set.iInter_of_empty L]; exact isSubspaceLattice_univ.isClosed_toSOT_image

end Core

/-! ### Orthogonal Dual Lattice, Nests, Predecessor/Successor Projections, and Continuous Nests -/

section PreHilbertDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {P Q : ClosedSubmodule 𝕜 H}

/-- The orthogonal dual set $\mathcal{L}^\perp = \{P^\perp : P \in \mathcal{L}\}$. -/
def perpSet (L : Set (ClosedSubmodule 𝕜 H)) : Set (ClosedSubmodule 𝕜 H) :=
  ClosedSubmodule.orthogonal '' L

lemma perpSet_def (L : Set (ClosedSubmodule 𝕜 H)) :
    perpSet L = ClosedSubmodule.orthogonal '' L := rfl

/-- The immediate predecessor projection $P_- = \bigvee \{Q \in \mathcal{L} : Q < P\}$. -/
noncomputable def predProj (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    ClosedSubmodule 𝕜 H := sSup {Q ∈ L | Q < P}

lemma predProj_def (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    predProj L P = sSup {Q ∈ L | Q < P} := rfl

/-- The immediate successor projection $P_+ = \bigwedge \{Q \in \mathcal{L} : P < Q\}$. -/
noncomputable def succProj (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    ClosedSubmodule 𝕜 H := sInf {Q ∈ L | P < Q}

lemma succProj_def (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    succProj L P = sInf {Q ∈ L | P < Q} := rfl

lemma predProj_le (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    predProj L P ≤ P := sSup_le fun _ h ↦ h.2.le

lemma le_succProj (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    P ≤ succProj L P := le_sInf fun _ h ↦ h.2.le

lemma le_predProj_of_lt (hQ : Q ∈ L) (hlt : Q < P) : Q ≤ predProj L P := le_sSup ⟨hQ, hlt⟩

lemma succProj_le_of_lt (hQ : Q ∈ L) (hlt : P < Q) : succProj L P ≤ Q := sInf_le ⟨hQ, hlt⟩

@[simp] lemma predProj_bot (L : Set (ClosedSubmodule 𝕜 H)) : predProj L ⊥ = ⊥ :=
  le_bot_iff.mp (predProj_le L ⊥)

@[simp] lemma succProj_top (L : Set (ClosedSubmodule 𝕜 H)) : succProj L ⊤ = ⊤ :=
  top_le_iff.mp (le_succProj L ⊤)

lemma predProj_lt_iff : predProj L P < P ↔ predProj L P ≠ P :=
  ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (predProj_le L P) hne⟩

lemma lt_succProj_iff : P < succProj L P ↔ P ≠ succProj L P :=
  ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (le_succProj L P) hne⟩

end PreHilbertDefs

section Nests

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {K P Q : ClosedSubmodule 𝕜 H}

@[simp, grind =] lemma mem_perpSet_iff : K ∈ perpSet L ↔ Kᗮ ∈ L :=
  ⟨fun ⟨_, hQL, hQ⟩ ↦ by rw [← hQ, ClosedSubmodule.orthogonal_orthogonal_eq]; exact hQL,
    fun hK ↦ ⟨Kᗮ, hK, ClosedSubmodule.orthogonal_orthogonal_eq K⟩⟩

@[grind =] lemma orthogonal_mem_perpSet_iff : Kᗮ ∈ perpSet L ↔ K ∈ L := by
  rw [mem_perpSet_iff, ClosedSubmodule.orthogonal_orthogonal_eq]

@[simp] lemma perpSet_perpSet (L : Set (ClosedSubmodule 𝕜 H)) : perpSet (perpSet L) = L := by
  ext K; simp

/-- The orthogonal dual `perpSet L` of a subspace lattice is a subspace lattice. -/
theorem IsSubspaceLattice.perpSet (hL : IsSubspaceLattice L) :
    IsSubspaceLattice (SubspaceLattice.perpSet L) := by
  refine ⟨by simpa only [mem_perpSet_iff, ClosedSubmodule.bot_orthogonal_eq_top] using hL.top_mem,
    by simpa only [mem_perpSet_iff, ClosedSubmodule.top_orthogonal_eq_bot] using hL.bot_mem,
    fun _ hS ↦ ?_, fun _ hS ↦ ?_, ?_⟩
  · rw [mem_perpSet_iff, ← ClosedSubmodule.sInf_image_orthogonal]
    exact hL.sInf_mem fun _ ⟨Q, hQS, hQeq⟩ ↦ hQeq ▸ (mem_perpSet_iff.mp (hS hQS))
  · rw [mem_perpSet_iff, ← ClosedSubmodule.sSup_image_orthogonal]
    exact hL.sSup_mem fun _ ⟨Q, hQS, hQeq⟩ ↦ hQeq ▸ (mem_perpSet_iff.mp (hS hQS))
  · have hEq : ClosedSubmodule.toSOT '' SubspaceLattice.perpSet L =
        (fun T : H →Lₚₜ[𝕜] H ↦ (⊤ : ClosedSubmodule 𝕜 H).toSOT - T) ⁻¹'
          (ClosedSubmodule.toSOT '' L) := by
      ext T; refine ⟨fun ⟨K, hK, hKT⟩ ↦ ⟨Kᗮ, mem_perpSet_iff.mp hK, ?_⟩,
        fun ⟨Q, hQL, hQeq⟩ ↦ ⟨Qᗮ, orthogonal_mem_perpSet_iff.mpr hQL, ?_⟩⟩
      · rw [ClosedSubmodule.toSOT_orthogonal, hKT]
      · rw [ClosedSubmodule.toSOT_orthogonal, hQeq, sub_sub_cancel]
    rw [hEq]; exact hL.isClosed_toSOT_image.preimage (continuous_const.sub continuous_id)

lemma IsSubspaceLattice.predProj_mem (hL : IsSubspaceLattice L) (P : ClosedSubmodule 𝕜 H) :
    predProj L P ∈ L := hL.sSup_mem fun _ h ↦ h.1

lemma IsSubspaceLattice.succProj_mem (hL : IsSubspaceLattice L) (P : ClosedSubmodule 𝕜 H) :
    succProj L P ∈ L := hL.sInf_mem fun _ h ↦ h.1

/-- Duality between `predProj` in `perpSet L` and `succProj` in `L`: `(Pᗮ)_- = (P_+)ᗮ`. -/
theorem predProj_orthogonal_perpSet (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    predProj (perpSet L) Pᗮ = (succProj L P)ᗮ := by
  rw [predProj_def, succProj_def, ← ClosedSubmodule.sSup_image_orthogonal]
  congr 1; ext Q
  refine ⟨fun ⟨hQL, hlt⟩ ↦ ⟨Qᗮ, ⟨mem_perpSet_iff.mp hQL, ?_⟩,
      ClosedSubmodule.orthogonal_orthogonal_eq Q⟩,
    fun ⟨R, ⟨hRL, hlt⟩, hRQ⟩ ↦ hRQ ▸ ⟨orthogonal_mem_perpSet_iff.mpr hRL,
      ClosedSubmodule.orthogonal_lt_orthogonal_iff.mpr hlt⟩⟩
  rwa [← ClosedSubmodule.orthogonal_lt_orthogonal_iff, ClosedSubmodule.orthogonal_orthogonal_eq]

/-- Duality between `succProj` in `perpSet L` and `predProj` in `L`: `(Pᗮ)_+ = (P_-)ᗮ`. -/
theorem succProj_orthogonal_perpSet (L : Set (ClosedSubmodule 𝕜 H)) (P : ClosedSubmodule 𝕜 H) :
    succProj (perpSet L) Pᗮ = (predProj L P)ᗮ := by
  apply ClosedSubmodule.orthogonal_injective; dsimp only
  rw [ClosedSubmodule.orthogonal_orthogonal_eq, ← predProj_orthogonal_perpSet, perpSet_perpSet,
    ClosedSubmodule.orthogonal_orthogonal_eq]

lemma predProj_orthogonal_lt_iff : predProj (perpSet L) Pᗮ < Pᗮ ↔ P < succProj L P := by
  rw [predProj_orthogonal_perpSet, ClosedSubmodule.orthogonal_lt_orthogonal_iff]

lemma predProj_orthogonal_eq_iff : predProj (perpSet L) Pᗮ = Pᗮ ↔ succProj L P = P := by
  rw [predProj_orthogonal_perpSet, ClosedSubmodule.orthogonal_eq_orthogonal_iff]

/-- A **nest** on a Hilbert space $H$ is a totally ordered subspace lattice. -/
def IsNest (L : Set (ClosedSubmodule 𝕜 H)) : Prop := IsSubspaceLattice L ∧ IsChain (· ≤ ·) L

lemma isNest_def (L : Set (ClosedSubmodule 𝕜 H)) :
    IsNest L = (IsSubspaceLattice L ∧ IsChain (· ≤ ·) L) := rfl

@[grind =] lemma isNest_iff : IsNest L ↔ IsSubspaceLattice L ∧ IsChain (· ≤ ·) L := Iff.rfl

lemma IsNest.isSubspaceLattice (hL : IsNest L) : IsSubspaceLattice L := hL.1

lemma IsNest.isChain (hL : IsNest L) : IsChain (· ≤ ·) L := hL.2

lemma IsNest.total (hL : IsNest L) (hP : P ∈ L) (hQ : Q ∈ L) : P ≤ Q ∨ Q ≤ P :=
  hL.isChain.total hP hQ

lemma IsNest.le_or_lt (hL : IsNest L) (hP : P ∈ L) (hQ : Q ∈ L) : P ≤ Q ∨ Q < P :=
  (hL.total hP hQ).elim Or.inl fun h ↦ (eq_or_lt_of_le h).elim (fun h' ↦ h' ▸ Or.inl le_rfl) Or.inr

lemma IsNest.le_of_predProj_lt (hL : IsNest L) (hP : P ∈ L) (hQ : Q ∈ L) (h : predProj L P < Q) :
    P ≤ Q :=
  (hL.le_or_lt hP hQ).elim id fun hlt ↦ absurd (le_predProj_of_lt hQ hlt) (not_le_of_gt h)

lemma IsNest.le_of_lt_succProj (hL : IsNest L) (hP : P ∈ L) (hQ : Q ∈ L) (h : Q < succProj L P) :
    Q ≤ P :=
  (hL.le_or_lt hQ hP).elim id fun hlt ↦ absurd (succProj_le_of_lt hQ hlt) (not_le_of_gt h)

/-- Any complete chain in `ClosedSubmodule 𝕜 H` is automatically a nest. -/
theorem isNest_of_complete_isChain (hSup : ∀ S ⊆ L, sSup S ∈ L) (hInf : ∀ S ⊆ L, sInf S ∈ L)
    (hchain : IsChain (· ≤ ·) L) : IsNest L :=
  ⟨IsSubspaceLattice.of_isChain_complete hSup hInf hchain, hchain⟩

/-- The trivial pair `{⊥, ⊤}` is a nest. -/
theorem isNest_pair_bot_top : IsNest ({⊥, ⊤} : Set (ClosedSubmodule 𝕜 H)) :=
  ⟨isSubspaceLattice_pair_bot_top, fun _ hP _ hQ _ ↦ by
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;> simp⟩

/-- The orthogonal dual `perpSet L` of a nest is a nest. -/
theorem IsNest.perpSet (hL : IsNest L) : IsNest (SubspaceLattice.perpSet L) :=
  ⟨hL.isSubspaceLattice.perpSet, fun _ hP _ hQ _ ↦
    (hL.total (mem_perpSet_iff.mp hP) (mem_perpSet_iff.mp hQ)).elim
      (fun h ↦ Or.inr (ClosedSubmodule.orthogonal_le_orthogonal_iff.mp h))
      fun h ↦ Or.inl (ClosedSubmodule.orthogonal_le_orthogonal_iff.mp h)⟩

/-- A **continuous nest** is a nest in which `predProj L P = P` for all `P ∈ L`. -/
def IsContinuousNest (L : Set (ClosedSubmodule 𝕜 H)) : Prop := IsNest L ∧ ∀ P ∈ L, predProj L P = P

lemma isContinuousNest_def (L : Set (ClosedSubmodule 𝕜 H)) :
    IsContinuousNest L = (IsNest L ∧ ∀ P ∈ L, predProj L P = P) := rfl

@[grind =] lemma isContinuousNest_iff :
    IsContinuousNest L ↔ IsNest L ∧ ∀ P ∈ L, predProj L P = P := Iff.rfl

lemma IsContinuousNest.isNest (hL : IsContinuousNest L) : IsNest L := hL.1

lemma IsContinuousNest.predProj_eq (hL : IsContinuousNest L) (hP : P ∈ L) : predProj L P = P :=
  hL.2 P hP

/-- In a continuous nest, `succProj L P = P` for every `P ∈ L`. -/
theorem IsContinuousNest.succProj_eq (hL : IsContinuousNest L) (hP : P ∈ L) : succProj L P = P := by
  by_contra hne
  have hlt : P < succProj L P := lt_of_le_of_ne (le_succProj L P) (Ne.symm hne)
  have hpred_le : predProj L (succProj L P) ≤ P :=
    sSup_le fun _ ⟨hRL, hRQ⟩ ↦ hL.isNest.le_of_lt_succProj hP hRL hRQ
  rw [hL.predProj_eq (hL.isNest.isSubspaceLattice.succProj_mem P)] at hpred_le
  exact not_le_of_gt hlt hpred_le

/-- A nest is continuous if and only if `succProj L P = P` for every `P ∈ L`. -/
theorem isContinuousNest_iff_succProj_eq :
    IsContinuousNest L ↔ IsNest L ∧ ∀ P ∈ L, succProj L P = P := by
  refine ⟨fun hL ↦ ⟨hL.isNest, fun _ hP ↦ hL.succProj_eq hP⟩, fun ⟨hL, hsucc⟩ ↦ ⟨hL, fun Q hQ ↦ ?_⟩⟩
  by_contra hne
  have hlt : predProj L Q < Q := lt_of_le_of_ne (predProj_le L Q) hne
  have hle_succ : Q ≤ succProj L (predProj L Q) :=
    le_sInf fun _ ⟨hRL, hPR⟩ ↦ hL.le_of_predProj_lt hQ hRL hPR
  rw [hsucc (predProj L Q) (hL.isSubspaceLattice.predProj_mem Q)] at hle_succ
  exact not_le_of_gt hlt hle_succ

/-- The orthogonal dual `perpSet L` of a continuous nest is a continuous nest. -/
theorem IsContinuousNest.perpSet (hL : IsContinuousNest L) :
    IsContinuousNest (SubspaceLattice.perpSet L) := ⟨hL.isNest.perpSet, fun P hP ↦ by
  simpa only [ClosedSubmodule.orthogonal_orthogonal_eq, hL.succProj_eq (mem_perpSet_iff.mp hP)]
    using predProj_orthogonal_perpSet L Pᗮ⟩

/-- A continuous nest is order-dense: whenever `P < Q` in `L`, `∃ R ∈ L, P < R ∧ R < Q`. -/
theorem IsContinuousNest.exists_strict_between (hL : IsContinuousNest L)
    (hP : P ∈ L) (hQ : Q ∈ L) (hlt : P < Q) : ∃ R ∈ L, P < R ∧ R < Q := by
  by_contra hall; push Not at hall
  have hle : predProj L Q ≤ P := sSup_le fun R ⟨hRL, hRQ⟩ ↦
    (hL.isNest.le_or_lt hRL hP).elim id fun hPR ↦ absurd hRQ (hall R hRL hPR)
  rw [hL.predProj_eq hQ] at hle; exact not_le_of_gt hlt hle

/-- A nest is continuous if and only if it is order-dense (`P < Q → ∃ R ∈ L, P < R ∧ R < Q`). -/
theorem isContinuousNest_iff_dense :
    IsContinuousNest L ↔ IsNest L ∧ ∀ P ∈ L, ∀ Q ∈ L, P < Q → ∃ R ∈ L, P < R ∧ R < Q := by
  refine ⟨fun hL ↦ ⟨hL.isNest, fun _ hP _ hQ hlt ↦ hL.exists_strict_between hP hQ hlt⟩,
    fun ⟨hL, hdense⟩ ↦ ⟨hL, fun Q hQ ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨R, hRL, hPR, hRQ⟩ := hdense _ (hL.isSubspaceLattice.predProj_mem Q) Q hQ
    (lt_of_le_of_ne (predProj_le L Q) hne)
  exact not_le_of_gt hPR (le_predProj_of_lt hRL hRQ)

end Nests

/-! ### Buhagiar–Chetcuti–Weber Countable Cofinality on Separable Hilbert Spaces -/

section CountableCofinality

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma dist_proj_antitone {K₁ K₂ : ClosedSubmodule 𝕜 H} (h : K₁ ≤ K₂) (y : H) :
    dist (K₂.proj y) y ≤ dist (K₁.proj y) y := by
  rw [dist_comm, dist_comm (K₁.proj y), ClosedSubmodule.proj_def, ClosedSubmodule.proj_def,
    Submodule.dist_starProjection_eq_infDist, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_infDist_of_subset h ⟨0, K₁.zero_mem⟩

private lemma exists_lt_dist_proj_of_predProj_eq {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsNest L)
    {P : ClosedSubmodule 𝕜 H} (hbot : ⊥ < P) (hpred : predProj L P = P)
    {y : H} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q ∈ L, Q < P ∧ dist (Q.proj y) y < ε := by
  let S : Set (ClosedSubmodule 𝕜 H) := {Q ∈ L | Q < P}
  have : Nonempty S := ⟨⟨⊥, hL.isSubspaceLattice.bot_mem, hbot⟩⟩
  have : IsDirectedOrder S := ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦
    (hL.total hA.1 hB.1).elim (fun h ↦ ⟨⟨B, hB⟩, h, le_rfl⟩) fun h ↦ ⟨⟨A, hA⟩, le_rfl, h⟩⟩
  have hsup : ⨆ q : S, q.val = P := by rw [← hpred, predProj_def, sSup_eq_iSup']
  have htend : Tendsto (fun q : S ↦ q.val.proj y) atTop (𝓝 y) := by
    have h := ClosedSubmodule.tendsto_proj_iSup_of_directed (P :=
        fun q : S ↦ q.val) (fun _ _ h ↦ h) y
    rwa [hsup, (ClosedSubmodule.proj_apply_eq_self_iff P).mpr hy] at h
  obtain ⟨⟨Q, hQL, hQP⟩, hdist⟩ := ((Metric.tendsto_nhds.mp htend) ε hε).exists
  exact ⟨Q, hQL, hQP, hdist⟩

/-- **Buhagiar–Chetcuti–Weber countable cofinality**: in a nest `L` on a separable Hilbert space,
every nonzero element `P` satisfying `predProj L P = P` (which automatically belongs to `L`) is
the supremum of a strictly increasing sequence `Q : ℕ → ClosedSubmodule 𝕜 H` in `L` with
`Q n < P` for all `n`. -/
theorem IsNest.exists_strictMono_iSup_eq_of_predProj_eq [SeparableSpace H]
    {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsNest L) {P : ClosedSubmodule 𝕜 H}
    (hbot : ⊥ < P) (hpred : predProj L P = P) :
    ∃ Q : ℕ → ClosedSubmodule 𝕜 H,
      (∀ n, Q n ∈ L) ∧ StrictMono Q ∧ (∀ n, Q n < P) ∧ ⨆ n, Q n = P := by
  have : Nonempty P := ⟨⟨0, P.zero_mem⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq P
  have hstep : ∀ (n : ℕ) (Q : ClosedSubmodule 𝕜 H), Q ∈ L → Q < P →
      ∃ Q' ∈ L, Q < Q' ∧ Q' < P ∧
        ∀ k ≤ n, dist (Q'.proj (d k : H)) (d k : H) < 1 / (n + 1 : ℝ) := by
    intro n Q hQL hQP
    have hgt : ∃ R₀ ∈ L, Q < R₀ ∧ R₀ < P := by
      by_contra hall; push Not at hall
      have hle : predProj L P ≤ Q := sSup_le fun R ⟨hRL, hRP⟩ ↦
        (hL.le_or_lt hRL hQL).elim id fun hQR ↦ absurd hRP (hall R hRL hQR)
      exact not_le_of_gt hQP (hpred ▸ hle)
    obtain ⟨R₀, hR₀L, hQR₀, hR₀P⟩ := hgt
    have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    choose R hRL hRP hRdist using
      fun k : Fin (n + 1) ↦ exists_lt_dist_proj_of_predProj_eq hL hbot hpred (d k).property hε
    let F : Finset (Fin (n + 1)) := Finset.univ
    have hchain_sup : ∀ s : Finset (Fin (n + 1)), R₀ ⊔ s.sup R ∈ L ∧ R₀ ⊔ s.sup R < P := fun s ↦
      Finset.induction_on s (by simpa using ⟨hR₀L, hR₀P⟩) fun a s _ ih ↦ by
        rw [Finset.sup_insert, sup_left_comm]
        rcases hL.total (hRL a) ih.1 with hle | hle
        · rw [sup_eq_right.mpr hle]; exact ih
        · rw [sup_eq_left.mpr hle]; exact ⟨hRL a, hRP a⟩
    refine ⟨R₀ ⊔ F.sup R, (hchain_sup F).1, lt_of_lt_of_le hQR₀ le_sup_left,
      (hchain_sup F).2, fun k hk ↦ ?_⟩
    have hRk_le : R ⟨k, Nat.lt_succ_of_le hk⟩ ≤ R₀ ⊔ F.sup R :=
      le_trans (Finset.le_sup (f := R) (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))))
        le_sup_right
    exact lt_of_le_of_lt (dist_proj_antitone hRk_le (d k : H)) (hRdist ⟨k, Nat.lt_succ_of_le hk⟩)
  have hbase : ∃ Q₀ ∈ L, Q₀ < P ∧ dist (Q₀.proj (d 0 : H)) (d 0 : H) < 1 := by
    simpa only [Nat.cast_zero, zero_add, div_one] using
      exists_lt_dist_proj_of_predProj_eq hL hbot hpred (d 0).property zero_lt_one
  let State := {Q : ClosedSubmodule 𝕜 H // Q ∈ L ∧ Q < P}
  let seq : ℕ → State := Nat.rec ⟨hbase.choose, hbase.choose_spec.1, hbase.choose_spec.2.1⟩
    fun n prev ↦
      let h := hstep (n + 1) prev.val prev.property.1 prev.property.2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2.1⟩
  have hseq_lt : ∀ n, (seq n).val < (seq (n + 1)).val := fun n ↦
    (hstep (n + 1) (seq n).val (seq n).property.1 (seq n).property.2).choose_spec.2.1
  have hseq_dist : ∀ n k, k ≤ n →
      dist ((seq n).val.proj (d k : H)) (d k : H) < 1 / (n + 1 : ℝ) := by
    intro n; cases n with
    | zero => intro k hk; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
              simpa [seq] using hbase.choose_spec.2.2
    | succ m => intro k hk
                simpa [seq] using
                  (hstep (m + 1) (seq m).val (seq m).property.1
                      (seq m).property.2).choose_spec.2.2.2 k hk
  refine ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property.1, strictMono_nat_of_lt_succ hseq_lt,
    fun n ↦ (seq n).property.2, le_antisymm (iSup_le fun n ↦ (seq n).property.2.le) fun y hy ↦ ?_⟩
  have hclosed_pre : IsClosed ((Subtype.val : P → H) ⁻¹'
      ((⨆ n, (seq n).val : ClosedSubmodule 𝕜 H) : Set H)) :=
    (⨆ n, (seq n).val).isClosed.preimage continuous_subtypeVal
  have hrange_sub : Set.range d ⊆
      (Subtype.val : P → H) ⁻¹' ((⨆ n, (seq n).val : ClosedSubmodule 𝕜 H) : Set H) := by
    rintro _ ⟨k, rfl⟩
    have htend_dk : Tendsto (fun n ↦ (seq (n + k)).val.proj (d k : H)) atTop (𝓝 (d k : H)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle2 : (1 : ℝ) / ((n + k : ℕ) + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
        gcongr; exact_mod_cast le_trans hn (Nat.le_add_right n k)
      exact lt_trans (lt_of_lt_of_le (hseq_dist (n + k) k (Nat.le_add_left k n)) hle2) hN
    exact (⨆ m, (seq m).val).isClosed.mem_of_tendsto htend_dk (Eventually.of_forall fun n ↦
      (le_iSup (fun m ↦ (seq m).val) (n + k)) (ClosedSubmodule.proj_apply_mem _ _))
  exact closure_minimal hrange_sub hclosed_pre (hd ⟨y, hy⟩)

/-- **Dual Buhagiar–Chetcuti–Weber countable coinitiality**: in a nest `L` on a separable Hilbert
space, every proper element `P` satisfying `succProj L P = P` (which automatically belongs to `L`)
is the infimum of a strictly decreasing sequence `Q : ℕ → ClosedSubmodule 𝕜 H` in `L` with
`P < Q n` for all `n`. -/
theorem IsNest.exists_strictAnti_iInf_eq_of_succProj_eq [SeparableSpace H]
    {L : Set (ClosedSubmodule 𝕜 H)} (hL : IsNest L) {P : ClosedSubmodule 𝕜 H}
    (htop : P < ⊤) (hsucc : succProj L P = P) :
    ∃ Q : ℕ → ClosedSubmodule 𝕜 H,
      (∀ n, Q n ∈ L) ∧ StrictAnti Q ∧ (∀ n, P < Q n) ∧ ⨅ n, Q n = P := by
  have hbot' : (⊥ : ClosedSubmodule 𝕜 H) < Pᗮ := by
    rwa [← ClosedSubmodule.top_orthogonal_eq_bot, ClosedSubmodule.orthogonal_lt_orthogonal_iff]
  obtain ⟨Q', hQ'L, hQ'mono, hQ'lt, hQ'sup⟩ :=
    hL.perpSet.exists_strictMono_iSup_eq_of_predProj_eq hbot' (predProj_orthogonal_eq_iff.mpr hsucc)
  refine ⟨fun n ↦ (Q' n)ᗮ, fun n ↦ mem_perpSet_iff.mp (hQ'L n),
    fun _ _ h ↦ ClosedSubmodule.orthogonal_lt_orthogonal_iff.mpr (hQ'mono h),
    fun n ↦ by simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using
      ClosedSubmodule.orthogonal_lt_orthogonal_iff.mpr (hQ'lt n), ?_⟩
  rw [ClosedSubmodule.iInf_orthogonal, hQ'sup, ClosedSubmodule.orthogonal_orthogonal_eq]

end CountableCofinality

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Negative witness: on any nontrivial Hilbert space, `{⊥}` is not a subspace lattice. -/
theorem not_isSubspaceLattice_singleton_bot [Nontrivial H] :
    ¬ IsSubspaceLattice ({⊥} : Set (ClosedSubmodule 𝕜 H)) := fun hL ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact hx (ClosedSubmodule.mem_bot.mp
    ((Set.mem_singleton_iff.mp hL.top_mem) ▸ ClosedSubmodule.mem_top))

/-- No finite-dimensional nontrivial Hilbert space admits a continuous nest. -/
theorem not_isContinuousNest_of_finiteDimensional [FiniteDimensional 𝕜 H] [Nontrivial H]
    (L : Set (ClosedSubmodule 𝕜 H)) : ¬ IsContinuousNest L := by
  intro hL
  have hbot_lt_top : (⊥ : ClosedSubmodule 𝕜 H) < ⊤ := bot_lt_iff_ne_bot.mpr fun htop ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (ClosedSubmodule.mem_bot.mp (htop ▸ ClosedSubmodule.mem_top))
  have hstep : ∀ P : ClosedSubmodule 𝕜 H, P ∈ L → P < ⊤ → ∃ Q ∈ L, P < Q ∧ Q < ⊤ :=
    fun _ hP hPtop ↦ hL.exists_strict_between hP hL.isNest.isSubspaceLattice.top_mem hPtop
  let State := {P : ClosedSubmodule 𝕜 H // P ∈ L ∧ P < ⊤}
  let chain : ℕ → State := Nat.rec ⟨⊥, hL.isNest.isSubspaceLattice.bot_mem, hbot_lt_top⟩
    fun _ prev ↦
      let h := hstep prev.val prev.property.1 prev.property.2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  have hstrict : ∀ n, (chain n).val < (chain (n + 1)).val := fun n ↦
    (hstep (chain n).val (chain n).property.1 (chain n).property.2).choose_spec.2.1
  have hdim_ge : ∀ n, n ≤ Module.finrank 𝕜 (chain n).val.toSubmodule := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := Submodule.finrank_lt_finrank_of_lt (hstrict k); omega
  have := Submodule.finrank_le (chain (Module.finrank 𝕜 H + 1)).val.toSubmodule
  have := hdim_ge (Module.finrank 𝕜 H + 1); omega

end Witnesses

section Fin2Witnesses

/-- First coordinate axis `{(x₀, 0)}` in `EuclideanSpace 𝕜 (Fin 2)` as a closed submodule. -/
noncomputable def fin2Axis0 (𝕜 : Type*) [RCLike 𝕜] :
    ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ClosedSubmodule.comap (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ 𝕜) 1) ⊥

@[simp, grind =] lemma mem_fin2Axis0_iff {𝕜 : Type*} [RCLike 𝕜] {x : EuclideanSpace 𝕜 (Fin 2)} :
    x ∈ fin2Axis0 𝕜 ↔ x 1 = 0 := Iff.rfl

/-- Second coordinate axis `{(0, x₁)}` in `EuclideanSpace 𝕜 (Fin 2)` as a closed submodule. -/
noncomputable def fin2Axis1 (𝕜 : Type*) [RCLike 𝕜] :
    ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ClosedSubmodule.comap (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ 𝕜) 0) ⊥

@[simp, grind =] lemma mem_fin2Axis1_iff {𝕜 : Type*} [RCLike 𝕜] {x : EuclideanSpace 𝕜 (Fin 2)} :
    x ∈ fin2Axis1 𝕜 ↔ x 0 = 0 := Iff.rfl

private def fin2Vec {𝕜 : Type*} (a b : 𝕜) : EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

private lemma fin2Axis0_inf_fin2Axis1 (𝕜 : Type*) [RCLike 𝕜] :
    fin2Axis0 𝕜 ⊓ fin2Axis1 𝕜 = ⊥ := SetLike.ext fun x ↦ by
  simp only [ClosedSubmodule.mem_inf, mem_fin2Axis0_iff, mem_fin2Axis1_iff, ClosedSubmodule.mem_bot]
  exact ⟨fun ⟨h1, h0⟩ ↦ by ext i; fin_cases i <;> assumption, fun hx ↦ hx ▸ ⟨rfl, rfl⟩⟩

private lemma fin2Axis0_sup_fin2Axis1 (𝕜 : Type*) [RCLike 𝕜] :
    fin2Axis0 𝕜 ⊔ fin2Axis1 𝕜 = ⊤ := top_unique fun x _ ↦ by
  have hsum : fin2Vec (x 0) 0 + fin2Vec 0 (x 1) = x := by ext i; fin_cases i <;> simp [fin2Vec]
  exact subset_closure (hsum ▸ Submodule.add_mem_sup (rfl : fin2Vec (x 0) 0 ∈ _)
    (rfl : fin2Vec 0 (x 1) ∈ _))

private lemma not_fin2Axis0_le_fin2Axis1 (𝕜 : Type*) [RCLike 𝕜] : ¬ fin2Axis0 𝕜 ≤ fin2Axis1 𝕜 :=
  fun hle ↦ one_ne_zero (mem_fin2Axis1_iff.mp (hle (rfl : fin2Vec (1 : 𝕜) 0 ∈ fin2Axis0 𝕜)))

private lemma not_fin2Axis1_le_fin2Axis0 (𝕜 : Type*) [RCLike 𝕜] : ¬ fin2Axis1 𝕜 ≤ fin2Axis0 𝕜 :=
  fun hle ↦ one_ne_zero (mem_fin2Axis0_iff.mp (hle (rfl : fin2Vec (0 : 𝕜) 1 ∈ fin2Axis1 𝕜)))

/-- Positive `[Nontrivial]` witness: `{⊥, fin2Axis0 𝕜, ⊤}` is a nest on `Fin 2` Euclidean space. -/
theorem isNest_fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    IsNest ({⊥, fin2Axis0 𝕜, ⊤} : Set (ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) := by
  refine ⟨?_, fun P hP Q hQ _ ↦ by
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;> simp⟩
  rw [isSubspaceLattice_iff_lattice_and_isClosed_toSOT]
  refine ⟨by simp, by simp, fun P hP Q hQ ↦ by
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;> simp, ?_⟩
  exact ((((Set.finite_singleton (⊤ : ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))).insert
    (fin2Axis0 𝕜)).insert ⊥).image ClosedSubmodule.toSOT).isClosed

/-- Positive `[Nontrivial]` witness: the four-element Boolean coordinate lattice
`{⊥, fin2Axis0 𝕜, fin2Axis1 𝕜, ⊤}` is a subspace lattice on `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem isSubspaceLattice_fin2Boolean (𝕜 : Type*) [RCLike 𝕜] :
    IsSubspaceLattice
      ({⊥, fin2Axis0 𝕜, fin2Axis1 𝕜, ⊤} : Set (ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) := by
  rw [isSubspaceLattice_iff_lattice_and_isClosed_toSOT]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rintro P (rfl | rfl | rfl | rfl) Q (rfl | rfl | rfl | rfl) <;>
      simp [fin2Axis0_inf_fin2Axis1, fin2Axis0_sup_fin2Axis1, inf_comm, sup_comm]
  · exact (((((Set.finite_singleton (⊤ : ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))).insert
      (fin2Axis1 𝕜)).insert (fin2Axis0 𝕜)).insert ⊥).image ClosedSubmodule.toSOT).isClosed

/-- Negative `[Nontrivial]` witness: `{⊥, fin2Axis0 𝕜, fin2Axis1 𝕜, ⊤}` is not a nest. -/
theorem not_isNest_fin2Boolean (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsNest
      ({⊥, fin2Axis0 𝕜, fin2Axis1 𝕜, ⊤} : Set (ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) :=
  fun hN ↦ (hN.total (by simp : fin2Axis0 𝕜 ∈ _) (by simp : fin2Axis1 𝕜 ∈ _)).elim
    (not_fin2Axis0_le_fin2Axis1 𝕜) (not_fin2Axis1_le_fin2Axis0 𝕜)

/-- Negative `[Nontrivial]` witness: `EuclideanSpace 𝕜 (Fin 2)` admits no continuous nest. -/
theorem not_isContinuousNest_fin2 (𝕜 : Type*) [RCLike 𝕜]
    (L : Set (ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) : ¬ IsContinuousNest L :=
  not_isContinuousNest_of_finiteDimensional L

end Fin2Witnesses

end SubspaceLattice
