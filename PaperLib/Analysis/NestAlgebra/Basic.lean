module

public import PaperLib.Analysis.NestAlgebra.SubspaceLattice
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Nest Algebras, Rank-One Calculus, Support Projections, and Finite Nest Partitions

This module develops the foundational operator-algebraic infrastructure for invariant-subspace
algebras and nest algebras on a complete real or complex Hilbert space $H$, built directly on
`ClosedSubmodule 𝕜 H` and `SubspaceLattice` from `PaperLib.Analysis.NestAlgebra.SubspaceLattice`.

Given a set $\mathcal{L}$ of closed subspaces of $H$, the associated **nest algebra** (or
invariant-subspace algebra) `NestAlgebra.nestAlgebra L` is the norm-closed unital subalgebra of
`H →L[𝕜] H` consisting of all bounded operators leaving every $P \in \mathcal{L}$ invariant
(equivalently satisfying $P^\perp T P = 0$, or $P T P = T P$, for all $P \in \mathcal{L}$).
Relative to $\mathcal{L}$, each vector $x \in H$ carries a **support projection**
$P_{x,\mathcal{L}} = \bigwedge \{P \in \mathcal{L} : x \in P\}$ (`NestAlgebra.suppProj`) and an
**annihilator projection** $\hat{P}_{x,\mathcal{L}} = \bigvee \{P \in \mathcal{L} : P x = 0\}$
(`NestAlgebra.annProj`), dual via $\hat{P}_{x,\mathcal{L}} = (P_{x,\mathcal{L}^\perp})^\perp$.

For a nest $\mathcal{L}$, Ringrose's rank-one criterion characterizes membership of the rank-one
operator `rankOne 𝕜 x y` ($z \mapsto \langle y, z \rangle x$) in `nestAlgebra L` via the
predecessor condition $(P_{x,\mathcal{L}})_- y = 0$; in a continuous nest this simplifies to
$P_{x,\mathcal{L}} \le \hat{P}_{y,\mathcal{L}}$, forcing $\langle x, y \rangle = 0$.
Finally, for finite monotone partitions $F = (0 = E_0 \le E_1 \le \dots \le E_m = I)$ in
$\mathcal{L}$ (`NestAlgebra.NestPartition`), the upper, lower, and diagonal decompositions
$U_F(T)$, $L_F(T)$, $D_F(T)$ satisfy $U_F(T) + L_F(T) + D_F(T) = T$ with
$U_F(T) \in \mathcal{T}(\mathcal{L})$ and $L_F(T)^* \in \mathcal{T}(\mathcal{L})$.
On any continuous nest (without separability), the Ringrose–Davidson small-step theorem produces
partitions with arbitrarily small step projections $\|(E_i - E_{i-1}) x\|$, yielding norm
convergence $D_F(x \otimes y) \to 0$ and $U_F(x \otimes y) + L_F(x \otimes y) \to x \otimes y$.

## Main declarations

- `NestAlgebra.nestAlgebra`, `NestAlgebra.mem_nestAlgebra_iff`,
  `NestAlgebra.mem_nestAlgebra_iff_proj_mul_proj_eq`,
  `NestAlgebra.mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero`,
  `NestAlgebra.isClosed_nestAlgebra`, `NestAlgebra.nestAlgebra_anti`,
  `NestAlgebra.proj_mem_nestAlgebra_of_isNest`, `NestAlgebra.star_mem_nestAlgebra_perpSet_iff`:
  invariant-subspace / nest algebra subalgebra API.
- `NestAlgebra.proj_mul_rankOne`, `NestAlgebra.rankOne_mul_proj`,
  `NestAlgebra.proj_mul_rankOne_mul_proj`, `NestAlgebra.lie_rankOne_rankOne`:
  rank-one projection compression and Lie-commutator identities.
- `NestAlgebra.suppProj`, `NestAlgebra.annProj`,
  `NestAlgebra.annProj_eq_orthogonal_suppProj_perpSet`,
  `NestAlgebra.annProj_lt_suppProj_iff_of_isNest`: support and annihilator projections with full
  lattice and duality API.
- `NestAlgebra.rankOne_mem_nestAlgebra_tfae`, `NestAlgebra.rankOne_mem_nestAlgebra_iff`,
  `NestAlgebra.rankOne_mem_nestAlgebra_of_le`,
  `NestAlgebra.rankOne_mem_nestAlgebra_iff_of_isContinuousNest`,
  `NestAlgebra.inner_eq_zero_of_rankOne_mem_nestAlgebra`: Ringrose's rank-one membership criterion.
- `NestAlgebra.exists_lt_norm_sub_proj_lt`, `NestAlgebra.exists_gt_norm_sub_proj_lt`,
  `NestAlgebra.mem_of_isClosed_of_forall_lt_suppProj`,
  `NestAlgebra.mem_of_isClosed_of_forall_gt_annProj`: strong-operator projection approximation at
  continuous points of a nest.
- `NestAlgebra.NestPartition`, `NestAlgebra.NestPartition.stepProj`,
  `NestAlgebra.upperPart`, `NestAlgebra.lowerPart`, `NestAlgebra.diagPart`,
  `NestAlgebra.upperPart_add_lowerPart_add_diagPart`, `NestAlgebra.upperPart_mem_nestAlgebra`,
  `NestAlgebra.star_lowerPart_mem_nestAlgebra`, `NestAlgebra.diagPart_rankOne`,
  `NestAlgebra.norm_diagPart_rankOne_le`,
  `NestAlgebra.exists_nestPartition_forall_norm_stepProj_le`,
  `NestAlgebra.exists_nestPartition_norm_diagPart_rankOne_lt`,
  `NestAlgebra.mem_of_isClosed_of_forall_upperPart_add_lowerPart_mem`:
  finite nest partitions and Ringrose–Davidson diagonal norm convergence.
- `NestAlgebra.rankOne_upper_mem_nestAlgebra_fin2Chain`,
  `NestAlgebra.rankOne_lower_not_mem_nestAlgebra_fin2Chain`: nontrivial positive and negative
  witnesses on `EuclideanSpace 𝕜 (Fin 2)`.
-/

@[expose] public section

open Filter Topology InnerProductSpace SubspaceLattice
open scoped InnerProductSpace

namespace NestAlgebra

/-! ### Invariant-Subspace and Nest Algebras -/

section AlgebraPreHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {L L₁ L₂ : Set (ClosedSubmodule 𝕜 H)} {T : H →L[𝕜] H}

/-- The invariant-subspace (or **nest**) algebra `nestAlgebra L` of bounded linear operators
leaving every closed subspace `P ∈ L` invariant. -/
def nestAlgebra (L : Set (ClosedSubmodule 𝕜 H)) : Subalgebra 𝕜 (H →L[𝕜] H) where
  carrier := {T : H →L[𝕜] H | ∀ P ∈ L, ∀ x ∈ P, T x ∈ P}
  mul_mem' hS hT P hP _ hx := hS P hP _ (hT P hP _ hx)
  one_mem' _ _ _ hx := hx
  add_mem' hS hT P hP x hx := add_mem (hS P hP x hx) (hT P hP x hx)
  zero_mem' P _ _ _ := zero_mem P
  algebraMap_mem' c P _ _ hx := by
    simpa only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] using
      SMulMemClass.smul_mem c hx

@[simp, grind =] lemma mem_nestAlgebra_iff :
    T ∈ nestAlgebra L ↔ ∀ P ∈ L, ∀ x ∈ P, T x ∈ P := Iff.rfl

/-- Passing to a larger set of invariant subspaces shrinks the associated nest algebra. -/
theorem nestAlgebra_anti (h : L₁ ⊆ L₂) : nestAlgebra L₂ ≤ nestAlgebra L₁ :=
  fun _ hT P hP ↦ hT P (h hP)

/-- Every invariant-subspace / nest algebra `nestAlgebra L` is norm-closed in `H →L[𝕜] H`. -/
theorem isClosed_nestAlgebra (L : Set (ClosedSubmodule 𝕜 H)) :
    IsClosed (nestAlgebra L : Set (H →L[𝕜] H)) := by
  have hEq : (nestAlgebra L : Set (H →L[𝕜] H)) =
      ⋂ P ∈ L, ⋂ x ∈ (P : Set H), (fun T : H →L[𝕜] H ↦ T x) ⁻¹' (P : Set H) := by
    ext T; simp [mem_nestAlgebra_iff]
  rw [hEq]
  exact isClosed_biInter fun P _ ↦ isClosed_biInter fun x _ ↦
    P.isClosed.preimage (ContinuousLinearMap.apply 𝕜 H x).continuous

/-- Lie-bracket commutator identity for rank-one operators:
`⁅rankOne 𝕜 x y, rankOne 𝕜 u v⁆ = ⟪y, u⟫_𝕜 • rankOne 𝕜 x v - ⟪v, x⟫_𝕜 • rankOne 𝕜 u y`. -/
theorem lie_rankOne_rankOne (x y u v : H) :
    ⁅rankOne 𝕜 x y, rankOne 𝕜 u v⁆ =
      ⟪y, u⟫_𝕜 • rankOne 𝕜 x v - ⟪v, x⟫_𝕜 • rankOne 𝕜 u y := by
  rw [Ring.lie_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    rankOne_comp_rankOne, rankOne_comp_rankOne]

private lemma norm_sum_sq_of_orthogonal {ι : Type*} [Fintype ι] {u : ι → H}
    (horth : ∀ i j, i ≠ j → ⟪u i, u j⟫_𝕜 = 0) :
    ‖∑ i, u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  have h : (‖∑ i, u i‖ ^ 2 : 𝕜) = (∑ i, ‖u i‖ ^ 2 : 𝕜) := by
    rw [← inner_self_eq_norm_sq_to_K, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi), inner_self_eq_norm_sq_to_K]
  exact_mod_cast h

end AlgebraPreHilbert

section AlgebraComplete

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {P Q : ClosedSubmodule 𝕜 H} {T : H →L[𝕜] H}

/-- Operator-theoretic characterization of nest-algebra membership: `T ∈ nestAlgebra L` iff
`P.proj * T * P.proj = T * P.proj` for every `P ∈ L`. -/
theorem mem_nestAlgebra_iff_proj_mul_proj_eq :
    T ∈ nestAlgebra L ↔ ∀ P ∈ L, P.proj * T * P.proj = T * P.proj := by
  refine ⟨fun hT P hP ↦ ContinuousLinearMap.ext fun z ↦ ?_, fun hT P hP x hx ↦ ?_⟩
  · exact (ClosedSubmodule.proj_apply_eq_self_iff P).mpr (hT P hP _ (P.proj_apply_mem z))
  · have h := DFunLike.congr_fun (hT P hP) x
    simp only [mul_apply_eq_comp, (ClosedSubmodule.proj_apply_eq_self_iff P).mpr hx] at h
    exact (ClosedSubmodule.proj_apply_eq_self_iff P).mp h

/-- Complementary projection characterization of nest-algebra membership: `T ∈ nestAlgebra L` iff
`Pᗮ.proj * T * P.proj = 0` for every `P ∈ L`. -/
theorem mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero :
    T ∈ nestAlgebra L ↔ ∀ P ∈ L, Pᗮ.proj * T * P.proj = 0 := by
  rw [mem_nestAlgebra_iff_proj_mul_proj_eq]
  refine forall₂_congr fun P _ ↦ ?_
  rw [ClosedSubmodule.proj_orthogonal, sub_mul, one_mul, sub_mul, sub_eq_zero, eq_comm]

/-- In a nest `L`, every orthogonal projection `P.proj` for `P ∈ L` belongs to `nestAlgebra L`. -/
theorem proj_mem_nestAlgebra_of_isNest (hL : IsNest L) (hP : P ∈ L) : P.proj ∈ nestAlgebra L := by
  intro Q hQ x hx
  rcases hL.total hP hQ with hle | hle
  · exact hle (P.proj_apply_mem x)
  · rwa [(ClosedSubmodule.proj_apply_eq_self_iff P).mpr (hle hx)]

/-- Taking adjoints swaps `nestAlgebra L` and `nestAlgebra (perpSet L)`. -/
theorem star_mem_nestAlgebra_perpSet_iff :
    star T ∈ nestAlgebra (perpSet L) ↔ T ∈ nestAlgebra L := by
  simp only [mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero]
  refine ⟨fun h P hP ↦ ?_, fun h Q hQ ↦ ?_⟩
  · have h' := h Pᗮ (orthogonal_mem_perpSet_iff.mpr hP)
    rw [ClosedSubmodule.orthogonal_orthogonal_eq] at h'
    have hstar : star (Pᗮ.proj * T * P.proj) = P.proj * star T * Pᗮ.proj := by
      simp [mul_assoc]
    exact star_eq_zero.mp (hstar.trans h')
  · have hP := mem_perpSet_iff.mp hQ
    have hstar : star (Qᗮ.proj * star T * Q.proj) = Q.proj * T * Qᗮ.proj := by
      simp [mul_assoc]
    have h0 := h Qᗮ hP
    rw [ClosedSubmodule.orthogonal_orthogonal_eq] at h0
    exact star_eq_zero.mp (hstar.trans h0)

/-- An operator belongs to `(nestAlgebra L)*` iff it lies in `nestAlgebra (perpSet L)`. -/
theorem star_mem_nestAlgebra_iff_mem_perpSet :
    star T ∈ nestAlgebra L ↔ T ∈ nestAlgebra (perpSet L) := by
  simpa only [perpSet_perpSet] using
    (star_mem_nestAlgebra_perpSet_iff (L := perpSet L) (T := T))

/-! ### Rank-One Operator Projection Calculus -/

private lemma rankOne_mul_of_isSelfAdjoint {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (x y : H) :
    rankOne 𝕜 x y * A = rankOne 𝕜 x (A y) := ContinuousLinearMap.ext fun z ↦ by
  have hinner : ⟪y, A z⟫_𝕜 = ⟪A y, z⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]
  simp [hinner]

/-- Left multiplication of a rank-one operator by an orthogonal projection compresses the output
vector: `P.proj * rankOne 𝕜 x y = rankOne 𝕜 (P.proj x) y`. -/
@[simp] lemma proj_mul_rankOne (P : ClosedSubmodule 𝕜 H) (x y : H) :
    P.proj * rankOne 𝕜 x y = rankOne 𝕜 (P.proj x) y :=
  comp_rankOne x y P.proj

/-- Right multiplication of a rank-one operator by an orthogonal projection compresses the dual
vector: `rankOne 𝕜 x y * Q.proj = rankOne 𝕜 x (Q.proj y)`. -/
@[simp] lemma rankOne_mul_proj (Q : ClosedSubmodule 𝕜 H) (x y : H) :
    rankOne 𝕜 x y * Q.proj = rankOne 𝕜 x (Q.proj y) :=
  rankOne_mul_of_isSelfAdjoint Q.proj_selfAdjoint x y

/-- Two-sided projection compression of a rank-one operator:
`P.proj * rankOne 𝕜 x y * Q.proj = rankOne 𝕜 (P.proj x) (Q.proj y)`. -/
theorem proj_mul_rankOne_mul_proj (P Q : ClosedSubmodule 𝕜 H) (x y : H) :
    P.proj * rankOne 𝕜 x y * Q.proj = rankOne 𝕜 (P.proj x) (Q.proj y) := by
  rw [proj_mul_rankOne, rankOne_mul_proj]

end AlgebraComplete

/-! ### Support and Annihilator Projections -/

section SupportPreHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {P : ClosedSubmodule 𝕜 H} {x : H}

/-- The **support projection** $P_{x,\mathcal{L}} = \bigwedge \{P \in \mathcal{L} : x \in P\}$
of a vector `x` relative to a set `L` of closed subspaces. -/
noncomputable def suppProj (L : Set (ClosedSubmodule 𝕜 H)) (x : H) : ClosedSubmodule 𝕜 H :=
  sInf {P ∈ L | x ∈ P}

lemma suppProj_def (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    suppProj L x = sInf {P ∈ L | x ∈ P} := rfl

/-- Every vector belongs to its support projection `suppProj L x`. -/
@[simp] lemma mem_suppProj (L : Set (ClosedSubmodule 𝕜 H)) (x : H) : x ∈ suppProj L x :=
  ClosedSubmodule.mem_sInf.mpr fun _ h ↦ h.2

lemma suppProj_le_of_mem (hP : P ∈ L) (hx : x ∈ P) : suppProj L x ≤ P :=
  sInf_le ⟨hP, hx⟩

@[grind =] lemma suppProj_le_iff (hP : P ∈ L) : suppProj L x ≤ P ↔ x ∈ P :=
  ⟨fun h ↦ h (mem_suppProj L x), suppProj_le_of_mem hP⟩

lemma suppProj_zero (hbot : ⊥ ∈ L) : suppProj L (0 : H) = ⊥ :=
  le_bot_iff.mp (suppProj_le_of_mem hbot (zero_mem _))

lemma suppProj_eq_bot_iff (hbot : ⊥ ∈ L) : suppProj L x = ⊥ ↔ x = 0 := by
  rw [← le_bot_iff, suppProj_le_iff hbot, ClosedSubmodule.mem_bot]

lemma suppProj_smul {c : 𝕜} (hc : c ≠ 0) (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    suppProj L (c • x) = suppProj L x := by
  rw [suppProj_def, suppProj_def]
  congr 1; ext P
  exact and_congr_right fun _ ↦ P.toSubmodule.smul_mem_iff hc

end SupportPreHilbert

section SupportAnnihilator

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {P : ClosedSubmodule 𝕜 H} {x y : H}

/-- The **annihilator projection**
$\hat{P}_{x,\mathcal{L}} = \bigvee \{P \in \mathcal{L} : P x = 0\}$ of a vector `x` relative to
a set `L` of closed subspaces. -/
noncomputable def annProj (L : Set (ClosedSubmodule 𝕜 H)) (x : H) : ClosedSubmodule 𝕜 H :=
  sSup {P ∈ L | P.proj x = 0}

lemma annProj_def (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    annProj L x = sSup {P ∈ L | P.proj x = 0} := rfl

lemma suppProj_mem (hL : IsSubspaceLattice L) (x : H) : suppProj L x ∈ L :=
  hL.sInf_mem fun _ h ↦ h.1

lemma annProj_mem (hL : IsSubspaceLattice L) (x : H) : annProj L x ∈ L :=
  hL.sSup_mem fun _ h ↦ h.1

/-- The support projection fixes its vector: `(suppProj L x).proj x = x`. -/
@[simp] lemma suppProj_proj_apply (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    (suppProj L x).proj x = x :=
  (ClosedSubmodule.proj_apply_eq_self_iff _).mpr (mem_suppProj L x)

/-- Every vector is orthogonal to its annihilator projection `annProj L x`. -/
lemma mem_orthogonal_annProj (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    x ∈ (annProj L x)ᗮ := by
  rw [annProj_def, ← ClosedSubmodule.sInf_image_orthogonal, ClosedSubmodule.mem_sInf]
  rintro _ ⟨Q, ⟨_, hQx⟩, rfl⟩
  exact (ClosedSubmodule.proj_apply_eq_zero_iff Q).mp hQx

/-- The annihilator projection kills its vector: `(annProj L x).proj x = 0`. -/
@[simp] lemma annProj_proj_apply (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    (annProj L x).proj x = 0 :=
  (ClosedSubmodule.proj_apply_eq_zero_iff _).mpr (mem_orthogonal_annProj L x)

lemma le_annProj_of_mem (hP : P ∈ L) (hx : P.proj x = 0) : P ≤ annProj L x :=
  le_sSup ⟨hP, hx⟩

lemma proj_apply_eq_self_of_suppProj_le (h : suppProj L x ≤ P) : P.proj x = x :=
  (ClosedSubmodule.proj_apply_eq_self_iff P).mpr (h (mem_suppProj L x))

lemma proj_apply_eq_zero_of_le_annProj (h : P ≤ annProj L x) : P.proj x = 0 := by
  have hmul := DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_left_of_le h) x
  simpa only [mul_apply_eq_comp, annProj_proj_apply, map_zero] using hmul.symm

@[grind =] lemma le_annProj_iff (hP : P ∈ L) : P ≤ annProj L x ↔ P.proj x = 0 :=
  ⟨proj_apply_eq_zero_of_le_annProj, le_annProj_of_mem hP⟩

lemma annProj_zero (htop : ⊤ ∈ L) : annProj L (0 : H) = ⊤ :=
  top_le_iff.mp (le_annProj_of_mem htop (map_zero _))

lemma annProj_eq_top_iff (htop : ⊤ ∈ L) : annProj L x = ⊤ ↔ x = 0 := by
  rw [← top_le_iff, le_annProj_iff htop, ClosedSubmodule.proj_top, one_apply_eq_self]

lemma annProj_smul {c : 𝕜} (hc : c ≠ 0) (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    annProj L (c • x) = annProj L x := by
  rw [annProj_def, annProj_def]
  congr 1; ext P
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_zero, hc, false_or]

/-- Subadditivity of support projections in a subspace lattice:
`suppProj L (x + y) ≤ suppProj L x ⊔ suppProj L y`. -/
theorem suppProj_add_le (hL : IsSubspaceLattice L) (x y : H) :
    suppProj L (x + y) ≤ suppProj L x ⊔ suppProj L y :=
  suppProj_le_of_mem (hL.sup_mem (suppProj_mem hL x) (suppProj_mem hL y))
    (add_mem ((le_sup_left : suppProj L x ≤ _) (mem_suppProj L x))
      ((le_sup_right : suppProj L y ≤ _) (mem_suppProj L y)))

/-- Orthogonal duality between annihilator projections in `L` and support projections in
`perpSet L`: `annProj L x = (suppProj (perpSet L) x)ᗮ`. -/
theorem annProj_eq_orthogonal_suppProj_perpSet (L : Set (ClosedSubmodule 𝕜 H)) (x : H) :
    annProj L x = (suppProj (perpSet L) x)ᗮ := by
  rw [annProj_def, suppProj_def, ← ClosedSubmodule.sSup_image_orthogonal]
  congr 1; ext P
  refine ⟨fun ⟨hPL, hPx⟩ ↦ ⟨Pᗮ, ⟨orthogonal_mem_perpSet_iff.mpr hPL,
      (ClosedSubmodule.proj_apply_eq_zero_iff P).mp hPx⟩,
      ClosedSubmodule.orthogonal_orthogonal_eq P⟩,
    fun ⟨Q, ⟨hQL, hxQ⟩, hQP⟩ ↦ hQP ▸ ⟨mem_perpSet_iff.mp hQL,
      (ClosedSubmodule.proj_apply_eq_zero_iff Qᗮ).mpr
        (by rwa [ClosedSubmodule.orthogonal_orthogonal_eq])⟩⟩

lemma suppProj_proj_le (hP : P ∈ L) (x : H) : suppProj L (P.proj x) ≤ P :=
  suppProj_le_of_mem hP (P.proj_apply_mem x)

lemma le_annProj_orthogonal_proj_apply (hP : P ∈ L) (x : H) : P ≤ annProj L (Pᗮ.proj x) :=
  le_annProj_of_mem hP (DFunLike.congr_fun
    (ClosedSubmodule.proj_mul_proj_orthogonal_eq_zero_of_le (le_refl P)) x)

/-- In a nest `L`, `annProj L x < suppProj L x` holds if and only if `x ≠ 0`. -/
theorem annProj_lt_suppProj_iff_of_isNest (hL : IsNest L) (x : H) :
    annProj L x < suppProj L x ↔ x ≠ 0 := by
  refine ⟨fun hlt hx0 ↦ ?_, fun hx0 ↦ ?_⟩
  · subst hx0
    rw [annProj_zero hL.isSubspaceLattice.top_mem,
      suppProj_zero hL.isSubspaceLattice.bot_mem] at hlt
    exact not_le_of_gt hlt bot_le
  · rcases hL.le_or_lt (suppProj_mem hL.isSubspaceLattice x)
      (annProj_mem hL.isSubspaceLattice x) with hle | hlt
    · exfalso
      have hmem : x ∈ annProj L x ⊓ (annProj L x)ᗮ :=
        ⟨hle (mem_suppProj L x), mem_orthogonal_annProj L x⟩
      rw [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hmem
      exact hx0 hmem
    · exact hlt

lemma annProj_lt_suppProj_of_isNest (hL : IsNest L) (hx : x ≠ 0) :
    annProj L x < suppProj L x :=
  (annProj_lt_suppProj_iff_of_isNest hL x).mpr hx

end SupportAnnihilator

/-! ### Ringrose's Rank-One Membership Criterion and Projection Approximation -/

section RankOneCriterion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L : Set (ClosedSubmodule 𝕜 H)} {P : ClosedSubmodule 𝕜 H} {x y : H}

/-- **Ringrose's rank-one membership criterion (TFAE)**: in a nest `L`, membership of
`rankOne 𝕜 x y` in `nestAlgebra L` is equivalent to the existence of `P ∈ L` with `x ∈ P` and
`(predProj L P).proj y = 0`, to `(predProj L (suppProj L x)).proj y = 0`, and to
`predProj L (suppProj L x) ≤ annProj L y`. -/
theorem rankOne_mem_nestAlgebra_tfae (hL : IsNest L) (x y : H) :
    List.TFAE
      [ rankOne 𝕜 x y ∈ nestAlgebra L
      , ∃ P ∈ L, x ∈ P ∧ (predProj L P).proj y = 0
      , (predProj L (suppProj L x)).proj y = 0
      , predProj L (suppProj L x) ≤ annProj L y ] := by
  tfae_have 1 → 3 := fun hmem ↦ by
    rw [ClosedSubmodule.proj_apply_eq_zero_iff, predProj_def,
      ← ClosedSubmodule.sInf_image_orthogonal, ClosedSubmodule.mem_sInf]
    rintro _ ⟨Q, ⟨hQL, hQlt⟩, rfl⟩
    have h0 := (mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero.mp hmem) Q hQL
    rw [proj_mul_rankOne_mul_proj, rankOne_eq_zero] at h0
    rcases h0 with hxQ | hyQ
    · rw [ClosedSubmodule.proj_apply_eq_zero_iff, ClosedSubmodule.orthogonal_orthogonal_eq] at hxQ
      exact absurd (suppProj_le_of_mem hQL hxQ) (not_le_of_gt hQlt)
    · exact (ClosedSubmodule.proj_apply_eq_zero_iff Q).mp hyQ
  tfae_have 3 → 2 := fun h ↦
    ⟨suppProj L x, suppProj_mem hL.isSubspaceLattice x, mem_suppProj L x, h⟩
  tfae_have 2 → 1 := by
    rintro ⟨P, hPL, hxP, hyP⟩
    rw [mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero]
    intro Q hQL
    rw [proj_mul_rankOne_mul_proj, rankOne_eq_zero]
    rcases hL.le_or_lt hPL hQL with hle | hlt
    · left
      rw [ClosedSubmodule.proj_apply_eq_zero_iff, ClosedSubmodule.orthogonal_orthogonal_eq]
      exact hle hxP
    · right
      have hQle : Q ≤ predProj L P := le_predProj_of_lt hQL hlt
      have hmul := DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_left_of_le hQle) y
      simpa only [mul_apply_eq_comp, hyP, map_zero] using hmul.symm
  tfae_have 3 ↔ 4 :=
    (le_annProj_iff (hL.isSubspaceLattice.predProj_mem (suppProj L x))).symm
  tfae_finish

/-- Ringrose's rank-one membership criterion: for a nest `L`,
`rankOne 𝕜 x y ∈ nestAlgebra L ↔ (predProj L (suppProj L x)).proj y = 0`. -/
theorem rankOne_mem_nestAlgebra_iff (hL : IsNest L) (x y : H) :
    rankOne 𝕜 x y ∈ nestAlgebra L ↔ (predProj L (suppProj L x)).proj y = 0 :=
  (rankOne_mem_nestAlgebra_tfae hL x y).out 1 3

/-- Existential form of Ringrose's rank-one membership criterion. -/
theorem rankOne_mem_nestAlgebra_iff_exists (hL : IsNest L) (x y : H) :
    rankOne 𝕜 x y ∈ nestAlgebra L ↔ ∃ P ∈ L, x ∈ P ∧ (predProj L P).proj y = 0 :=
  (rankOne_mem_nestAlgebra_tfae hL x y).out 1 2

/-- Sufficient condition for rank-one membership in a nest algebra: if `P ∈ L`, `x ∈ P`, and
`P.proj y = 0`, then `rankOne 𝕜 x y ∈ nestAlgebra L`. -/
theorem rankOne_mem_nestAlgebra_of_le (hL : IsNest L) (hP : P ∈ L) (hx : x ∈ P)
    (hy : P.proj y = 0) : rankOne 𝕜 x y ∈ nestAlgebra L := by
  refine (rankOne_mem_nestAlgebra_iff_exists hL x y).mpr ⟨P, hP, hx, ?_⟩
  have hmul := DFunLike.congr_fun (ClosedSubmodule.proj_mul_proj_eq_left_of_le (predProj_le L P)) y
  simpa only [mul_apply_eq_comp, hy, map_zero] using hmul.symm

/-- In a continuous nest `L`, `rankOne 𝕜 x y ∈ nestAlgebra L ↔ suppProj L x ≤ annProj L y`. -/
theorem rankOne_mem_nestAlgebra_iff_of_isContinuousNest (hL : IsContinuousNest L) (x y : H) :
    rankOne 𝕜 x y ∈ nestAlgebra L ↔ suppProj L x ≤ annProj L y := by
  have h := (rankOne_mem_nestAlgebra_tfae hL.isNest x y).out 1 4
  rwa [hL.predProj_eq (suppProj_mem hL.isNest.isSubspaceLattice x)] at h

/-- Every rank-one operator in a continuous nest algebra has orthogonal vectors: `⟪x, y⟫_𝕜 = 0`. -/
theorem inner_eq_zero_of_rankOne_mem_nestAlgebra (hL : IsContinuousNest L)
    (h : rankOne 𝕜 x y ∈ nestAlgebra L) : ⟪x, y⟫_𝕜 = 0 := by
  have hle := (rankOne_mem_nestAlgebra_iff_of_isContinuousNest hL x y).mp h
  exact (mem_orthogonal_annProj L y) x (hle (mem_suppProj L x))

/-- Left strong-operator approximation at a non-atomic point of a nest: if `⊥ < P` and
`predProj L P = P`, then `P.proj x` is approximated arbitrarily closely by `Q.proj x` with
`Q ∈ L` and `Q < P`. -/
theorem exists_lt_norm_sub_proj_lt (hL : IsNest L) (hbot : ⊥ < P) (hpred : predProj L P = P)
    (x : H) {ε : ℝ} (hε : 0 < ε) : ∃ Q ∈ L, Q < P ∧ ‖P.proj x - Q.proj x‖ < ε := by
  let S : Set (ClosedSubmodule 𝕜 H) := {Q ∈ L | Q < P}
  have : Nonempty S := ⟨⟨⊥, hL.isSubspaceLattice.bot_mem, hbot⟩⟩
  have : IsDirectedOrder S := ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦
    (hL.total hA.1 hB.1).elim (fun h ↦ ⟨⟨B, hB⟩, h, le_rfl⟩) fun h ↦ ⟨⟨A, hA⟩, le_rfl, h⟩⟩
  have hsup : ⨆ q : S, q.val = P := by rw [← hpred, predProj_def, sSup_eq_iSup']
  have htend : Tendsto (fun q : S ↦ q.val.proj x) atTop (𝓝 (P.proj x)) := by
    simpa only [hsup] using
      ClosedSubmodule.tendsto_proj_iSup_of_directed (P := fun q : S ↦ q.val) (fun _ _ h ↦ h) x
  obtain ⟨⟨Q, hQL, hQP⟩, hdist⟩ := ((Metric.tendsto_nhds.mp htend) ε hε).exists
  exact ⟨Q, hQL, hQP, by rwa [dist_comm, dist_eq_norm] at hdist⟩

/-- Right strong-operator approximation at a non-atomic point of a nest: if `P < ⊤` and
`succProj L P = P`, then `P.proj x` is approximated arbitrarily closely by `Q.proj x` with
`Q ∈ L` and `P < Q`. -/
theorem exists_gt_norm_sub_proj_lt (hL : IsNest L) (htop : P < ⊤) (hsucc : succProj L P = P)
    (x : H) {ε : ℝ} (hε : 0 < ε) : ∃ Q ∈ L, P < Q ∧ ‖Q.proj x - P.proj x‖ < ε := by
  have hbot' : (⊥ : ClosedSubmodule 𝕜 H) < Pᗮ := by
    rwa [← ClosedSubmodule.top_orthogonal_eq_bot, ClosedSubmodule.orthogonal_lt_orthogonal_iff]
  obtain ⟨Q', hQ'L, hQ'lt, hnorm⟩ := exists_lt_norm_sub_proj_lt hL.perpSet hbot'
    (predProj_orthogonal_eq_iff.mpr hsucc) x hε
  refine ⟨Q'ᗮ, mem_perpSet_iff.mp hQ'L, ?_, ?_⟩
  · simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using
      ClosedSubmodule.orthogonal_lt_orthogonal_iff.mpr hQ'lt
  · have hsub : Pᗮ.proj x - Q'.proj x = Q'ᗮ.proj x - P.proj x := by
      simp only [ClosedSubmodule.proj_orthogonal_apply]
      abel
    rwa [← hsub]

/-- Norm-closure left-limit criterion for rank-one operators along a continuous nest: if `M` is
closed, `x ≠ 0`, and `rankOne 𝕜 (P.proj x) y ∈ M` for every `P ∈ L` with `P < suppProj L x`, then
`rankOne 𝕜 x y ∈ M`. -/
theorem mem_of_isClosed_of_forall_lt_suppProj (hL : IsContinuousNest L)
    {M : Set (H →L[𝕜] H)} (hM : IsClosed M) (hx : x ≠ 0) (y : H)
    (h : ∀ P ∈ L, P < suppProj L x → rankOne 𝕜 (P.proj x) y ∈ M) :
    rankOne 𝕜 x y ∈ M := by
  have hbot : (⊥ : ClosedSubmodule 𝕜 H) < suppProj L x :=
    bot_lt_iff_ne_bot.mpr ((suppProj_eq_bot_iff hL.isNest.isSubspaceLattice.bot_mem).not.mpr hx)
  by_cases hy : y = 0
  · subst hy
    simpa only [map_zero] using h ⊥ hL.isNest.isSubspaceLattice.bot_mem hbot
  · rw [← hM.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨Q, hQL, hQlt, hnorm⟩ := exists_lt_norm_sub_proj_lt hL.isNest hbot
      (hL.predProj_eq (suppProj_mem hL.isNest.isSubspaceLattice x)) x (div_pos hε hy_pos)
    refine ⟨rankOne 𝕜 (Q.proj x) y, h Q hQL hQlt, ?_⟩
    rw [dist_eq_norm, ← sub_apply, ← map_sub, norm_rankOne]
    rw [suppProj_proj_apply] at hnorm
    exact (lt_div_iff₀ hy_pos).mp hnorm

/-- Norm-closure right-limit criterion for rank-one operators along a continuous nest: if `M` is
closed, `y ≠ 0`, and `rankOne 𝕜 x (Pᗮ.proj y) ∈ M` for every `P ∈ L` with `annProj L y < P`, then
`rankOne 𝕜 x y ∈ M`. -/
theorem mem_of_isClosed_of_forall_gt_annProj (hL : IsContinuousNest L)
    {M : Set (H →L[𝕜] H)} (hM : IsClosed M) (x : H) (hy : y ≠ 0)
    (h : ∀ P ∈ L, annProj L y < P → rankOne 𝕜 x (Pᗮ.proj y) ∈ M) :
    rankOne 𝕜 x y ∈ M := by
  have htop : annProj L y < (⊤ : ClosedSubmodule 𝕜 H) :=
    lt_top_iff_ne_top.mpr ((annProj_eq_top_iff hL.isNest.isSubspaceLattice.top_mem).not.mpr hy)
  by_cases hx : x = 0
  · subst hx
    simpa only [map_zero, zero_apply] using
      h ⊤ hL.isNest.isSubspaceLattice.top_mem htop
  · rw [← hM.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨Q, hQL, hQgt, hnorm⟩ := exists_gt_norm_sub_proj_lt hL.isNest htop
      (hL.succProj_eq (annProj_mem hL.isNest.isSubspaceLattice y)) y (div_pos hε hx_pos)
    refine ⟨rankOne 𝕜 x (Qᗮ.proj y), h Q hQL hQgt, ?_⟩
    have hdiff : rankOne 𝕜 x y - rankOne 𝕜 x (Qᗮ.proj y) = rankOne 𝕜 x (Q.proj y) := by
      rw [← map_sub, ClosedSubmodule.proj_orthogonal_apply, sub_sub_cancel]
    rw [dist_eq_norm, hdiff, norm_rankOne, mul_comm]
    rw [annProj_proj_apply, sub_zero] at hnorm
    exact (lt_div_iff₀ hx_pos).mp hnorm

end RankOneCriterion

/-! ### Finite Nest Partitions and Ringrose–Davidson Diagonal Norm Convergence -/

section Partitions

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {L : Set (ClosedSubmodule 𝕜 H)}

/-- A finite monotone partition `⊥ = proj 0 ≤ proj 1 ≤ ... ≤ proj len = ⊤` of a set `L` of closed
subspaces. -/
structure NestPartition (L : Set (ClosedSubmodule 𝕜 H)) where
  /-- Number of interval steps in the partition. -/
  len : ℕ
  /-- Monotone chain of endpoints from `⊥` to `⊤`. -/
  proj : Fin (len + 1) → ClosedSubmodule 𝕜 H
  /-- Every endpoint belongs to `L`. -/
  mem : ∀ i, proj i ∈ L
  /-- The endpoints are monotone. -/
  mono : Monotone proj
  /-- The initial endpoint is `⊥`. -/
  proj_zero : proj 0 = ⊥
  /-- The final endpoint is `⊤`. -/
  proj_last : proj (Fin.last len) = ⊤

/-- The `i`-th interval step projection `ΔE_i = E_{i+1} - E_i` of a nest partition `F`. -/
noncomputable def NestPartition.stepProj (F : NestPartition L) (i : Fin F.len) : H →L[𝕜] H :=
  (F.proj i.succ).proj - (F.proj i.castSucc).proj

lemma NestPartition.stepProj_def (F : NestPartition L) (i : Fin F.len) :
    F.stepProj i = (F.proj i.succ).proj - (F.proj i.castSucc).proj := rfl

/-- Each step projection `F.stepProj i` is a $*$-projection. -/
theorem NestPartition.isStarProjection_stepProj (F : NestPartition L) (i : Fin F.len) :
    IsStarProjection (F.stepProj i) :=
  ClosedSubmodule.proj_sub_proj_isStarProjection_of_le (F.mono i.castSucc_le_succ)

lemma NestPartition.stepProj_selfAdjoint (F : NestPartition L) (i : Fin F.len) :
    IsSelfAdjoint (F.stepProj i) := (F.isStarProjection_stepProj i).isSelfAdjoint

@[simp] lemma NestPartition.star_stepProj (F : NestPartition L) (i : Fin F.len) :
    star (F.stepProj i) = F.stepProj i := (F.stepProj_selfAdjoint i).star_eq

@[simp] lemma NestPartition.stepProj_idem (F : NestPartition L) (i : Fin F.len) :
    F.stepProj i * F.stepProj i = F.stepProj i :=
  (F.isStarProjection_stepProj i).isIdempotentElem.eq

private lemma proj_sub_proj_mul_proj_sub_proj_eq_zero {P₁ P₂ Q₁ Q₂ : ClosedSubmodule 𝕜 H}
    (h1 : P₁ ≤ P₂) (h2 : P₂ ≤ Q₁) (h3 : Q₁ ≤ Q₂) :
    (P₂.proj - P₁.proj) * (Q₂.proj - Q₁.proj) = 0 := by
  rw [sub_mul, mul_sub, mul_sub,
    ClosedSubmodule.proj_mul_proj_eq_left_of_le (h2.trans h3),
    ClosedSubmodule.proj_mul_proj_eq_left_of_le h2,
    ClosedSubmodule.proj_mul_proj_eq_left_of_le ((h1.trans h2).trans h3),
    ClosedSubmodule.proj_mul_proj_eq_left_of_le (h1.trans h2), sub_self, sub_self, sub_zero]

/-- Distinct interval step projections of a nest partition are mutually orthogonal. -/
theorem NestPartition.stepProj_mul_stepProj_of_ne (F : NestPartition L) {i j : Fin F.len}
    (hij : i ≠ j) : F.stepProj i * F.stepProj j = 0 := by
  rw [NestPartition.stepProj_def, NestPartition.stepProj_def]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact proj_sub_proj_mul_proj_sub_proj_eq_zero (F.mono i.castSucc_le_succ)
      (F.mono (Fin.succ_le_castSucc_iff.mpr hlt)) (F.mono j.castSucc_le_succ)
  · have h := proj_sub_proj_mul_proj_sub_proj_eq_zero (F.mono j.castSucc_le_succ)
      (F.mono (Fin.succ_le_castSucc_iff.mpr hgt)) (F.mono i.castSucc_le_succ)
    have hstar := congrArg star h
    simpa only [star_mul, star_sub, ClosedSubmodule.star_proj, star_zero] using hstar

lemma NestPartition.inner_stepProj_of_ne (F : NestPartition L) {i j : Fin F.len}
    (hij : i ≠ j) (x y : H) : ⟪F.stepProj i x, F.stepProj j y⟫_𝕜 = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    F.star_stepProj, ← mul_apply_eq_comp, F.stepProj_mul_stepProj_of_ne hij,
    zero_apply, inner_zero_right]

private lemma sum_fin_succ_sub_castSucc {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (g : Fin (n + 1) → M),
      ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ]
    rw [sum_fin_succ_sub_castSucc n (fun j ↦ g j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    abel

/-- The step projections of any nest partition sum to the identity operator `1`. -/
@[simp] theorem NestPartition.sum_stepProj (F : NestPartition L) :
    ∑ i : Fin F.len, F.stepProj i = 1 := by
  simp only [NestPartition.stepProj_def]
  rw [sum_fin_succ_sub_castSucc F.len (fun j ↦ (F.proj j).proj), F.proj_last, F.proj_zero,
    ClosedSubmodule.proj_top, ClosedSubmodule.proj_bot, sub_zero]

/-- Parseval identity for the step projections of a nest partition:
`∑ i, ‖F.stepProj i y‖ ^ 2 = ‖y‖ ^ 2`. -/
theorem NestPartition.sum_norm_stepProj_sq (F : NestPartition L) (y : H) :
    ∑ i : Fin F.len, ‖F.stepProj i y‖ ^ 2 = ‖y‖ ^ 2 := by
  have hsum : ∑ i : Fin F.len, F.stepProj i y = y := by
    have h := DFunLike.congr_fun F.sum_stepProj y
    simpa only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] using h
  conv_rhs => rw [← hsum]
  exact (norm_sum_sq_of_orthogonal fun _ _ hij ↦ F.inner_stepProj_of_ne hij y y).symm

/-- The strictly upper-triangular part $U_F(T) = \sum_{i=1}^k P_{i-1} T (P_i - P_{i-1})$
relative to a nest partition `F`. -/
noncomputable def upperPart (F : NestPartition L) (T : H →L[𝕜] H) : H →L[𝕜] H :=
  ∑ i : Fin F.len, (F.proj i.castSucc).proj * T * F.stepProj i

lemma upperPart_def (F : NestPartition L) (T : H →L[𝕜] H) :
    upperPart F T = ∑ i : Fin F.len, (F.proj i.castSucc).proj * T * F.stepProj i := rfl

/-- The strictly lower-triangular part $L_F(T) = \sum_{i=1}^k P_i^\perp T (P_i - P_{i-1})$
relative to a nest partition `F`. -/
noncomputable def lowerPart (F : NestPartition L) (T : H →L[𝕜] H) : H →L[𝕜] H :=
  ∑ i : Fin F.len, (F.proj i.succ)ᗮ.proj * T * F.stepProj i

lemma lowerPart_def (F : NestPartition L) (T : H →L[𝕜] H) :
    lowerPart F T = ∑ i : Fin F.len, (F.proj i.succ)ᗮ.proj * T * F.stepProj i := rfl

/-- The block-diagonal part $D_F(T) = \sum_{i=1}^k (P_i - P_{i-1}) T (P_i - P_{i-1})$
relative to a nest partition `F`. -/
noncomputable def diagPart (F : NestPartition L) (T : H →L[𝕜] H) : H →L[𝕜] H :=
  ∑ i : Fin F.len, F.stepProj i * T * F.stepProj i

lemma diagPart_def (F : NestPartition L) (T : H →L[𝕜] H) :
    diagPart F T = ∑ i : Fin F.len, F.stepProj i * T * F.stepProj i := rfl

/-- Fundamental partition decomposition: `upperPart F T + lowerPart F T + diagPart F T = T`. -/
theorem upperPart_add_lowerPart_add_diagPart (F : NestPartition L) (T : H →L[𝕜] H) :
    upperPart F T + lowerPart F T + diagPart F T = T := by
  simp only [upperPart_def, lowerPart_def, diagPart_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin F.len,
      (F.proj i.castSucc).proj * T * F.stepProj i + (F.proj i.succ)ᗮ.proj * T * F.stepProj i +
        F.stepProj i * T * F.stepProj i = T * F.stepProj i := fun i ↦ by
    have h1 : (F.proj i.castSucc).proj + (F.proj i.succ)ᗮ.proj + F.stepProj i = 1 := by
      rw [ClosedSubmodule.proj_orthogonal, NestPartition.stepProj_def]; abel
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, h1, one_mul]
  simp_rw [hterm, ← Finset.mul_sum, F.sum_stepProj, mul_one]

/-- The strictly upper-triangular part `upperPart F T` belongs to `nestAlgebra L`. -/
theorem upperPart_mem_nestAlgebra (hL : IsNest L) (F : NestPartition L) (T : H →L[𝕜] H) :
    upperPart F T ∈ nestAlgebra L := by
  rw [upperPart_def]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero]
  intro Q hQL
  rcases hL.total (F.mem i.castSucc) hQL with hle | hle
  · have h0 := ClosedSubmodule.proj_orthogonal_mul_proj_eq_zero_of_le hle
    simp only [← mul_assoc, h0, zero_mul]
  · have hstep : F.stepProj i * Q.proj = 0 := by
      rw [NestPartition.stepProj_def, sub_mul,
        ClosedSubmodule.proj_mul_proj_eq_right_of_le (hle.trans (F.mono i.castSucc_le_succ)),
        ClosedSubmodule.proj_mul_proj_eq_right_of_le hle, sub_self]
    simp only [mul_assoc, hstep, mul_zero]

/-- The strictly lower-triangular part `lowerPart F T` belongs to `nestAlgebra (perpSet L)`. -/
theorem lowerPart_mem_nestAlgebra_perpSet (hL : IsNest L) (F : NestPartition L) (T : H →L[𝕜] H) :
    lowerPart F T ∈ nestAlgebra (perpSet L) := by
  rw [lowerPart_def]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero]
  intro Q hQ
  have hQ' : Qᗮ ∈ L := mem_perpSet_iff.mp hQ
  rcases hL.total hQ' (F.mem i.succ) with hle | hle
  · have h0 : Qᗮ.proj * (F.proj i.succ)ᗮ.proj = 0 :=
      ClosedSubmodule.proj_mul_proj_orthogonal_eq_zero_of_le hle
    simp only [← mul_assoc, h0, zero_mul]
  · have hstep : F.stepProj i * Q.proj = 0 := by
      rw [NestPartition.stepProj_def, sub_mul,
        ClosedSubmodule.proj_mul_proj_eq_zero_iff.mpr hle,
        ClosedSubmodule.proj_mul_proj_eq_zero_iff.mpr ((F.mono i.castSucc_le_succ).trans hle),
        sub_self]
    simp only [mul_assoc, hstep, mul_zero]

/-- The adjoint of `lowerPart F T` belongs to `nestAlgebra L`. -/
theorem star_lowerPart_mem_nestAlgebra (hL : IsNest L) (F : NestPartition L) (T : H →L[𝕜] H) :
    star (lowerPart F T) ∈ nestAlgebra L :=
  star_mem_nestAlgebra_iff_mem_perpSet.mpr (lowerPart_mem_nestAlgebra_perpSet hL F T)

/-- Explicit formula for the block-diagonal part of a rank-one operator. -/
theorem diagPart_rankOne (F : NestPartition L) (x y : H) :
    diagPart F (rankOne 𝕜 x y) = ∑ i : Fin F.len, rankOne 𝕜 (F.stepProj i x) (F.stepProj i y) := by
  rw [diagPart_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.mul_def (F.stepProj i), comp_rankOne,
    rankOne_mul_of_isSelfAdjoint (F.stepProj_selfAdjoint i)]

/-- Operator-norm bound on `diagPart F (rankOne 𝕜 x y)` from a uniform bound on step norms. -/
theorem norm_diagPart_rankOne_le_of_forall (F : NestPartition L) (x y : H) {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ i : Fin F.len, ‖F.stepProj i x‖ ≤ M) :
    ‖diagPart F (rankOne 𝕜 x y)‖ ≤ M * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg y)) fun z ↦ ?_
  have happly : diagPart F (rankOne 𝕜 x y) z =
      ∑ i : Fin F.len, ⟪F.stepProj i y, F.stepProj i z⟫_𝕜 • F.stepProj i x := by
    rw [diagPart_rankOne, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rankOne_apply]
    congr 1
    have hidem := DFunLike.congr_fun (F.stepProj_idem i) y
    conv_lhs => rw [← hidem, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      F.star_stepProj]
  have horth : ∀ i j : Fin F.len, i ≠ j →
      ⟪⟪F.stepProj i y, F.stepProj i z⟫_𝕜 • F.stepProj i x,
        ⟪F.stepProj j y, F.stepProj j z⟫_𝕜 • F.stepProj j x⟫_𝕜 = 0 := fun i j hij ↦ by
    rw [inner_smul_left, inner_smul_right, F.inner_stepProj_of_ne hij, mul_zero, mul_zero]
  have hsq : ‖diagPart F (rankOne 𝕜 x y) z‖ ^ 2 ≤ (M * ‖y‖ * ‖z‖) ^ 2 := by
    rw [happly, norm_sum_sq_of_orthogonal horth]
    have hterm : ∀ i : Fin F.len,
        ‖⟪F.stepProj i y, F.stepProj i z⟫_𝕜 • F.stepProj i x‖ ^ 2 ≤
          (M * ‖y‖) ^ 2 * ‖F.stepProj i z‖ ^ 2 := fun i ↦ by
      rw [norm_smul, mul_pow]
      have hcs : ‖⟪F.stepProj i y, F.stepProj i z⟫_𝕜‖ ≤ ‖y‖ * ‖F.stepProj i z‖ := by
        have hy_le : ‖F.stepProj i y‖ ≤ ‖y‖ := by
          have h1 : ‖F.stepProj i y‖ ^ 2 ≤ ∑ j : Fin F.len, ‖F.stepProj j y‖ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin F.len ↦ ‖F.stepProj j y‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
          rw [F.sum_norm_stepProj_sq] at h1
          exact le_of_sq_le_sq h1 (norm_nonneg y)
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy_le (norm_nonneg _))
      have h1 : ‖⟪F.stepProj i y, F.stepProj i z⟫_𝕜‖ ^ 2 ≤ (‖y‖ * ‖F.stepProj i z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      have h2 : ‖F.stepProj i x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hstep i) 2
      calc ‖⟪F.stepProj i y, F.stepProj i z⟫_𝕜‖ ^ 2 * ‖F.stepProj i x‖ ^ 2
          ≤ (‖y‖ * ‖F.stepProj i z‖) ^ 2 * M ^ 2 :=
            mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = (M * ‖y‖) ^ 2 * ‖F.stepProj i z‖ ^ 2 := by ring
    calc ∑ i : Fin F.len, ‖⟪F.stepProj i y, F.stepProj i z⟫_𝕜 • F.stepProj i x‖ ^ 2
        ≤ ∑ i : Fin F.len, (M * ‖y‖) ^ 2 * ‖F.stepProj i z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (M * ‖y‖) ^ 2 * ∑ i : Fin F.len, ‖F.stepProj i z‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (M * ‖y‖) ^ 2 * ‖z‖ ^ 2 := by rw [F.sum_norm_stepProj_sq]
      _ = (M * ‖y‖ * ‖z‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hM (norm_nonneg y)) (norm_nonneg z))

/-- Operator-norm bound for the block-diagonal part of a rank-one operator:
`‖diagPart F (rankOne 𝕜 x y)‖ ≤ (⨆ i, ‖F.stepProj i x‖) * ‖y‖`. -/
theorem norm_diagPart_rankOne_le (F : NestPartition L) (x y : H) :
    ‖diagPart F (rankOne 𝕜 x y)‖ ≤ (⨆ i : Fin F.len, ‖F.stepProj i x‖) * ‖y‖ := by
  let f : Fin F.len → ℝ := fun i ↦ ‖F.stepProj i x‖
  refine norm_diagPart_rankOne_le_of_forall F x y ?_ fun i ↦
    le_ciSup (f := f) (Set.finite_range f).bddAbove i
  rcases Nat.eq_zero_or_pos F.len with h0 | hpos
  · have : IsEmpty (Fin F.len) := h0 ▸ inferInstance
    simp
  · exact le_trans (norm_nonneg _)
      (le_ciSup (f := f) (Set.finite_range f).bddAbove (⟨0, hpos⟩ : Fin F.len))

private lemma norm_proj_sub_proj_le_of_le {Q P R : ClosedSubmodule 𝕜 H}
    (hQP : Q ≤ P) (hPR : P ≤ R) (x : H) :
    ‖R.proj x - P.proj x‖ ≤ ‖R.proj x - Q.proj x‖ := by
  have horth : ⟪R.proj x - P.proj x, P.proj x - Q.proj x⟫_𝕜 = 0 := by
    have hmul := proj_sub_proj_mul_proj_sub_proj_eq_zero hQP le_rfl hPR
    have hstar : (R.proj - P.proj) * (P.proj - Q.proj) = 0 := by
      have := congrArg star hmul
      simpa only [star_mul, star_sub, ClosedSubmodule.star_proj, star_zero] using this
    have hself : IsSelfAdjoint (R.proj - P.proj) :=
      (ClosedSubmodule.proj_sub_proj_isStarProjection_of_le hPR).isSelfAdjoint
    calc ⟪R.proj x - P.proj x, P.proj x - Q.proj x⟫_𝕜
        = ⟪(R.proj - P.proj) x, (P.proj - Q.proj) x⟫_𝕜 := rfl
      _ = ⟪x, ((R.proj - P.proj) * (P.proj - Q.proj)) x⟫_𝕜 := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hself.star_eq, mul_apply_eq_comp]
      _ = 0 := by rw [hstar, zero_apply, inner_zero_right]
  have hsq : ‖R.proj x - P.proj x‖ ^ 2 ≤ ‖R.proj x - Q.proj x‖ ^ 2 := by
    have hsplit : R.proj x - Q.proj x = (R.proj x - P.proj x) + (P.proj x - Q.proj x) := by abel
    have hpyth : ‖(R.proj x - P.proj x) + (P.proj x - Q.proj x)‖ ^ 2 =
        ‖R.proj x - P.proj x‖ ^ 2 + ‖P.proj x - Q.proj x‖ ^ 2 := by
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (R.proj x - P.proj x) (P.proj x - Q.proj x) horth
    rw [hsplit, hpyth]
    linarith [sq_nonneg ‖P.proj x - Q.proj x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Ringrose–Davidson continuous-nest small-step theorem**: for any continuous nest `L` (with no
separability hypothesis), vector `x : H`, and `ε > 0`, there exists a finite nest partition
`F : NestPartition L` whose interval step norms satisfy `‖F.stepProj i x‖ ≤ ε` for all `i`. -/
theorem exists_nestPartition_forall_norm_stepProj_le (hL : IsContinuousNest L) (x : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : NestPartition L, ∀ i : Fin F.len, ‖F.stepProj i x‖ ≤ ε := by
  let Good : ClosedSubmodule 𝕜 H → Prop := fun P ↦
    ∃ (n : ℕ) (f : Fin (n + 1) → ClosedSubmodule 𝕜 H),
      (∀ i, f i ∈ L) ∧ Monotone f ∧ f 0 = ⊥ ∧ f (Fin.last n) = P ∧
        ∀ i : Fin n, ‖(f i.succ).proj x - (f i.castSucc).proj x‖ ≤ ε
  have hGood_bot : Good ⊥ :=
    ⟨0, fun _ ↦ ⊥, fun _ ↦ hL.isNest.isSubspaceLattice.bot_mem, monotone_const, rfl, rfl,
      fun i ↦ i.elim0⟩
  have hGood_extend : ∀ {P Q : ClosedSubmodule 𝕜 H},
      Good P → Q ∈ L → P ≤ Q → ‖Q.proj x - P.proj x‖ ≤ ε → Good Q := by
    rintro P Q ⟨n, f, hfL, hfmono, hf0, hflast, hfstep⟩ hQL hPQ hnorm
    refine ⟨n + 1, Fin.snoc f Q, ?_, ?_, ?_, by simp only [Fin.snoc_last], ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last] using hQL
      · simpa only [Fin.snoc_castSucc] using hfL j
    · intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun i hab ↦ ?_) b
      · intro _
        rw [Fin.snoc_last]
        refine Fin.lastCases (by rw [Fin.snoc_last]) (fun j ↦ ?_) a
        rw [Fin.snoc_castSucc]
        exact (hfmono (Fin.le_last j)).trans (hflast ▸ hPQ)
      · have ha : a ≠ Fin.last (n + 1) := fun h ↦
          not_lt_of_ge hab (h ▸ Fin.castSucc_lt_last i)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hfmono (Fin.castSucc_le_castSucc_iff.mp hab)
    · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hf0
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hflast] using hnorm
      · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hfstep j
  let S : Set (ClosedSubmodule 𝕜 H) := {P ∈ L | Good P}
  set t₀ : ClosedSubmodule 𝕜 H := sSup S
  have ht₀L : t₀ ∈ L := hL.isNest.isSubspaceLattice.sSup_mem fun _ h ↦ h.1
  have hGood_t₀ : Good t₀ := by
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ t₀) with hbot | hbot
    · exact hbot ▸ hGood_bot
    · obtain ⟨Q, hQL, hQlt, hQnorm⟩ := exists_lt_norm_sub_proj_lt hL.isNest hbot
        (hL.predProj_eq ht₀L) x hε
      have hnotub : ¬ ∀ P ∈ S, P ≤ Q := fun hub ↦ not_le_of_gt hQlt (sSup_le hub)
      push Not at hnotub
      obtain ⟨P, ⟨hPL, hGoodP⟩, hnotle⟩ := hnotub
      have hQP : Q ≤ P := ((hL.isNest.total hPL hQL).resolve_left hnotle)
      have hPt₀ : P ≤ t₀ := le_sSup ⟨hPL, hGoodP⟩
      exact hGood_extend hGoodP ht₀L hPt₀
        ((norm_proj_sub_proj_le_of_le hQP hPt₀ x).trans hQnorm.le)
  have ht₀_top : t₀ = ⊤ := by
    by_contra hne
    have htop : t₀ < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨R, hRL, hRgt, hRnorm⟩ := exists_gt_norm_sub_proj_lt hL.isNest htop
      (hL.succProj_eq ht₀L) x hε
    have hRmem : R ∈ S := ⟨hRL, hGood_extend hGood_t₀ hRL hRgt.le hRnorm.le⟩
    exact not_le_of_gt hRgt (le_sSup hRmem)
  obtain ⟨n, f, hfL, hfmono, hf0, hflast, hfstep⟩ := ht₀_top ▸ hGood_t₀
  exact ⟨⟨n, f, hfL, hfmono, hf0, hflast⟩, hfstep⟩

/-- **Ringrose–Davidson diagonal norm convergence for rank-one operators**: along any continuous
nest `L`, `diagPart F (rankOne 𝕜 x y)` can be made arbitrarily small in operator norm. -/
theorem exists_nestPartition_norm_diagPart_rankOne_lt (hL : IsContinuousNest L) (x y : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : NestPartition L, ‖diagPart F (rankOne 𝕜 x y)‖ < ε := by
  have hden : 0 < 2 * (‖y‖ + 1) := by positivity
  have hδ : 0 < ε / (2 * (‖y‖ + 1)) := div_pos hε hden
  obtain ⟨F, hF⟩ := exists_nestPartition_forall_norm_stepProj_le hL x hδ
  refine ⟨F, (norm_diagPart_rankOne_le_of_forall F x y hδ.le hF).trans_lt ?_⟩
  have hlt : ‖y‖ < 2 * (‖y‖ + 1) := by linarith [norm_nonneg y]
  calc ε / (2 * (‖y‖ + 1)) * ‖y‖
      < ε / (2 * (‖y‖ + 1)) * (2 * (‖y‖ + 1)) :=
        mul_lt_mul_of_pos_left hlt (div_pos hε hden)
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-- Along any continuous nest `L`, every rank-one operator `rankOne 𝕜 x y` is approximated
arbitrarily closely in operator norm by `upperPart F (rankOne 𝕜 x y) + lowerPart F (rankOne 𝕜 x y)`
for finite partitions `F : NestPartition L`. -/
theorem exists_nestPartition_norm_sub_upperPart_add_lowerPart_lt (hL : IsContinuousNest L)
    (x y : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : NestPartition L,
      ‖rankOne 𝕜 x y - (upperPart F (rankOne 𝕜 x y) + lowerPart F (rankOne 𝕜 x y))‖ < ε := by
  obtain ⟨F, hF⟩ := exists_nestPartition_norm_diagPart_rankOne_lt hL x y hε
  refine ⟨F, ?_⟩
  have hsub : rankOne 𝕜 x y - (upperPart F (rankOne 𝕜 x y) + lowerPart F (rankOne 𝕜 x y)) =
      diagPart F (rankOne 𝕜 x y) := by
    rw [sub_eq_iff_eq_add', upperPart_add_lowerPart_add_diagPart]
  rwa [hsub]

/-- Norm-closedness criterion via finite nest partitions: if `L` is a continuous nest, `M` is
norm-closed in `H →L[𝕜] H`, and `upperPart F (rankOne 𝕜 x y) + lowerPart F (rankOne 𝕜 x y) ∈ M`
for every `F : NestPartition L`, then `rankOne 𝕜 x y ∈ M`. -/
theorem mem_of_isClosed_of_forall_upperPart_add_lowerPart_mem (hL : IsContinuousNest L)
    {M : Set (H →L[𝕜] H)} (hM : IsClosed M) (x y : H)
    (h : ∀ F : NestPartition L,
      upperPart F (rankOne 𝕜 x y) + lowerPart F (rankOne 𝕜 x y) ∈ M) :
    rankOne 𝕜 x y ∈ M := by
  rw [← hM.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨F, hF⟩ := exists_nestPartition_norm_sub_upperPart_add_lowerPart_lt hL x y hε
  exact ⟨_, h F, by rwa [dist_eq_norm]⟩

end Partitions

/-! ### Nontrivial Positive and Negative Witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section Fin2Witnesses

/-- Positive `[Nontrivial]` witness: the strictly upper-triangular rank-one operator
`rankOne 𝕜 e₀ e₁` is nonzero and belongs to the nest algebra of `{⊥, fin2Axis0 𝕜, ⊤}` on
`EuclideanSpace 𝕜 (Fin 2)`. -/
theorem rankOne_upper_mem_nestAlgebra_fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
    rankOne 𝕜 e₀ e₁ ≠ 0 ∧
      rankOne 𝕜 e₀ e₁ ∈ nestAlgebra ({⊥, fin2Axis0 𝕜, ⊤} :
        Set (ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) := by
  intro e₀ e₁
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) h
    simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) h
    simp [e₁] at this
  refine ⟨rankOne_ne_zero he₀_ne he₁_ne, ?_⟩
  rintro P (rfl | rfl | rfl) x hx
  · rw [ClosedSubmodule.mem_bot] at hx; subst hx; simp
  · rw [mem_fin2Axis0_iff, rankOne_apply, PiLp.smul_apply, smul_eq_mul]
    simp [e₀]
  · trivial

/-- Negative `[Nontrivial]` witness: the strictly lower-triangular rank-one operator
`rankOne 𝕜 e₁ e₀` is nonzero and does not belong to the nest algebra of `{⊥, fin2Axis0 𝕜, ⊤}` on
`EuclideanSpace 𝕜 (Fin 2)`. -/
theorem rankOne_lower_not_mem_nestAlgebra_fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
    rankOne 𝕜 e₁ e₀ ≠ 0 ∧
      rankOne 𝕜 e₁ e₀ ∉ nestAlgebra ({⊥, fin2Axis0 𝕜, ⊤} :
        Set (ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) := by
  intro e₀ e₁
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) h
    simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) h
    simp [e₁] at this
  refine ⟨rankOne_ne_zero he₁_ne he₀_ne, fun hmem ↦ ?_⟩
  have he₀_mem : e₀ ∈ fin2Axis0 𝕜 := by simp [e₀]
  have h1 := hmem (fin2Axis0 𝕜) (by simp) e₀ he₀_mem
  rw [mem_fin2Axis0_iff, rankOne_apply] at h1
  have hinner : ⟪e₀, e₀⟫_𝕜 = 1 := by simp [e₀]
  rw [hinner, one_smul] at h1
  simp [e₁] at h1

end Fin2Witnesses

end NestAlgebra
