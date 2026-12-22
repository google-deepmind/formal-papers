module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.UniversalRigidity
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Conics at Infinity, Super-Stability, Projections, and Affine Invariance

This module develops (under standard Lean axioms) the conic-at-infinity and super-stability
criterion for universal rigidity, the affine-image equilibrium-stress kernel lemma, preservation
of global, local, universal, and (under affine span) infinitesimal rigidity under orthogonal
projections, arbitrary linear and affine invariance of universal rigidity via spectral dilation,
topological density of $\mathbb{Q}$-generic configurations, and explicit non-vacuity and sharpness
witnesses.

## Main declarations

* `EuclideanGeometry.OnConicAtInfinity`, `EuclideanGeometry.onConicAtInfinity_def`,
  `EuclideanGeometry.onConicAtInfinity_iff`,
  `EuclideanGeometry.hasRigidEdgeDirections_of_not_onConicAtInfinity`,
  `EuclideanGeometry.hasRigidEdgeDirections_iff_not_onConicAtInfinity`,
  `EuclideanGeometry.IsSuperStable`, `EuclideanGeometry.isSuperStable_def`,
  `EuclideanGeometry.isSuperStable_iff`, `EuclideanGeometry.IsSuperStable.affineSpan_eq_top`,
  `EuclideanGeometry.IsSuperStable.isUniversallyRigid`,
  `EuclideanGeometry.exists_affineMap_of_isEquilibriumStress_rank`.
* `EuclideanGeometry.projCoord`, `EuclideanGeometry.IsGloballyRigidIn.comp_starProjection`,
  `EuclideanGeometry.IsGloballyRigid.comp_orthogonalProjectionOnto`,
  `EuclideanGeometry.IsGloballyRigid.comp_projCoord`,
  `EuclideanGeometry.IsLocallyRigid.comp_orthogonalProjectionOnto`,
  `EuclideanGeometry.IsLocallyRigid.comp_projCoord`,
  `EuclideanGeometry.IsUniversallyRigid.comp_orthogonalProjectionOnto`,
  `EuclideanGeometry.IsUniversallyRigid.comp_projCoord`,
  `EuclideanGeometry.IsInfinitesimallyRigid.comp_orthogonalProjectionOnto`,
  `EuclideanGeometry.IsInfinitesimallyRigid.comp_projCoord`,
  `EuclideanGeometry.IsUniversallyRigid.comp_linearMap`,
  `EuclideanGeometry.IsUniversallyRigid.comp_affineMap`,
  `EuclideanGeometry.isUniversallyRigid_of_posSemidef_stressMatrix_le_rank`.
* `EuclideanGeometry.dense_isGenericConfig`,
  `EuclideanGeometry.exists_isGenericConfig_of_isOpen_nonempty`,
  `EuclideanGeometry.exists_isGenericConfig_mem_ball`,
  `EuclideanGeometry.isSuperStable_top_unitSquareConfig`,
  `EuclideanGeometry.exists_isUniversallyRigid_proj_and_not_isGloballyRigid`,
  `EuclideanGeometry.not_isInfinitesimallyRigid_projCoord_verticalK2`.

## References

* Bryan Chen, Robert Connelly, Anthony Nixon, Louis Theran, *Universal rigidity on the line,
  point order*, arXiv:2104.01892 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace EuclideanGeometry

/-! ### Section 1: Conics at Infinity and Super-Stability -/

section ConicAtInfinityAndSuperStability

/-- Edge directions of a framework $(G, p)$ in $\mathbb{R}^d$ lie on a conic at infinity if
there exists a nonzero symmetric matrix $Q \in M_d(\mathbb{R})$ such that
$(p(i) - p(j))^\top Q (p(i) - p(j)) = 0$ for every edge $\{i, j\} \in E_G$. -/
def OnConicAtInfinity {ι : Type*} {d : ℕ} (G : SimpleGraph ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q ≠ 0 ∧ Q.IsSymm ∧
    ∀ ⦃i j : ι⦄, G.Adj i j → (p i - p j).ofLp ⬝ᵥ (Q *ᵥ (p i - p j).ofLp) = 0

/-- Definitional unfolding of `EuclideanGeometry.OnConicAtInfinity`. -/
theorem onConicAtInfinity_def {ι : Type*} {d : ℕ} (G : SimpleGraph ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) :
    OnConicAtInfinity G p =
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q ≠ 0 ∧ Q.IsSymm ∧
        ∀ ⦃i j : ι⦄, G.Adj i j → (p i - p j).ofLp ⬝ᵥ (Q *ᵥ (p i - p j).ofLp) = 0 :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.OnConicAtInfinity`. -/
@[grind =] theorem onConicAtInfinity_iff {ι : Type*} {d : ℕ} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} :
    OnConicAtInfinity G p ↔
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q ≠ 0 ∧ Q.IsSymm ∧
        ∀ ⦃i j : ι⦄, G.Adj i j → (p i - p j).ofLp ⬝ᵥ (Q *ᵥ (p i - p j).ofLp) = 0 :=
  Iff.rfl

/-- Lying on a conic at infinity is anti-monotone along spanning subgraphs: if $G \le H$ and
$(G, p)$ does not lie on a conic at infinity, neither does $(H, p)$. -/
theorem OnConicAtInfinity.mono {ι : Type*} {d : ℕ} {G H : SimpleGraph ι} (hle : G ≤ H)
    {p : ι → EuclideanSpace ℝ (Fin d)} (h : OnConicAtInfinity H p) :
    OnConicAtInfinity G p :=
  let ⟨Q, hQne, hQsymm, hadj⟩ := h
  ⟨Q, hQne, hQsymm, fun _ _ hij ↦ hadj (hle hij)⟩

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Q.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma matrix_of_symmetric_linearMap {d : ℕ}
    {S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (hS : S.IsSymmetric) :
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦ ⟪b r, S (b s)⟫_ℝ
    Q.IsSymm ∧ (∀ u v : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = ⟪u, S v⟫_ℝ) ∧
      (Q = 0 → S = 0) := by
  intro b Q
  have hQsymm : Q.IsSymm := by
    ext r s
    simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
    rw [real_inner_comm, hS (b r) (b s)]
  have hquad : ∀ u v : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = ⟪u, S v⟫_ℝ := by
    intro u v
    have hu : u = ∑ r : Fin d, u r • b r := by simpa [b] using (b.sum_repr u).symm
    have hv : v = ∑ s : Fin d, v s • b s := by simpa [b] using (b.sum_repr v).symm
    have hSv : S v = ∑ s : Fin d, v s • S (b s) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul S (v s) (b s)
    conv_rhs => rw [hu, hSv]
    rw [sum_inner]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_smul_right]
    ring
  refine ⟨hQsymm, hquad, fun hQ0 ↦ ?_⟩
  apply LinearMap.ext
  intro v
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [LinearMap.zero_apply, inner_zero_right, ← hquad u v, hQ0, Matrix.zero_mulVec, dotProduct_zero]

/-- Absence of a conic at infinity implies rigid edge directions. -/
theorem hasRigidEdgeDirections_of_not_onConicAtInfinity {ι : Type*} {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hp : ¬ OnConicAtInfinity G p) :
    HasRigidEdgeDirections G p := by
  refine hasRigidEdgeDirections_of_eq_zero fun S hS hadj ↦ ?_
  by_contra hSne
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦ ⟪b r, S (b s)⟫_ℝ
  obtain ⟨hQsymm, hquad, hQimp⟩ := matrix_of_symmetric_linearMap hS
  have hQne : Q ≠ 0 := fun hQ0 ↦ hSne (hQimp hQ0)
  exact hp ⟨Q, hQne, hQsymm, fun i j hij ↦ by rw [hquad]; exact hadj hij⟩

/-- For an affinely spanning configuration $p \colon \iota \to \mathbb{R}^d$, rigid edge
directions are equivalent to the edge directions not lying on any conic at infinity. -/
theorem hasRigidEdgeDirections_iff_not_onConicAtInfinity {ι : Type*} {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    HasRigidEdgeDirections G p ↔ ¬ OnConicAtInfinity G p := by
  refine ⟨fun hdir ⟨Q, hQne, hQsymm, hadj⟩ ↦ ?_, hasRigidEdgeDirections_of_not_onConicAtInfinity⟩
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Q.toEuclideanLin
  have hS_symm : S.IsSymmetric := fun x y ↦ by
    rw [real_inner_comm]
    dsimp only [S]
    have hvec : Q.vecMul y.ofLp = Q *ᵥ y.ofLp := by
      ext r
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hQsymm.apply, mul_comm]
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      Matrix.dotProduct_mulVec, hvec, dotProduct_comm]
  have hS_adj : ∀ ⦃i j : ι⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0 := fun i j hij ↦ by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hadj hij
  have hS_all := hdir S hS_symm hS_adj
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ hp
  have hspan : Submodule.span ℝ (Set.range fun i : ι ↦ p i - p i₀) = ⊤ := by
    have hd := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p i₀,
      AffineSubspace.direction_top] at hd
  have hpair : ∀ i j : ι, ⟪p i - p i₀, S (p j - p i₀)⟫_ℝ = 0 := fun i j ↦ by
    have h1 := hS_all i i₀
    have h2 := hS_all j i₀
    have h3 := hS_all i j
    have hsub : p i - p j = (p i - p i₀) - (p j - p i₀) := by abel
    rw [hsub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2] at h3
    have hcomm : ⟪p j - p i₀, S (p i - p i₀)⟫_ℝ = ⟪p i - p i₀, S (p j - p i₀)⟫_ℝ := by
      rw [← hS_symm (p j - p i₀) (p i - p i₀), real_inner_comm]
    linarith
  have hxy : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪x, S y⟫_ℝ = 0 := fun x y ↦ by
    have hy : ∀ i : ι, ⟪p i - p i₀, S y⟫_ℝ = 0 := fun i ↦ by
      refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
        (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, inner_add_right, ih₁, ih₂, add_zero])
        (fun r _ _ ih ↦ by rw [map_smul, real_inner_smul_right, ih, mul_zero])
        (hspan ▸ Submodule.mem_top : y ∈ _)
      obtain ⟨j, hj⟩ := h
      rw [← hj]
      exact hpair i j
    refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_left, ih₁, ih₂, add_zero])
      (fun r _ _ ih ↦ by rw [real_inner_smul_left, ih, mul_zero])
      (hspan ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨i, hi⟩ := h
    rw [← hi]
    exact hy i
  apply hQne
  ext r s
  have h := hxy (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)
  rw [inner_toEuclideanLin_eq_dotProduct] at h
  simpa [dotProduct, Matrix.mulVec, EuclideanSpace.single] using h

/-- A finite framework $(G, p)$ in $\mathbb{R}^d$ is *super-stable* if it admits an equilibrium
stress $\omega \in \mathcal{S}(G, p)$ whose stress matrix $\Omega(\omega)$ is positive
semidefinite of maximal rank $|\iota| - (d + 1)$ and the edge directions of $(G, p)$ do not lie on
a conic at infinity. -/
def IsSuperStable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (G : SimpleGraph ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ω : ι → ι → ℝ, IsEquilibriumStress G p ω ∧ (stressMatrix ω).PosSemidef ∧
    (stressMatrix ω).rank + d + 1 = Fintype.card ι ∧ ¬ OnConicAtInfinity G p

/-- Definitional unfolding of `EuclideanGeometry.IsSuperStable`. -/
theorem isSuperStable_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (G : SimpleGraph ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) :
    IsSuperStable G p =
      ∃ ω : ι → ι → ℝ, IsEquilibriumStress G p ω ∧ (stressMatrix ω).PosSemidef ∧
        (stressMatrix ω).rank + d + 1 = Fintype.card ι ∧ ¬ OnConicAtInfinity G p :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsSuperStable`. -/
@[grind =] theorem isSuperStable_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} :
    IsSuperStable G p ↔
      ∃ ω : ι → ι → ℝ, IsEquilibriumStress G p ω ∧ (stressMatrix ω).PosSemidef ∧
        (stressMatrix ω).rank + d + 1 = Fintype.card ι ∧ ¬ OnConicAtInfinity G p :=
  Iff.rfl

/-- Super-stability is monotone along spanning subgraphs $G \le H$. -/
theorem IsSuperStable.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hss : IsSuperStable G p) : IsSuperStable H p :=
  let ⟨ω, hω, hpsd, hrank, hconic⟩ := hss
  ⟨ω, hω.mono hle, hpsd, hrank, fun h ↦ hconic (h.mono hle)⟩

/-- Every super-stable framework $(G, p)$ in $\mathbb{R}^d$ automatically spans $\mathbb{R}^d$
affinely: otherwise its direction subspace admits a nonzero orthogonal vector $v$, whose rank-$1$
outer product $v v^\top$ defines a conic at infinity containing all edge directions. -/
theorem IsSuperStable.affineSpan_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  obtain ⟨ω, _, _, hrank, hconic⟩ := hss
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  rcases Nat.eq_zero_or_pos d with rfl | _
  · exact eq_top_iff.mpr fun x _ ↦
      Subsingleton.elim x (p i₀) ▸ subset_affineSpan ℝ _ ⟨i₀, rfl⟩
  · by_contra hnot
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range p)).direction
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ hnot <| by
      refine AffineSubspace.ext_of_direction_eq ?_
        ⟨p i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩, AffineSubspace.mem_top _ _ _⟩
      rw [AffineSubspace.direction_top]
      exact htop
    have hWorth_ne_bot : Wᗮ ≠ ⊥ := fun hbot ↦
      hW_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWorth_ne_bot
    let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec v.ofLp v.ofLp
    have hQne : Q ≠ 0 := by
      have hex : ∃ r : Fin d, v r ≠ 0 := by
        by_contra! hall
        exact hv_ne (by ext r; exact hall r)
      obtain ⟨r, hr⟩ := hex
      intro h0
      have hrr := congrFun (congrFun h0 r) r
      simp [Q, Matrix.vecMulVec_apply, hr] at hrr
    have hQsymm : Q.IsSymm := by
      ext r s
      simp [Q, Matrix.vecMulVec_apply, mul_comm]
    apply hconic
    refine ⟨Q, hQne, hQsymm, fun i j _ ↦ ?_⟩
    have hij_mem : p i - p j ∈ W :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩)
        (subset_affineSpan ℝ _ ⟨j, rfl⟩)
    have hinner : ⟪p i - p j, v⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (W.mem_orthogonal' v).mp hv_mem _ hij_mem
    have hdot : v.ofLp ⬝ᵥ (p i - p j).ofLp = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using hinner
    have hmul : Q *ᵥ (p i - p j).ofLp = (v.ofLp ⬝ᵥ (p i - p j).ofLp) • v.ofLp := by
      ext r
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hmul, hdot, zero_smul, dotProduct_zero]

/-- Every super-stable framework has rigid edge directions. -/
theorem IsSuperStable.hasRigidEdgeDirections {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    HasRigidEdgeDirections G p :=
  let ⟨_, _, _, _, hconic⟩ := hss
  hasRigidEdgeDirections_of_not_onConicAtInfinity hconic

/-- Every super-stable framework $(G, p)$ in $\mathbb{R}^d$ is universally rigid. -/
theorem IsSuperStable.isUniversallyRigid {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    IsUniversallyRigid G p := by
  have hspan := hss.affineSpan_eq_top
  obtain ⟨ω, hω, hpsd, hrank, hconic⟩ := hss
  exact isUniversallyRigid_of_posSemidef_stressMatrix hspan hω hpsd (by omega)
    (hasRigidEdgeDirections_of_not_onConicAtInfinity hconic)

/-- Every super-stable framework $(G, p)$ in $\mathbb{R}^d$ is globally rigid in $\mathbb{R}^d$. -/
theorem IsSuperStable.isGloballyRigid {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    IsGloballyRigid G p :=
  hss.isUniversallyRigid.isGloballyRigid

/-- Every super-stable framework $(G, p)$ in $\mathbb{R}^d$ is locally rigid in $\mathbb{R}^d$. -/
theorem IsSuperStable.isLocallyRigid {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)} (hss : IsSuperStable G p) :
    IsLocallyRigid G p :=
  hss.isUniversallyRigid.isLocallyRigid

end ConicAtInfinityAndSuperStability

/-! ### Section 2: Affine-Image Stress Kernel Lemma -/

section AffineImageStressKernel

/-- If $p \colon \iota \to \mathbb{R}^D$ affinely spans $\mathbb{R}^D$ and admits an equilibrium
stress $\omega$ of maximal rank $|\iota| - (D + 1)$ (without requiring positive semidefiniteness),
then every configuration $q \colon \iota \to \mathbb{R}^d$ sharing the equilibrium stress $\omega$
is an affine image $q(i) = A(p(i))$ of $p$. -/
theorem exists_affineMap_of_isEquilibriumStress_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D d : ℕ} {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin D)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {ω : ι → ι → ℝ} (hpω : IsEquilibriumStress G p ω)
    (hrank : (stressMatrix ω).rank + D + 1 = Fintype.card ι)
    {q : ι → EuclideanSpace ℝ (Fin d)} (hqω : IsEquilibriumStress G q ω) :
    ∃ A : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d), ∀ i : ι, q i = A (p i) := by
  have hker := ker_stressMatrix_eq_range_stressAffineEvalMap hp hpω (by omega)
  have hcoord_mem : ∀ k : Fin d,
      (fun i ↦ q i k) ∈ LinearMap.range (stressAffineEvalMap p) := fun k ↦ by
    let πk : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x k
        map_add' := fun x y ↦ rfl
        map_smul' := fun c x ↦ rfl }
    have hmul : stressMatrix ω *ᵥ (πk ∘ q) = 0 :=
      hqω.1.isEquilibriumStress_iff_dual_mulVec_eq_zero.mp hqω πk
    have hmem : (fun i ↦ q i k) ∈ LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hmul
    rwa [hker] at hmem
  choose φ hφ using hcoord_mem
  let L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ (φ k).1 x
      map_add' := fun x y ↦ by ext k; simp [map_add]
      map_smul' := fun c x ↦ by ext k; simp [map_smul] }
  let t : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ (φ k).2
  let A : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ L x + t
      linear := L
      map_vadd' := fun x v ↦ by simp only [vadd_eq_add, map_add]; abel }
  refine ⟨A, fun i ↦ ?_⟩
  ext k
  have hik := congr_fun (hφ k) i
  rw [stressAffineEvalMap_apply] at hik
  simp [A, L, t, hik]

end AffineImageStressKernel

/-! ### Section 3: Orthogonal Projections Preserve Rigidity -/

section OrthogonalProjections

/-- Orthogonal coordinate projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) retaining the
first $d$ coordinates. -/
noncomputable def projCoord {D d : ℕ} (hle : d ≤ D) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (Fin.castLE hle k)
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
    1
    fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
      have hsub : Finset.univ.image (Fin.castLE hle) ⊆ (Finset.univ : Finset (Fin D)) :=
        Finset.subset_univ _
      calc ∑ k : Fin d, x (Fin.castLE hle k) ^ 2
          = ∑ r ∈ Finset.univ.image (Fin.castLE hle), x r ^ 2 := by
              rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hle hab]
        _ ≤ ∑ r : Fin D, x r ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Definitional unfolding of `EuclideanGeometry.projCoord`. -/
theorem projCoord_def {D d : ℕ} (hle : d ≤ D) :
    (projCoord hle : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ WithLp.toLp 2 fun k ↦ x (Fin.castLE hle k) :=
  rfl

/-- Coordinatewise evaluation of `EuclideanGeometry.projCoord`. -/
@[simp, grind =] theorem projCoord_apply {D d : ℕ} (hle : d ≤ D)
    (x : EuclideanSpace ℝ (Fin D)) (k : Fin d) :
    projCoord hle x k = x (Fin.castLE hle k) :=
  rfl

/-- `projCoord hle` is surjective. -/
theorem projCoord_surjective {D d : ℕ} (hle : d ≤ D) : Function.Surjective (projCoord hle) :=
  fun y ↦ ⟨WithLp.toLp 2 fun r : Fin D ↦ if hr : r.val < d then y ⟨r.val, hr⟩ else 0, by
    ext k
    simp [projCoord_apply]⟩

private lemma affineSpan_range_comp_of_surjective {ι V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {p : ι → V} (hp : affineSpan ℝ (Set.range p) = ⊤)
    {T : V →ₗ[ℝ] W} (hT : Function.Surjective T) :
    affineSpan ℝ (Set.range (T ∘ p)) = ⊤ := by
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V hp
  have hspanV : Submodule.span ℝ (Set.range fun j : ι ↦ p j - p i₀) = ⊤ := by
    have hd := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p i₀,
      AffineSubspace.direction_top] at hd
  have himg : T '' (Set.range fun j : ι ↦ p j - p i₀) =
      Set.range fun j : ι ↦ T (p j) - T (p i₀) := by
    ext w
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨v, ⟨j, hj⟩, hw⟩ ↦ ⟨j, by rw [← hw, ← hj, map_sub]⟩,
      fun ⟨j, hj⟩ ↦ ⟨p j - p i₀, ⟨j, rfl⟩, by rw [map_sub, hj]⟩⟩
  have hspanW : Submodule.span ℝ (Set.range fun j : ι ↦ T (p j) - T (p i₀)) = ⊤ := by
    rw [← himg, ← LinearMap.map_span, hspanV, Submodule.map_top, LinearMap.range_eq_top.mpr hT]
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨T (p i₀), mem_affineSpan ℝ ⟨i₀, rfl⟩, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ (T ∘ p) i₀]
  exact hspanW

/-- Orthogonal projection onto a submodule preserves `affineSpan ℝ (Set.range p) = ⊤`. -/
theorem affineSpan_range_comp_orthogonalProjectionOnto {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] {p : ι → V}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    affineSpan ℝ (Set.range (W.orthogonalProjectionOnto ∘ p)) = ⊤ :=
  affineSpan_range_comp_of_surjective hp fun w ↦
    ⟨(w : V), W.orthogonalProjectionOnto_mem_subspace_eq_self w⟩

/-- Coordinate projection `projCoord hle` preserves `affineSpan ℝ (Set.range p) = ⊤`. -/
theorem affineSpan_range_comp_projCoord {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {p : ι → EuclideanSpace ℝ (Fin D)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    affineSpan ℝ (Set.range (projCoord hle ∘ p)) = ⊤ :=
  affineSpan_range_comp_of_surjective hp (projCoord_surjective hle)

private lemma norm_sub_sq_starProjection_add_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] (x y : V) :
    ‖x - y‖ ^ 2 =
      ‖W.starProjection x - W.starProjection y‖ ^ 2 +
        ‖Wᗮ.starProjection x - Wᗮ.starProjection y‖ ^ 2 := by
  simpa only [← map_sub] using W.norm_sq_eq_add_norm_sq_starProjection (x - y)

private lemma norm_sub_sq_orthogonalProjectionOnto_add_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] (x y : V) :
    ‖x - y‖ ^ 2 =
      ‖W.orthogonalProjectionOnto x - W.orthogonalProjectionOnto y‖ ^ 2 +
        ‖Wᗮ.orthogonalProjectionOnto x - Wᗮ.orthogonalProjectionOnto y‖ ^ 2 := by
  simpa only [← map_sub] using W.norm_sq_eq_add_norm_sq_projection (x - y)

private lemma norm_sub_sq_lift_prod {ι V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] [NormedAddCommGroup U]
    (p : ι → V) (q : ι → U) (i j : ι) :
    let qLift : ι → WithLp 2 (U × Wᗮ) :=
      fun k ↦ WithLp.toLp 2 (q k, Wᗮ.orthogonalProjectionOnto (p k))
    ‖qLift i - qLift j‖ ^ 2 =
      ‖q i - q j‖ ^ 2 +
        ‖Wᗮ.orthogonalProjectionOnto (p i) - Wᗮ.orthogonalProjectionOnto (p j)‖ ^ 2 := by
  intro qLift
  have hsub : qLift i - qLift j =
      WithLp.toLp 2 (q i - q j,
        Wᗮ.orthogonalProjectionOnto (p i) - Wᗮ.orthogonalProjectionOnto (p j)) := rfl
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma norm_sub_sq_lift_prod_iff {ι V U : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] [NormedAddCommGroup U]
    (p : ι → V) (q : ι → U) (i j : ι) :
    ‖(W.starProjection ∘ p) i - (W.starProjection ∘ p) j‖ ^ 2 = ‖q i - q j‖ ^ 2 ↔
      ‖p i - p j‖ ^ 2 =
        ‖WithLp.toLp 2 (q i, Wᗮ.orthogonalProjectionOnto (p i)) -
          WithLp.toLp 2 (q j, Wᗮ.orthogonalProjectionOnto (p j))‖ ^ 2 := by
  dsimp only [Function.comp_apply]
  rw [norm_sub_sq_lift_prod W p q i j, norm_sub_sq_starProjection_add_orthogonal W (p i) (p j)]
  rw [show ‖Wᗮ.orthogonalProjectionOnto (p i) - Wᗮ.orthogonalProjectionOnto (p j)‖ =
      ‖Wᗮ.starProjection (p i) - Wᗮ.starProjection (p j)‖ from rfl]
  constructor <;> intro h <;> linarith

/-- Bar-equivalence to `W.starProjection ∘ p` lifts to bar-equivalence to `p` in
`WithLp 2 (U × Wᗮ)`. -/
theorem areFrameworkEquivalent_comp_starProjection_iff {ι V U : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] [NormedAddCommGroup U]
    {G : SimpleGraph ι} (p : ι → V) (q : ι → U) :
    AreFrameworkEquivalent G (W.starProjection ∘ p) q ↔
      AreFrameworkEquivalent G p
        (fun i ↦ WithLp.toLp 2 (q i, Wᗮ.orthogonalProjectionOnto (p i))) := by
  simp only [areFrameworkEquivalent_iff_norm_sub_sq_eq]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ norm_sub_sq_lift_prod_iff W p q i j

/-- Congruence to `W.starProjection ∘ p` lifts to congruence to `p` in `WithLp 2 (U × Wᗮ)`. -/
theorem areFrameworkCongruent_comp_starProjection_iff {ι V U : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] [NormedAddCommGroup U]
    (p : ι → V) (q : ι → U) :
    AreFrameworkCongruent (W.starProjection ∘ p) q ↔
      AreFrameworkCongruent p
        (fun i ↦ WithLp.toLp 2 (q i, Wᗮ.orthogonalProjectionOnto (p i))) := by
  simp only [areFrameworkCongruent_iff_norm_sub_sq_eq]
  exact forall₂_congr fun i j ↦ norm_sub_sq_lift_prod_iff W p q i j

/-- Cross-space global rigidity in `WithLp 2 (U × Wᗮ)` transfers to cross-space global rigidity
in `U` after orthogonally projecting onto `W` (via `W.starProjection`). -/
theorem IsGloballyRigidIn.comp_starProjection {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] (U : Type*)
    [NormedAddCommGroup U] {G : SimpleGraph ι} {p : ι → V}
    (h : IsGloballyRigidIn (WithLp 2 (U × Wᗮ)) G p) :
    IsGloballyRigidIn U G (W.starProjection ∘ p) := fun q hq ↦
  (areFrameworkCongruent_comp_starProjection_iff W p q).mpr
    (h _ ((areFrameworkEquivalent_comp_starProjection_iff W p q).mp hq))

/-- Cross-space global rigidity in `WithLp 2 (U × Wᗮ)` transfers to cross-space global rigidity
in `U` after orthogonally projecting onto `W` (via `W.orthogonalProjectionOnto`). -/
theorem IsGloballyRigidIn.comp_orthogonalProjectionOnto {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] (U : Type*)
    [NormedAddCommGroup U] {G : SimpleGraph ι} {p : ι → V}
    (h : IsGloballyRigidIn (WithLp 2 (U × Wᗮ)) G p) :
    IsGloballyRigidIn U G (W.orthogonalProjectionOnto ∘ p) := by
  have hnorm : ∀ i j : ι,
      ‖(W.orthogonalProjectionOnto ∘ p) i - (W.orthogonalProjectionOnto ∘ p) j‖ =
        ‖(W.starProjection ∘ p) i - (W.starProjection ∘ p) j‖ := fun i j ↦ rfl
  intro q hq
  have hq' : AreFrameworkEquivalent G (W.starProjection ∘ p) q := fun i j hij ↦
    (hnorm i j).symm.trans (hq hij)
  have hc := h.comp_starProjection W U q hq'
  exact fun i j ↦ (hnorm i j).trans (hc i j)

private lemma norm_sub_sq_lift_subspace_iff {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (p : ι → V) (q : ι → W) (i j : ι) :
    ‖(W.orthogonalProjectionOnto ∘ p) i - (W.orthogonalProjectionOnto ∘ p) j‖ ^ 2 =
        ‖q i - q j‖ ^ 2 ↔
      ‖p i - p j‖ ^ 2 =
        ‖((q i : V) + Wᗮ.starProjection (p i)) - ((q j : V) + Wᗮ.starProjection (p j))‖ ^ 2 := by
  have hsub : ((q i : V) + Wᗮ.starProjection (p i)) - ((q j : V) + Wᗮ.starProjection (p j)) =
      ((q i - q j : W) : V) + (Wᗮ.starProjection (p i) - Wᗮ.starProjection (p j)) := by
    simp only [Submodule.coe_sub]; abel
  have horth : ⟪((q i - q j : W) : V),
      Wᗮ.starProjection (p i) - Wᗮ.starProjection (p j)⟫_ℝ = 0 := by
    rw [← map_sub, real_inner_comm]
    exact (W.mem_orthogonal' _).mp (Wᗮ.starProjection_apply_mem _) _ (q i - q j).property
  rw [hsub, norm_add_sq_real, horth, mul_zero, add_zero, Submodule.norm_coe,
    norm_sub_sq_orthogonalProjectionOnto_add_orthogonal W (p i) (p j)]
  have hnorm_orth : ‖Wᗮ.orthogonalProjectionOnto (p i) - Wᗮ.orthogonalProjectionOnto (p j)‖ =
      ‖Wᗮ.starProjection (p i) - Wᗮ.starProjection (p j)‖ := rfl
  rw [hnorm_orth]
  dsimp only [Function.comp_apply]
  constructor <;> intro h <;> linarith

private lemma areFrameworkEquivalent_lift_subspace_iff {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] {G : SimpleGraph ι}
    (p : ι → V) (q : ι → W) :
    AreFrameworkEquivalent G (W.orthogonalProjectionOnto ∘ p) q ↔
      AreFrameworkEquivalent G p (fun i ↦ (q i : V) + Wᗮ.starProjection (p i)) := by
  simp only [areFrameworkEquivalent_iff_norm_sub_sq_eq]
  exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ norm_sub_sq_lift_subspace_iff W p q i j

private lemma areFrameworkCongruent_lift_subspace_iff {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (p : ι → V) (q : ι → W) :
    AreFrameworkCongruent (W.orthogonalProjectionOnto ∘ p) q ↔
      AreFrameworkCongruent p (fun i ↦ (q i : V) + Wᗮ.starProjection (p i)) := by
  simp only [areFrameworkCongruent_iff_norm_sub_sq_eq]
  exact forall₂_congr fun i j ↦ norm_sub_sq_lift_subspace_iff W p q i j

/-- Orthogonal projection onto a subspace $W \subseteq V$ preserves global rigidity. -/
theorem IsGloballyRigid.comp_orthogonalProjectionOnto {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] {G : SimpleGraph ι}
    {p : ι → V} (h : IsGloballyRigid G p) :
    IsGloballyRigid G (W.orthogonalProjectionOnto ∘ p) := fun q hq ↦
  (areFrameworkCongruent_lift_subspace_iff W p q).mpr
    (h _ ((areFrameworkEquivalent_lift_subspace_iff W p q).mp hq))

private lemma norm_sub_sq_projCoord_split {D d : ℕ} (hle : d ≤ D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ‖x - y‖ ^ 2 = ‖projCoord hle x - projCoord hle y‖ ^ 2 +
      ∑ l : Fin (D - d), ((x - y) ⟨d + l.val, by omega⟩) ^ 2 := by
  let e : Fin d ⊕ Fin (D - d) ≃ Fin D := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hle))
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1

private lemma norm_sub_sq_projCoord_lift {ι : Type*} {D d d' : ℕ} (hle : d ≤ D)
    (p : ι → EuclideanSpace ℝ (Fin D)) (q : ι → EuclideanSpace ℝ (Fin d')) (i j : ι) :
    let qLift : ι → EuclideanSpace ℝ (Fin (d' + (D - d))) := fun k ↦
      WithLp.toLp 2 (Fin.append (q k).ofLp (fun l : Fin (D - d) ↦ p k ⟨d + l.val, by omega⟩))
    ‖qLift i - qLift j‖ ^ 2 =
      ‖q i - q j‖ ^ 2 + ∑ l : Fin (D - d), ((p i - p j) ⟨d + l.val, by omega⟩) ^ 2 := by
  intro qLift
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [qLift, Fin.append_left]
  · exact Finset.sum_congr rfl fun l _ ↦ by simp [qLift, Fin.append_right]

private noncomputable def projCoordLift {ι : Type*} {D : ℕ} (d : ℕ)
    (p : ι → EuclideanSpace ℝ (Fin D)) (q : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun r : Fin D ↦ if hr : r.val < d then q i ⟨r.val, hr⟩ else p i r

private lemma norm_sub_sq_projCoordLift {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    (p : ι → EuclideanSpace ℝ (Fin D)) (q : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    ‖projCoordLift d p q i - projCoordLift d p q j‖ ^ 2 =
      ‖q i - q j‖ ^ 2 + ∑ l : Fin (D - d), ((p i - p j) ⟨d + l.val, by omega⟩) ^ 2 := by
  let e : Fin d ⊕ Fin (D - d) ≃ Fin D := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hle))
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hek : (e (Sum.inl k)).val = k.val := rfl
    simp [projCoordLift, hek, k.isLt]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hel : e (Sum.inr l) = ⟨d + l.val, by omega⟩ := Fin.ext rfl
    have hnot : ¬ (d + l.val < d) := by omega
    simp [projCoordLift, hel, hnot]

/-- Coordinate orthogonal projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves global
rigidity. -/
theorem IsGloballyRigid.comp_projCoord {ι : Type*} {D d : ℕ} (hle : d ≤ D) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin D)} (h : IsGloballyRigid G p) :
    IsGloballyRigid G (projCoord hle ∘ p) := by
  intro q hq
  have hpqLift : AreFrameworkEquivalent G p (projCoordLift d p q) := by
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq] at hq ⊢
    intro i j hij
    rw [norm_sub_sq_projCoordLift hle p q i j, norm_sub_sq_projCoord_split hle (p i) (p j)]
    have hqij := hq hij
    dsimp only [Function.comp_apply] at hqij
    linarith
  have hcong := h (projCoordLift d p q) hpqLift
  rw [areFrameworkCongruent_iff_norm_sub_sq_eq] at hcong ⊢
  intro i j
  have hc := hcong i j
  rw [norm_sub_sq_projCoordLift hle p q i j, norm_sub_sq_projCoord_split hle (p i) (p j)] at hc
  dsimp only [Function.comp_apply]
  linarith

/-- Orthogonal projection onto a subspace $W \subseteq V$ preserves local rigidity. -/
theorem IsLocallyRigid.comp_orthogonalProjectionOnto {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] {G : SimpleGraph ι}
    {p : ι → V} (h : IsLocallyRigid G p) :
    IsLocallyRigid G (W.orthogonalProjectionOnto ∘ p) := by
  let lift : (ι → W) → (ι → V) := fun q i ↦ (q i : V) + Wᗮ.starProjection (p i)
  have hcont : Continuous lift :=
    continuous_pi fun i ↦ (W.subtypeL.continuous.comp (continuous_apply i)).add continuous_const
  have hlift_p : lift (W.orthogonalProjectionOnto ∘ p) = p := funext fun i ↦ by
    simp [lift]
  have htend : Filter.Tendsto lift (𝓝 (W.orthogonalProjectionOnto ∘ p)) (𝓝 p) := by
    convert hcont.continuousAt.tendsto using 2
    exact hlift_p.symm
  refine (htend.eventually h).mono fun q hq heq ↦ ?_
  exact (areFrameworkCongruent_lift_subspace_iff W p q).mpr
    (hq ((areFrameworkEquivalent_lift_subspace_iff W p q).mp heq))

/-- Coordinate orthogonal projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves local
rigidity. -/
theorem IsLocallyRigid.comp_projCoord {ι : Type*} {D d : ℕ} (hle : d ≤ D) {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin D)} (h : IsLocallyRigid G p) :
    IsLocallyRigid G (projCoord hle ∘ p) := by
  let lift : (ι → EuclideanSpace ℝ (Fin d)) → (ι → EuclideanSpace ℝ (Fin D)) :=
    projCoordLift d p
  have hcont : Continuous lift := continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun r ↦ by
      by_cases hr : r.val < d
      · simp only [hr, ↓reduceDIte]
        exact (continuous_apply (⟨r.val, hr⟩ : Fin d)).comp
          ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp (continuous_apply i))
      · simp only [hr, ↓reduceDIte]
        exact continuous_const
  have hlift_p : lift (projCoord hle ∘ p) = p := funext fun i ↦ by
    ext r
    simp only [lift, projCoordLift, Function.comp_apply]
    split_ifs with hr <;> rfl
  have htend : Filter.Tendsto lift (𝓝 (projCoord hle ∘ p)) (𝓝 p) := by
    convert hcont.continuousAt.tendsto using 2
    exact hlift_p.symm
  refine (htend.eventually h).mono fun q hq heq ↦ ?_
  have hpqLift : AreFrameworkEquivalent G p (lift q) := by
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq] at heq ⊢
    intro i j hij
    rw [norm_sub_sq_projCoordLift hle p q i j, norm_sub_sq_projCoord_split hle (p i) (p j)]
    have hqij := heq hij
    dsimp only [Function.comp_apply] at hqij
    linarith
  have hcong := hq hpqLift
  rw [areFrameworkCongruent_iff_norm_sub_sq_eq] at hcong ⊢
  intro i j
  have hc := hcong i j
  rw [norm_sub_sq_projCoordLift hle p q i j, norm_sub_sq_projCoord_split hle (p i) (p j)] at hc
  dsimp only [Function.comp_apply]
  linarith

private noncomputable def prodEuclideanEquiv (d₁ d₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) where
  toFun x := WithLp.toLp 2 (Fin.append x.fst.ofLp x.snd.ofLp)
  invFun y := WithLp.toLp 2
    (WithLp.toLp 2 fun k ↦ y (Fin.castAdd d₂ k), WithLp.toLp 2 fun l ↦ y (Fin.natAdd d₁ l))
  map_add' x y := by
    ext r
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) r
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' c x := by
    ext r
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) r
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  left_inv x := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · ext k; simp [Fin.append_left]
    · ext l; simp [Fin.append_right]
  right_inv y := by
    ext r
    refine Fin.addCases (fun k ↦ ?_) (fun l ↦ ?_) r
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.append_left]
    · exact Finset.sum_congr rfl fun l _ ↦ by simp [Fin.append_right]

/-- Orthogonal projection onto a subspace $W \subseteq V$ of a finite-dimensional real inner
product space preserves universal rigidity. -/
theorem IsUniversallyRigid.comp_orthogonalProjectionOnto {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ V) {G : SimpleGraph ι}
    {p : ι → V} (hur : IsUniversallyRigid G p) :
    IsUniversallyRigid G (W.orthogonalProjectionOnto ∘ p) := by
  intro d' q hq
  let m : ℕ := Module.finrank ℝ Wᗮ
  let b : OrthonormalBasis (Fin m) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let ψ₀ : WithLp 2 (EuclideanSpace ℝ (Fin d') × Wᗮ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.fst, b.repr x.snd)
      invFun := fun y ↦ WithLp.toLp 2 (y.fst, b.repr.symm y.snd)
      map_add' := fun _ _ ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (map_add _ _ _))
      map_smul' := fun _ _ ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (map_smul _ _ _))
      left_inv := fun _ ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (b.repr.symm_apply_apply _))
      right_inv := fun _ ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (b.repr.apply_symm_apply _))
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖x.fst‖ ^ 2 + ‖b.repr x.snd‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
        rw [b.repr.norm_map] }
  let ψ : WithLp 2 (EuclideanSpace ℝ (Fin d') × Wᗮ) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d' + m)) :=
    ψ₀.trans (prodEuclideanEquiv d' m)
  let q₁ : ι → WithLp 2 (EuclideanSpace ℝ (Fin d') × Wᗮ) := fun i ↦
    WithLp.toLp 2 (q i, Wᗮ.orthogonalProjectionOnto (p i))
  let q₂ : ι → EuclideanSpace ℝ (Fin (d' + m)) := ψ ∘ q₁
  have hnorm_ψ : ∀ i j : ι, ‖q₂ i - q₂ j‖ = ‖q₁ i - q₁ j‖ := fun i j ↦ by
    change ‖ψ (q₁ i) - ψ (q₁ j)‖ = ‖q₁ i - q₁ j‖
    rw [← map_sub, ψ.norm_map]
  have hnorm_proj : ∀ i j : ι,
      ‖(W.orthogonalProjectionOnto ∘ p) i - (W.orthogonalProjectionOnto ∘ p) j‖ =
        ‖(W.starProjection ∘ p) i - (W.starProjection ∘ p) j‖ := fun _ _ ↦ rfl
  have hq_star : AreFrameworkEquivalent G (W.starProjection ∘ p) q := fun i j hij ↦
    (hnorm_proj i j).symm.trans (hq hij)
  have hq₁ : AreFrameworkEquivalent G p q₁ :=
    (areFrameworkEquivalent_comp_starProjection_iff W p q).mp hq_star
  have hq₂ : AreFrameworkEquivalent G p q₂ := fun i j hij ↦
    (hq₁ hij).trans (hnorm_ψ i j).symm
  have hcong₂ := hur (d' + m) q₂ hq₂
  have hcong₁ : AreFrameworkCongruent p q₁ := fun i j ↦ (hcong₂ i j).trans (hnorm_ψ i j)
  have hc_star := (areFrameworkCongruent_comp_starProjection_iff W p q).mpr hcong₁
  exact fun i j ↦ (hnorm_proj i j).trans (hc_star i j)

/-- Orthogonal projection `W.starProjection` onto a subspace $W \subseteq V$ of a
finite-dimensional real inner product space preserves universal rigidity. -/
theorem IsUniversallyRigid.comp_starProjection {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ V) {G : SimpleGraph ι}
    {p : ι → V} (hur : IsUniversallyRigid G p) :
    IsUniversallyRigid G (W.starProjection ∘ p) := by
  have h := hur.comp_orthogonalProjectionOnto W
  intro d' q hq
  exact fun i j ↦ h d' q hq i j

/-- Coordinate orthogonal projection $\mathbb{R}^D \to \mathbb{R}^d$ ($d \le D$) preserves
universal rigidity. -/
theorem IsUniversallyRigid.comp_projCoord {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin D)} (hur : IsUniversallyRigid G p) :
    IsUniversallyRigid G (projCoord hle ∘ p) := by
  intro d' q hq
  let qLift : ι → EuclideanSpace ℝ (Fin (d' + (D - d))) := fun i ↦
    WithLp.toLp 2 (Fin.append (q i).ofLp (fun l : Fin (D - d) ↦ p i ⟨d + l.val, by omega⟩))
  have hpqLift : AreFrameworkEquivalent G p qLift := by
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq] at hq ⊢
    intro i j hij
    rw [norm_sub_sq_projCoord_lift hle p q i j, norm_sub_sq_projCoord_split hle (p i) (p j)]
    have hqij := hq hij
    dsimp only [Function.comp_apply] at hqij
    linarith
  have hcong := hur (d' + (D - d)) qLift hpqLift
  rw [areFrameworkCongruent_iff_norm_sub_sq_eq] at hcong ⊢
  intro i j
  have hc := hcong i j
  rw [norm_sub_sq_projCoord_lift hle p q i j, norm_sub_sq_projCoord_split hle (p i) (p j)] at hc
  dsimp only [Function.comp_apply]
  linarith

/-- Orthogonal projection onto a subspace $W \subseteq V$ preserves infinitesimal rigidity whenever
the projected configuration affinely spans $W$. -/
theorem IsInfinitesimallyRigid.comp_orthogonalProjectionOnto {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] {G : SimpleGraph ι}
    {pHat : ι → V} (hrig : IsInfinitesimallyRigid G pHat)
    (hspan : affineSpan ℝ (Set.range (W.orthogonalProjectionOnto ∘ pHat)) = ⊤) :
    IsInfinitesimallyRigid G (W.orthogonalProjectionOnto ∘ pHat) := by
  let p : ι → W := W.orthogonalProjectionOnto ∘ pHat
  have hinner_lift : ∀ (u : ι → W) (i j : ι),
      ⟪pHat i - pHat j, (u i : V) - (u j : V)⟫_ℝ = ⟪p i - p j, u i - u j⟫_ℝ := fun u i j ↦ by
    have hdec : pHat i - pHat j =
        ((p i - p j : W) : V) + Wᗮ.starProjection (pHat i - pHat j) := by
      have hsum := W.starProjection_add_starProjection_orthogonal (pHat i - pHat j)
      simpa [p, Submodule.coe_orthogonalProjectionOnto_apply, map_sub] using hsum.symm
    have horth : ⟪Wᗮ.starProjection (pHat i - pHat j), ((u i - u j : W) : V)⟫_ℝ = 0 :=
      (W.mem_orthogonal' _).mp (Wᗮ.starProjection_apply_mem _) _ (u i - u j).property
    rw [hdec]
    change ⟪((p i - p j : W) : V) + Wᗮ.starProjection (pHat i - pHat j),
      ((u i - u j : W) : V)⟫_ℝ = ⟪p i - p j, u i - u j⟫_ℝ
    rw [inner_add_left, horth, add_zero]
    rfl
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm (fun u hu ↦ ?_)
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu
  let uHat : ι → V := fun i ↦ (u i : V)
  have huHat : uHat ∈ LinearMap.ker (asimowRothRigidityMap G pHat) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro i j hij
    rw [hinner_lift u i j]
    exact hu i j hij
  obtain ⟨v, hv, hvu⟩ :=
    mem_trivialFlexSubmodule_iff.mp ((isInfinitesimallyRigid_iff.mp hrig) ▸ huHat)
  have hall : u ∈ LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph ι) p) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro i j _
    rw [← hinner_lift u i j]
    have hvi : uHat i = v (pHat i) := (congr_fun hvu i).symm
    have hvj : uHat j = v (pHat j) := (congr_fun hvu j).symm
    change ⟪pHat i - pHat j, uHat i - uHat j⟫_ℝ = 0
    rw [hvi, hvj, real_inner_comm]
    exact hv (pHat i) (pHat j)
  exact (isInfinitesimallyRigid_iff.mp (isInfinitesimallyRigid_top_of_affineSpan_eq_top p hspan)) ▸
    hall

/-- Orthogonal projection of an affinely spanning infinitesimally rigid framework onto any subspace
$W \subseteq V$ is infinitesimally rigid. -/
theorem IsInfinitesimallyRigid.comp_orthogonalProjectionOnto_of_affineSpan_eq_top {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {G : SimpleGraph ι} {pHat : ι → V}
    (hrig : IsInfinitesimallyRigid G pHat) (hspan : affineSpan ℝ (Set.range pHat) = ⊤) :
    IsInfinitesimallyRigid G (W.orthogonalProjectionOnto ∘ pHat) :=
  hrig.comp_orthogonalProjectionOnto W (affineSpan_range_comp_orthogonalProjectionOnto W hspan)

/-- Coordinate orthogonal projection `projCoord hle` preserves infinitesimal rigidity whenever the
projected configuration affinely spans $\mathbb{R}^d$. -/
theorem IsInfinitesimallyRigid.comp_projCoord {ι : Type*} {D d : ℕ} (hle : d ≤ D)
    {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    (hrig : IsInfinitesimallyRigid G pHat)
    (hspan : affineSpan ℝ (Set.range (projCoord hle ∘ pHat)) = ⊤) :
    IsInfinitesimallyRigid G (projCoord hle ∘ pHat) := by
  let p : ι → EuclideanSpace ℝ (Fin d) := projCoord hle ∘ pHat
  let lift : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun r : Fin D ↦ if hr : r.val < d then v ⟨r.val, hr⟩ else 0
      map_add' := fun x y ↦ by
        ext r
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext r
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hinner_lift : ∀ (u : ι → EuclideanSpace ℝ (Fin d)) (i j : ι),
      ⟪pHat i - pHat j, lift (u i) - lift (u j)⟫_ℝ = ⟪p i - p j, u i - u j⟫_ℝ := fun u i j ↦ by
    rw [← map_sub]
    let e : Fin d ⊕ Fin (D - d) ≃ Fin D := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hle))
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin d, (lift (u i - u j)) (e (Sum.inl k)) *
        (pHat i (e (Sum.inl k)) - pHat j (e (Sum.inl k))) =
        ∑ k : Fin d, (u i k - u j k) * (p i k - p j k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hek : e (Sum.inl k) = Fin.castLE hle k := Fin.ext rfl
      rw [hek]
      simp [p, projCoord_apply, lift, k.isLt]
    have h2 : ∑ l : Fin (D - d), (lift (u i - u j)) (e (Sum.inr l)) *
        (pHat i (e (Sum.inr l)) - pHat j (e (Sum.inr l))) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hel : e (Sum.inr l) = ⟨d + l.val, by omega⟩ := Fin.ext rfl
        have hnot : ¬ (d + l.val < d) := by omega
        simp [lift, hel, hnot]
    rw [h1, h2, add_zero]
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm (fun u hu ↦ ?_)
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu
  let uHat : ι → EuclideanSpace ℝ (Fin D) := fun i ↦ lift (u i)
  have huHat : uHat ∈ LinearMap.ker (asimowRothRigidityMap G pHat) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro i j hij
    rw [hinner_lift u i j]
    exact hu i j hij
  obtain ⟨v, hv, hvu⟩ :=
    mem_trivialFlexSubmodule_iff.mp ((isInfinitesimallyRigid_iff.mp hrig) ▸ huHat)
  have hall : u ∈ LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph ι) p) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro i j _
    rw [← hinner_lift u i j]
    have hvi : uHat i = v (pHat i) := (congr_fun hvu i).symm
    have hvj : uHat j = v (pHat j) := (congr_fun hvu j).symm
    change ⟪pHat i - pHat j, uHat i - uHat j⟫_ℝ = 0
    rw [hvi, hvj, real_inner_comm]
    exact hv (pHat i) (pHat j)
  exact (isInfinitesimallyRigid_iff.mp (isInfinitesimallyRigid_top_of_affineSpan_eq_top p hspan)) ▸
    hall

/-- Coordinate orthogonal projection `projCoord hle` of an affinely spanning infinitesimally
rigid framework is infinitesimally rigid. -/
theorem IsInfinitesimallyRigid.comp_projCoord_of_affineSpan_eq_top {ι : Type*} {D d : ℕ}
    (hle : d ≤ D) {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    (hrig : IsInfinitesimallyRigid G pHat) (hspan : affineSpan ℝ (Set.range pHat) = ⊤) :
    IsInfinitesimallyRigid G (projCoord hle ∘ pHat) :=
  hrig.comp_projCoord hle (affineSpan_range_comp_projCoord hle hspan)

end OrthogonalProjections

/-! ### Section 4: Linear and Affine Invariance of Universal Rigidity -/

section AffineInvarianceAndProjectionStress

private theorem isUniversallyRigid_smul_ne_zero {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : SimpleGraph ι} {p : ι → V} {c : ℝ} (hc : c ≠ 0)
    (hur : IsUniversallyRigid G p) : IsUniversallyRigid G (fun i ↦ c • p i) := by
  intro d' q hq
  let q' : ι → EuclideanSpace ℝ (Fin d') := fun i ↦ c⁻¹ • q i
  have hnorm_q : ∀ i j : ι, ‖q' i - q' j‖ = |c|⁻¹ * ‖q i - q j‖ := fun i j ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv]
  have hnorm_p : ∀ i j : ι, ‖c • p i - c • p j‖ = |c| * ‖p i - p j‖ := fun i j ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have hq' : AreFrameworkEquivalent G p q' := fun i j hij ↦ by
    have hij_q := hq hij
    rw [hnorm_p] at hij_q
    rw [hnorm_q, ← hij_q, inv_mul_cancel_left₀ habs]
  have hcong := hur d' q' hq'
  intro i j
  have hcij := hcong i j
  rw [hnorm_q] at hcij
  rw [hnorm_p, hcij, mul_inv_cancel_left₀ habs]

/-- **Linear invariance of universal rigidity**: post-composing a universally rigid framework in
a finite-dimensional real inner product space $E$ with any (possibly singular) linear map
$T \colon E \to_{\mathbb{R}} F$ yields a universally rigid framework in $F$, via spectral dilation
of $T^\dagger T$ into $F \times \mathbb{R}^{\dim E}$ followed by orthogonal projection. -/
theorem IsUniversallyRigid.comp_linearMap {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {G : SimpleGraph ι} {p : ι → E}
    (T : E →ₗ[ℝ] F) (hur : IsUniversallyRigid G p) : IsUniversallyRigid G (T ∘ p) := by
  let n : ℕ := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let S : E →ₗ[ℝ] E := LinearMap.adjoint T ∘ₗ T
  have hS : S.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T
  let b : OrthonormalBasis (Fin n) ℝ E := hS.eigenvectorBasis hn
  let μ : Fin n → ℝ := hS.eigenvalues hn
  have hμ_nonneg : ∀ k : Fin n, 0 ≤ μ k := fun k ↦ by
    have hev : S (b k) = μ k • b k := hS.apply_eigenvectorBasis hn k
    have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
    have hsq : ‖T (b k)‖ ^ 2 = μ k := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
      change ⟪b k, S (b k)⟫_ℝ = μ k
      rw [hev, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    exact hsq ▸ sq_nonneg ‖T (b k)‖
  let M : ℝ := 1 + ∑ k : Fin n, μ k
  have hM_ge_one : 1 ≤ M := by
    have hsum : 0 ≤ ∑ k : Fin n, μ k := Finset.sum_nonneg fun k _ ↦ hμ_nonneg k
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_sq_ge : M ≤ M ^ 2 := by nlinarith
  have hcoeff_nonneg : ∀ k : Fin n, 0 ≤ 1 - μ k / M ^ 2 := fun k ↦ by
    have hle_sum : μ k ≤ ∑ j : Fin n, μ j :=
      Finset.single_le_sum (fun j _ ↦ hμ_nonneg j) (Finset.mem_univ k)
    have hle_Msq : μ k ≤ M ^ 2 := by linarith
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hM_pos)]
    exact hle_Msq
  let f₂ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ Real.sqrt (1 - μ k / M ^ 2) * ⟪b k, x⟫_ℝ
      map_add' := fun x y ↦ by
        ext k
        simp only [PiLp.add_apply, inner_add_right, mul_add]
      map_smul' := fun c x ↦ by
        ext k
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]
        ring }
  let f : E →ₗ[ℝ] WithLp 2 (F × EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (F × EuclideanSpace ℝ (Fin n))).symm.toLinearMap.comp
      ((M⁻¹ • T).prod f₂)
  have hTx_norm : ∀ x : E, ‖T x‖ ^ 2 = ∑ k : Fin n, μ k * ⟪b k, x⟫_ℝ ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
    change ⟪x, S x⟫_ℝ = _
    rw [← b.repr.inner_map_map x (S x), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heig : b.repr (S x) k = μ k * b.repr x k := hS.eigenvectorBasis_apply_self_apply hn x k
    rw [heig, b.repr_apply_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hf_norm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖M⁻¹ • T x‖ ^ 2 + ‖f₂ x‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hTx_norm x, Finset.mul_sum,
      EuclideanSpace.norm_sq_eq]
    simp only [f₂, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ k : Fin n,
        (Real.sqrt (1 - μ k / M ^ 2) * ⟪b k, x⟫_ℝ) ^ 2 =
          (1 - μ k / M ^ 2) * ⟪b k, x⟫_ℝ ^ 2 := fun k ↦ by
      rw [mul_pow, Real.sq_sqrt (hcoeff_nonneg k)]
    simp_rw [hterm, ← Finset.sum_add_distrib]
    have hcombine : ∀ k : Fin n,
        (M ^ 2)⁻¹ * (μ k * ⟪b k, x⟫_ℝ ^ 2) + (1 - μ k / M ^ 2) * ⟪b k, x⟫_ℝ ^ 2 =
          ⟪b k, x⟫_ℝ ^ 2 := fun k ↦ by
      rw [div_eq_mul_inv]
      ring
    simp_rw [hcombine]
    have hn' := b.repr.norm_map x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq] at hn'
    simpa only [Real.norm_eq_abs, sq_abs, b.repr_apply_apply] using hn'
  have hur_f : IsUniversallyRigid G (f ∘ p) := by
    intro d' q hq
    have hf_sub : ∀ i j : ι, ‖(f ∘ p) i - (f ∘ p) j‖ = ‖p i - p j‖ := fun i j ↦ by
      change ‖f (p i) - f (p j)‖ = ‖p i - p j‖
      rw [← map_sub, hf_norm]
    have hpq : AreFrameworkEquivalent G p q := fun i j hij ↦ (hf_sub i j).symm.trans (hq hij)
    have hcong := hur d' q hpq
    exact fun i j ↦ (hf_sub i j).trans (hcong i j)
  have hur_scaled : IsUniversallyRigid G (fun i ↦ M⁻¹ • T (p i)) := by
    intro d' q hq
    let q₁ : ι → WithLp 2 (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n)) := fun i ↦
      WithLp.toLp 2 (q i, (f (p i)).snd)
    let q₂ : ι → EuclideanSpace ℝ (Fin (d' + n)) := prodEuclideanEquiv d' n ∘ q₁
    have hnorm_q₂ : ∀ i j : ι, ‖q₂ i - q₂ j‖ ^ 2 =
        ‖q i - q j‖ ^ 2 + ‖(f (p i)).snd - (f (p j)).snd‖ ^ 2 := fun i j ↦ by
      change ‖prodEuclideanEquiv d' n (q₁ i) - prodEuclideanEquiv d' n (q₁ j)‖ ^ 2 = _
      rw [← map_sub, (prodEuclideanEquiv d' n).norm_map]
      have hsub : q₁ i - q₁ j = WithLp.toLp 2 (q i - q j, (f (p i)).snd - (f (p j)).snd) := rfl
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hnorm_f : ∀ i j : ι, ‖(f ∘ p) i - (f ∘ p) j‖ ^ 2 =
        ‖M⁻¹ • T (p i) - M⁻¹ • T (p j)‖ ^ 2 + ‖(f (p i)).snd - (f (p j)).snd‖ ^ 2 := fun i j ↦ by
      have hsub : (f ∘ p) i - (f ∘ p) j =
          WithLp.toLp 2 (M⁻¹ • T (p i) - M⁻¹ • T (p j), (f (p i)).snd - (f (p j)).snd) := rfl
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hq₂ : AreFrameworkEquivalent G (f ∘ p) q₂ := by
      rw [areFrameworkEquivalent_iff_norm_sub_sq_eq] at hq ⊢
      intro i j hij
      rw [hnorm_f i j, hnorm_q₂ i j, hq hij]
    have hcong := hur_f (d' + n) q₂ hq₂
    rw [areFrameworkCongruent_iff_norm_sub_sq_eq] at hcong ⊢
    intro i j
    have hcij := hcong i j
    rw [hnorm_f i j, hnorm_q₂ i j] at hcij
    linarith
  have hur_rescaled := isUniversallyRigid_smul_ne_zero hM_pos.ne' hur_scaled
  have hfun : (fun i ↦ M • (M⁻¹ • T (p i))) = T ∘ p :=
    funext fun i ↦ smul_inv_smul₀ hM_pos.ne' (T (p i))
  rwa [hfun] at hur_rescaled

/-- **Affine invariance of universal rigidity**: post-composing a universally rigid framework in a
finite-dimensional real inner product space $E$ with any (possibly singular) affine map
$A \colon E \to_{\mathbb{R}} F$ yields a universally rigid framework in $F$. -/
theorem IsUniversallyRigid.comp_affineMap {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {G : SimpleGraph ι} {p : ι → E}
    (A : E →ᵃ[ℝ] F) (hur : IsUniversallyRigid G p) : IsUniversallyRigid G (A ∘ p) := by
  have hur_lin := hur.comp_linearMap A.linear
  let Φ : F ≃ᵃⁱ[ℝ] F := AffineIsometryEquiv.vaddConst ℝ (A 0)
  have hcomp : Φ ∘ (A.linear ∘ p) = A ∘ p := funext fun i ↦ by
    change A.linear (p i) +ᵥ A 0 = A (p i)
    rw [← A.map_vadd 0 (p i), vadd_eq_add, add_zero]
  rw [← hcomp]
  exact (isUniversallyRigid_comp_affineIsometryEquiv_iff Φ G (A.linear ∘ p)).mpr hur_lin

/-- Projection-stress universal rigidity criterion: if $(G, \hat p)$ in $\mathbb{R}^D$ is
super-stable with respect to a positive-semidefinite equilibrium stress $\omega$ of rank
$|\iota| - (D + 1)$ and $p \colon \iota \to \mathbb{R}^d$ shares the equilibrium stress $\omega$,
then $p$ is an affine image of $\hat p$ and hence $(G, p)$ is universally rigid (even when
$\mathrm{rank}(\Omega(\omega)) = |\iota| - D - 1 < |\iota| - d - 1$). -/
theorem isUniversallyRigid_of_posSemidef_stressMatrix_le_rank {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D d : ℕ} {G : SimpleGraph ι} {pHat : ι → EuclideanSpace ℝ (Fin D)}
    {p : ι → EuclideanSpace ℝ (Fin d)} {ω : ι → ι → ℝ}
    (hpHatω : IsEquilibriumStress G pHat ω) (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank + D + 1 = Fintype.card ι)
    (hconic : ¬ OnConicAtInfinity G pHat) (hpω : IsEquilibriumStress G p ω) :
    IsUniversallyRigid G p := by
  have hss : IsSuperStable G pHat := ⟨ω, hpHatω, hpsd, hrank, hconic⟩
  have hspan := hss.affineSpan_eq_top
  have hur_hat := hss.isUniversallyRigid
  obtain ⟨A, hA⟩ := exists_affineMap_of_isEquilibriumStress_rank hspan hpHatω hrank hpω
  have hp_eq : p = A ∘ pHat := funext hA
  rw [hp_eq]
  exact hur_hat.comp_affineMap A

end AffineInvarianceAndProjectionStress

/-! ### Section 5: Density of Generic Configurations -/

section GenericDensity

private lemma exists_algebraicIndependent_mem_Ioo :
    ∀ (n : ℕ) {a b : Fin n → ℝ}, (∀ k : Fin n, a k < b k) →
      ∃ c : Fin n → ℝ, (∀ k : Fin n, c k ∈ Set.Ioo (a k) (b k)) ∧ AlgebraicIndependent ℚ c
  | 0, _, _, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k,
      algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective ℚ ℝ)⟩
  | n + 1, a, b, hab => by
    obtain ⟨c₀, hc₀_mem, hc₀_ind⟩ :=
      exists_algebraicIndependent_mem_Ioo n (fun k ↦ hab k.castSucc)
    let K := Algebra.adjoin ℚ (Set.range c₀)
    have hK_le : Cardinal.mk K ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr hc₀_ind.aevalEquiv.toEquiv.symm]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
    have _ : Countable K := Cardinal.mk_le_aleph0_iff.mp hK_le
    have hpoly_le : Cardinal.mk (Polynomial K) ≤ Cardinal.aleph0 :=
      Polynomial.cardinalMk_le_max.trans (max_le (Cardinal.mk_le_aleph0) le_rfl)
    have _ : Countable (Polynomial K) := Cardinal.mk_le_aleph0_iff.mp hpoly_le
    let S : Set ℝ := {r : ℝ | IsAlgebraic K r}
    have hS_eq : S = ⋃ P : {P : Polynomial K // P ≠ 0},
        {r : ℝ | Polynomial.aeval r P.val = 0} := by
      ext r
      simp only [S, Set.mem_ofPred_eq, IsAlgebraic, Set.mem_iUnion, Subtype.exists, exists_prop]
    have hS_cnt : S.Countable := by
      rw [hS_eq]
      refine Set.countable_iUnion fun P ↦ ?_
      have hmap_ne : P.val.map (algebraMap K ℝ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K ℝ)).2 P.property
      have hroot_eq : {r : ℝ | Polynomial.aeval r P.val = 0} =
          ((P.val.map (algebraMap K ℝ)).roots.toFinset : Set ℝ) := by
        ext r
        simp [Polynomial.mem_roots hmap_ne, Polynomial.IsRoot, Polynomial.aeval_def,
          Polynomial.eval_map]
      rw [hroot_eq]
      exact Finset.finite_toSet _ |>.countable
    have hIoo_ncnt : ¬ (Set.Ioo (a (Fin.last n)) (b (Fin.last n))).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff, not_le]
      exact hab (Fin.last n)
    have hdiff_ne : (Set.Ioo (a (Fin.last n)) (b (Fin.last n)) \ S).Nonempty := by
      by_contra! hempty
      rw [Set.sdiff_eq_empty] at hempty
      exact hIoo_ncnt (hS_cnt.mono hempty)
    obtain ⟨r, hr_mem, hr_trans⟩ := hdiff_ne
    have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin n) ↦ o.elim r c₀) :=
      (hc₀_ind.option_iff_transcendental r).mpr hr_trans
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o ↦ o.elim (Fin.last n) Fin.castSucc
        invFun := Fin.lastCases none some
        left_inv := fun o ↦ by cases o <;> simp
        right_inv := fun k ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }
    have hc_ind : AlgebraicIndependent ℚ (Fin.snoc c₀ r) := by
      refine (algebraicIndependent_equiv' e ?_).mp hopt
      ext o
      cases o <;> simp [e]
    refine ⟨Fin.snoc c₀ r, fun k ↦ ?_, hc_ind⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa using hr_mem
    · simpa using hc₀_mem i

/-- The set of $\mathbb{Q}$-generic configurations is dense in the space of all finite
configurations $\iota \to \mathbb{R}^d$. -/
theorem dense_isGenericConfig (ι : Type*) [Finite ι] (d : ℕ) :
    Dense {p : ι → EuclideanSpace ℝ (Fin d) | IsGenericConfig p} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [dense_iff_inter_open]
  intro U hU ⟨p₀, hp₀⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨s, t, ht, hsub⟩ := hU p₀ hp₀
  have hball : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧
      (i ∈ s → Metric.ball (p₀ i) δ ⊆ t i) := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (ht i hi).1 (p₀ i) (ht i hi).2
      exact ⟨δ, hδ_pos, fun _ ↦ hδ_sub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hi h).elim⟩
  choose δ hδ_pos hδ_sub using hball
  let ε : ι → ℝ := fun i ↦ δ i / ((d : ℝ) + 1)
  have hε_pos : ∀ i : ι, 0 < ε i := fun i ↦ div_pos (hδ_pos i) (by positivity)
  let N : ℕ := Fintype.card (ι × Fin d)
  let e : Fin N ≃ ι × Fin d := (Fintype.equivFin (ι × Fin d)).symm
  let a : Fin N → ℝ := fun m ↦ p₀ (e m).1 (e m).2 - ε (e m).1
  let b : Fin N → ℝ := fun m ↦ p₀ (e m).1 (e m).2 + ε (e m).1
  have hab : ∀ m : Fin N, a m < b m := fun m ↦ by
    dsimp only [a, b]
    linarith [hε_pos (e m).1]
  obtain ⟨c, hc_mem, hc_ind⟩ := exists_algebraicIndependent_mem_Ioo N hab
  let q : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun k ↦ c (e.symm (i, k))
  have hq_gen : IsGenericConfig q := by
    rw [isGenericConfig_iff]
    have hcomp : (fun x : ι × Fin d ↦ q x.1 x.2) = c ∘ e.symm := funext fun x ↦ rfl
    rw [hcomp]
    exact hc_ind.comp e.symm e.symm.injective
  have hq_mem : q ∈ U := by
    refine hsub fun i hi ↦ hδ_sub i hi ?_
    rw [Metric.mem_ball, dist_eq_norm]
    rw [← sq_lt_sq₀ (norm_nonneg _) (hδ_pos i).le, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hcoord_sq : ∀ k : Fin d, (q i k - p₀ i k) ^ 2 < ε i ^ 2 := fun k ↦ by
      have hm := hc_mem (e.symm (i, k))
      dsimp only [a, b] at hm
      simp only [e.apply_symm_apply] at hm
      have hqk : q i k = c (e.symm (i, k)) := rfl
      rw [← hqk] at hm
      have habs : |q i k - p₀ i k| < ε i := abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      nlinarith [abs_nonneg (q i k - p₀ i k), hε_pos i, sq_abs (q i k - p₀ i k)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [sq_pos_iff, (hδ_pos i).ne']
    · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      have hlt : ∑ k : Fin d, (q i k - p₀ i k) ^ 2 < ∑ _k : Fin d, ε i ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hcoord_sq k
      have hsum_eq : ∑ _k : Fin d, ε i ^ 2 = (d : ℝ) * ε i ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hle_delta : (d : ℝ) * ε i ^ 2 ≤ δ i ^ 2 := by
        dsimp only [ε]
        have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hd_le : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hpos)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hd_le (sq_nonneg (δ i))
      exact hlt.trans_le (hsum_eq ▸ hle_delta)
  exact ⟨q, hq_mem, hq_gen⟩

/-- Every nonempty open set of finite configurations $\iota \to \mathbb{R}^d$ contains a
$\mathbb{Q}$-generic configuration. -/
theorem exists_isGenericConfig_of_isOpen_nonempty {ι : Type*} [Finite ι] {d : ℕ}
    {U : Set (ι → EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p ∈ U, IsGenericConfig p :=
  let ⟨p, hp_gen, hpU⟩ := (dense_isGenericConfig ι d).exists_mem_open hU hne
  ⟨p, hpU, hp_gen⟩

/-- Every open metric ball around a finite configuration $p \colon \iota \to \mathbb{R}^d$
contains a $\mathbb{Q}$-generic configuration. -/
theorem exists_isGenericConfig_mem_ball {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ Metric.ball p r, IsGenericConfig q :=
  exists_isGenericConfig_of_isOpen_nonempty Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)

end GenericDensity

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness of super-stability: on the planar unit square $p = ((0,0), (1,0), (1,1),
(0,1))$, $(K_4, p)$ is super-stable via the Cauchy--Connelly equilibrium stress. -/
theorem isSuperStable_top_unitSquareConfig :
    IsSuperStable (⊤ : SimpleGraph (Fin 4)) unitSquareConfig :=
  ⟨unitSquareCauchyStress, isEquilibriumStress_unitSquareCauchyStress,
    posSemidef_stressMatrix_unitSquareCauchyStress,
    by rw [rank_stressMatrix_unitSquareCauchyStress, Fintype.card_fin],
    (hasRigidEdgeDirections_iff_not_onConicAtInfinity affineSpan_range_unitSquareConfig).mp
      (hasRigidEdgeDirections_top unitSquareConfig)⟩

/-- Negative converse witness for orthogonal projections: there exist an affinely spanning
planar configuration $\hat p$ on $C_4$ in $\mathbb{R}^2$ such that $(C_4, \hat p)$ is not globally
rigid in $\mathbb{R}^2$, while its orthogonal coordinate projection to $\mathbb{R}^1$ is
super-stable and universally rigid. -/
theorem exists_isUniversallyRigid_proj_and_not_isGloballyRigid :
    ∃ (G : SimpleGraph (Fin 4)) (pHat : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      affineSpan ℝ (Set.range pHat) = ⊤ ∧
      IsSuperStable G (projCoord (by decide : 1 ≤ 2) ∘ pHat) ∧
      IsUniversallyRigid G (projCoord (by decide : 1 ≤ 2) ∘ pHat) ∧
      ¬ IsGloballyRigid G pHat := by
  let G := SimpleGraph.cycleGraph 4
  let pHat : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1], !₂[2, 1], !₂[4, 0]]
  let p : Fin 4 → EuclideanSpace ℝ (Fin 1) := projCoord (by decide : 1 ≤ 2) ∘ pHat
  have hpHat_span : affineSpan ℝ (Set.range pHat) = ⊤ := by
    have hspan : Submodule.span ℝ (Set.range fun j : Fin 4 ↦ pHat j - pHat 0) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = v 1 • (pHat 1 - pHat 0) +
          ((4 : ℝ)⁻¹ * (v 0 - v 1)) • (pHat 3 - pHat 0) := by
        ext k
        fin_cases k
        · simp [pHat]; ring
        · simp [pHat]
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨pHat 0, mem_affineSpan ℝ ⟨0, rfl⟩, AffineSubspace.mem_top _ _ _⟩
    rw [direction_affineSpan, AffineSubspace.direction_top,
      vectorSpan_range_eq_span_range_vsub_right ℝ pHat 0]
    exact hspan
  let ω : Fin 4 → Fin 4 → ℝ := fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 => 12
    | 1, 2 | 2, 1 => 12
    | 2, 3 | 3, 2 => 6
    | 0, 3 | 3, 0 => -3
    | _, _ => 0
  have hfs : IsFrameworkStress G ω := by
    refine ⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hnot (by decide))
  have hpω : IsEquilibriumStress G p ω := by
    refine ⟨hfs, fun i ↦ ?_⟩
    fin_cases i <;> (ext k; fin_cases k; simp [Fin.sum_univ_four, ω, p, pHat, projCoord_apply]) <;>
      norm_num
  have hpsd : (stressMatrix ω).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hfs.isSymm_stressMatrix, fun x ↦ ?_⟩
    change 0 ≤ x ⬝ᵥ (stressMatrix ω *ᵥ x)
    rw [hfs.dotProduct_stressMatrix_mulVec x]
    have hsum_eq : ∑ i : Fin 4, ∑ j : Fin 4, ω i j * (x i - x j) ^ 2 =
        6 * ((x 0 - x 1) - (x 1 - x 2)) ^ 2 +
        3 * (2 * (x 0 - x 1) - (x 2 - x 3)) ^ 2 +
        3 * (2 * (x 1 - x 2) - (x 2 - x 3)) ^ 2 := by
      simp only [Fin.sum_univ_four, ω]
      ring
    rw [hsum_eq]
    have h0 : 0 ≤ 6 * ((x 0 - x 1) - (x 1 - x 2)) ^ 2 +
        3 * (2 * (x 0 - x 1) - (x 2 - x 3)) ^ 2 +
        3 * (2 * (x 1 - x 2) - (x 2 - x 3)) ^ 2 := by positivity
    linarith
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ := affineSpan_range_comp_projCoord _ hpHat_span
  have hrank : (stressMatrix ω).rank + 1 + 1 = Fintype.card (Fin 4) := by
    let M : Matrix (Fin 4) (Fin 4) ℝ := stressMatrix ω
    have hle : M.rank ≤ 2 := by
      simpa [M, Fintype.card_fin] using rank_stressMatrix_le_card_sub_succ hp_span hpω
    let v : Fin 2 → LinearMap.range M.mulVecLin := fun k ↦
      match k with
      | 0 => ⟨M *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩
      | 1 => ⟨M *ᵥ Pi.single 1 1, ⟨Pi.single 1 1, rfl⟩⟩
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hcoord : ∀ r : Fin 4, a 0 * M r 0 + a 1 * M r 1 = 0 := fun r ↦ by
        have hr := congrArg (fun z : LinearMap.range M.mulVecLin ↦ z.val r) ha
        simpa [v, Fin.sum_univ_two, Matrix.mulVec_single, mul_comm] using hr
      have hr2 := hcoord 2
      have hr1 := hcoord 1
      have hM20 : M 2 0 = 0 := by simp [M, ω]
      have hM21 : M 2 1 = -12 := by simp [M, ω]
      have hM10 : M 1 0 = -12 := by simp [M, ω]
      have hM11 : M 1 1 = 24 := by
        simp [M, stressMatrix_apply_diag, Fin.sum_univ_four, ω]
        norm_num
      rw [hM20, hM21, mul_zero, zero_add] at hr2
      have ha1 : a 1 = 0 := by linarith
      rw [hM10, hM11, ha1, zero_mul, add_zero] at hr1
      have ha0 : a 0 = 0 := by linarith
      intro k; fin_cases k <;> assumption
    have hge : 2 ≤ M.rank := by
      rw [← M.finrank_range_mulVecLin, ← Fintype.card_fin 2]
      exact hv_li.fintype_card_le_finrank
    rw [Fintype.card_fin]
    change M.rank + 1 + 1 = 4
    omega
  have hconic : ¬ OnConicAtInfinity G p := by
    rintro ⟨Q, hQne, _, hadj⟩
    have hQ00_ne : Q 0 0 ≠ 0 := fun h0 ↦ hQne (by
      ext r s
      fin_cases r; fin_cases s
      exact h0)
    have h01 := hadj (show G.Adj 0 1 by decide)
    have hval : (p 0 - p 1).ofLp ⬝ᵥ (Q *ᵥ (p 0 - p 1).ofLp) = Q 0 0 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, PiLp.sub_apply]
      have hp0 : p 0 0 = 0 := rfl
      have hp1 : p 1 0 = 1 := rfl
      rw [hp0, hp1]
      ring
    exact hQ00_ne (hval.symm.trans h01)
  have hss : IsSuperStable G p := ⟨ω, hpω, hpsd, hrank, hconic⟩
  have hnot_glob : ¬ IsGloballyRigid G pHat := by
    intro hglob
    let qHat : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, 0], !₂[1, -1], !₂[9 / 5, -2 / 5], !₂[4, 0]]
    have hnorm_sq : ∀ x y z w : EuclideanSpace ℝ (Fin 2),
        (‖x - y‖ ^ 2 = ‖z - w‖ ^ 2) ↔
          (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := fun x y z w ↦ by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs]
    have heq : AreFrameworkEquivalent G pHat qHat := by
      rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
      intro i j hij
      rw [hnorm_sq]
      fin_cases i <;> fin_cases j <;>
        first
        | (exfalso; revert hij; decide)
        | (simp [pHat, qHat]; done)
        | (simp [pHat, qHat]; norm_num)
    have h02 := (hnorm_sq (pHat 0) (pHat 2) (qHat 0) (qHat 2)).mp (by rw [hglob qHat heq 0 2])
    simp [pHat, qHat] at h02
    norm_num at h02
  exact ⟨G, pHat, hpHat_span, hss, hss.isUniversallyRigid, hnot_glob⟩

/-- Sharpness of the affine-span hypothesis for infinitesimal rigidity under projections:
$(K_2, ((0, 0), (0, 1)))$ is infinitesimally rigid in $\mathbb{R}^2$, whereas its coordinate
projection onto $\mathbb{R}^1$ collapses both vertices to $0$ and is not infinitesimally rigid. -/
theorem not_isInfinitesimallyRigid_projCoord_verticalK2 :
    ∃ pHat : Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 2)) pHat ∧
      ¬ IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 2))
        (projCoord (by decide : 1 ≤ 2) ∘ pHat) := by
  let pHat : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[0, 1]]
  refine ⟨pHat, ?_, ?_⟩
  · rw [isInfinitesimallyRigid_iff]
    refine le_antisymm (fun u hu ↦ ?_)
      (trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ pHat)
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu
    have h01 := hu 0 1 (by decide)
    simp only [pHat, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
      Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, sub_zero, zero_sub,
      mul_neg, mul_one] at h01
    let α : ℝ := u 1 0 - u 0 0
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ !₂[α * x 1, -(α * x 0)]
        map_add' := fun x y ↦ by ext k; fin_cases k <;> simp <;> ring
        map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp <;> ring }
    have hAskew : IsSkewSymmetricLinearMap A := fun x y ↦ by
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨fun x ↦ A x + u 0, isInfinitesimalRigidMotion_of_skewSymmetric_add_const hAskew (u 0),
      ?_⟩
    ext i k
    fin_cases i <;> fin_cases k <;>
      first
      | (simp [restrictToConfig_apply, A, pHat, α]; done)
      | (simp [restrictToConfig_apply, A, pHat, α]; linarith)
  · intro hrig
    let p := projCoord (by decide : 1 ≤ 2) ∘ pHat
    let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[1]]
    have hu_ker : u ∈ LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph (Fin 2)) p) := by
      rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
      intro i j _
      have hp0 : p 0 = !₂[0] := by ext k; fin_cases k; simp [p, pHat, projCoord_apply]
      have hp1 : p 1 = !₂[0] := by ext k; fin_cases k; simp [p, pHat, projCoord_apply]
      fin_cases i <;> fin_cases j <;> simp [hp0, hp1]
    rw [isInfinitesimallyRigid_iff] at hrig
    obtain ⟨v, _, hvu⟩ := mem_trivialFlexSubmodule_iff.mp (hrig ▸ hu_ker)
    have hp_eq : p 0 = p 1 := by
      ext k; fin_cases k; simp [p, pHat, projCoord_apply]
    have hu0 : u 0 = v (p 0) := (congr_fun hvu 0).symm
    have hu1 : u 1 = v (p 1) := (congr_fun hvu 1).symm
    have heq : u 0 = u 1 := by rw [hu0, hu1, hp_eq]
    have h0 : u 0 0 = 0 := rfl
    have h1 : u 1 0 = 1 := rfl
    have hcontra := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    linarith

end Witnesses

end EuclideanGeometry
