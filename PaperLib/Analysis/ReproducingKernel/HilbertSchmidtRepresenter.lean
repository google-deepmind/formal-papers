module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Hilbert–Schmidt Operator Representer Theorem and Kronecker Gram Identities

This module develops operator-valued representer theory and Hilbert–Schmidt Gram norm bounds for
finite-sample operator regression on real Hilbert spaces:

1. **Nonnegative real Hilbert space operators (`ContinuousLinearMap.IsNonnegOp`)**: the quadratic
   nonnegativity cone $\langle Q w, w \rangle \ge 0$ (without assuming self-adjointness), cone
   closure under addition, nonnegative scaling, adjoints, symmetrized positivity equivalence, and
   congruence stability $A^\dagger Q A$ and $A Q A^\dagger$.
2. **Feature-block projection, pseudoinverse factorization, and representer theorem**: for a finite
   family of bounded feature maps $\varphi : I \to V \to_L W$ with finite-dimensional $V$, the
   block synthesis operator `ContinuousLinearMap.featureBlockOp`, orthogonal range projection
   `ContinuousLinearMap.projOp`, Hilbert–Schmidt norm contraction, observation invariance,
   pseudoinverse factorization preserving `IsNonnegOp`, a concrete strict-contraction witness, and
   existence of a factored minimizer (`ContinuousLinearMap.exists_isMinOn_hilbertSchmidt_nonneg`).
3. **Hilbert–Schmidt Gram norm and Kronecker trace identities**: the finite-dimensional feature
   Gram matrix `ContinuousLinearMap.featureGramMatrix`, Parseval identity
   $\|\Phi M_{\mathrm{op}} \Phi^\dagger\|_{\mathrm{HS}}^2 = \mathrm{tr}(F M F M^\top)$, the
   vectorized Kronecker trace identity, Loewner monotonicity of Kronecker products, and spectral
   lower bounds $\mu^2 \mathrm{tr}(M^\top M) \le \mathrm{tr}(F M F M^\top)$ when $\mu I \le F$.

## Main declarations

- `ContinuousLinearMap.IsNonnegOp`, `ContinuousLinearMap.isNonnegOp_def`,
  `ContinuousLinearMap.isNonnegOp_iff`, `ContinuousLinearMap.IsNonnegOp.zero`,
  `ContinuousLinearMap.IsNonnegOp.add`, `ContinuousLinearMap.IsNonnegOp.smul`,
  `ContinuousLinearMap.IsNonnegOp.adjoint`,
  `ContinuousLinearMap.isNonnegOp_iff_isPositive_add_adjoint`,
  `ContinuousLinearMap.IsNonnegOp.comp_adjoint_left`,
  `ContinuousLinearMap.IsNonnegOp.adjoint_comp_right`.
- `ContinuousLinearMap.featureBlockOp`, `ContinuousLinearMap.featureBlockOp_def`,
  `ContinuousLinearMap.featureBlockOp_apply`, `ContinuousLinearMap.adjoint_featureBlockOp_apply`,
  `ContinuousLinearMap.projOp`, `ContinuousLinearMap.projOp_def`,
  `ContinuousLinearMap.projOp_apply`, `ContinuousLinearMap.IsHilbertSchmidt.projOp`,
  `ContinuousLinearMap.hilbertSchmidtNorm_projOp_le`,
  `ContinuousLinearMap.adjoint_comp_projOp_comp`, `ContinuousLinearMap.IsNonnegOp.projOp`,
  `ContinuousLinearMap.exists_projOp_eq_featureBlockOp`,
  `ContinuousLinearMap.exists_hilbertSchmidtNorm_projOp_lt`,
  `ContinuousLinearMap.exists_isMinOn_hilbertSchmidt_nonneg`.
- `ContinuousLinearMap.featureGramMatrix`, `ContinuousLinearMap.featureGramMatrix_def`,
  `ContinuousLinearMap.featureGramMatrix_apply`,
  `ContinuousLinearMap.featureGramMatrix_eq_toMatrix`,
  `ContinuousLinearMap.isSymm_featureGramMatrix`,
  `ContinuousLinearMap.posSemidef_featureGramMatrix`,
  `ContinuousLinearMap.posSemidef_kronecker_featureGramMatrix`,
  `ContinuousLinearMap.posDef_kronecker_featureGramMatrix`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_comp_adjoint_eq_trace`,
  `ContinuousLinearMap.smul_sq_trace_le_sq_hilbertSchmidtNorm_comp_adjoint`,
  `Matrix.trace_mul_kronecker_vec`, `Matrix.kronecker_le_kronecker`,
  `Matrix.smul_sq_one_le_kronecker`, `Matrix.smul_sq_trace_mul_le_trace_mul_kronecker`.

## References

* Brayan M. Shali, Henk J. van Waarde, *Kernel-based identification of nonlinear
  port-Hamiltonian systems*, arXiv:2606.12163 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Kronecker

namespace ContinuousLinearMap

/-! ### Nonnegative real Hilbert space operators -/

section IsNonnegOp

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A bounded linear operator $Q : W \to_L W$ on a real inner product space is **nonnegative**
if $\langle Q w, w \rangle_{\mathbb{R}} \ge 0$ for all $w \in W$ (without requiring $Q$ to be
self-adjoint). -/
def IsNonnegOp (Q : W →L[ℝ] W) : Prop :=
  ∀ w : W, 0 ≤ ⟪Q w, w⟫_ℝ

/-- Definitional characterization of `ContinuousLinearMap.IsNonnegOp`. -/
theorem isNonnegOp_def (Q : W →L[ℝ] W) :
    Q.IsNonnegOp = ∀ w : W, 0 ≤ ⟪Q w, w⟫_ℝ := by
  rfl

@[grind =]
theorem isNonnegOp_iff (Q : W →L[ℝ] W) :
    Q.IsNonnegOp ↔ ∀ w : W, 0 ≤ ⟪Q w, w⟫_ℝ :=
  Iff.rfl

/-- The zero operator is nonnegative. -/
theorem IsNonnegOp.zero : (0 : W →L[ℝ] W).IsNonnegOp := by
  simp [isNonnegOp_iff]

/-- The sum of two nonnegative operators is nonnegative. -/
theorem IsNonnegOp.add {Q₁ Q₂ : W →L[ℝ] W} (hQ₁ : Q₁.IsNonnegOp) (hQ₂ : Q₂.IsNonnegOp) :
    (Q₁ + Q₂).IsNonnegOp := by
  intro w
  rw [add_apply, inner_add_left]
  exact add_nonneg (hQ₁ w) (hQ₂ w)

/-- Nonnegative scalar multiples of a nonnegative operator are nonnegative. -/
theorem IsNonnegOp.smul {Q : W →L[ℝ] W} (hQ : Q.IsNonnegOp) {c : ℝ} (hc : 0 ≤ c) :
    (c • Q).IsNonnegOp := by
  intro w
  rw [smul_apply, real_inner_smul_left]
  exact mul_nonneg hc (hQ w)

section Complete

variable [CompleteSpace V] [CompleteSpace W]

/-- The Hilbert-space adjoint of a nonnegative operator is nonnegative. -/
theorem IsNonnegOp.adjoint {Q : W →L[ℝ] W} (hQ : Q.IsNonnegOp) : Q.adjoint.IsNonnegOp := by
  intro w
  rw [adjoint_inner_left, real_inner_comm]
  exact hQ w

/-- Over $\mathbb{R}$, an operator $Q$ is nonnegative if and only if its symmetrization
$Q + Q^\dagger$ is positive (self-adjoint with nonnegative quadratic form). -/
theorem isNonnegOp_iff_isPositive_add_adjoint (Q : W →L[ℝ] W) :
    Q.IsNonnegOp ↔ IsSelfAdjoint (Q + Q.adjoint) ∧ ∀ w : W, 0 ≤ ⟪(Q + Q.adjoint) w, w⟫_ℝ := by
  have hsa : IsSelfAdjoint (Q + Q.adjoint) := by
    rw [isSelfAdjoint_iff', map_add, adjoint_adjoint, add_comm]
  refine ⟨fun hQ ↦ ⟨hsa, fun w ↦ ?_⟩, fun ⟨_, hpos⟩ w ↦ ?_⟩
  · rw [add_apply, inner_add_left, adjoint_inner_left, real_inner_comm (Q w) w]
    exact add_nonneg (hQ w) (hQ w)
  · have hw := hpos w
    rw [add_apply, inner_add_left, adjoint_inner_left, real_inner_comm (Q w) w] at hw
    linarith

/-- Left-right congruence $A^\dagger Q A$ preserves operator nonnegativity. -/
theorem IsNonnegOp.comp_adjoint_left {Q : W →L[ℝ] W} (hQ : Q.IsNonnegOp) (A : V →L[ℝ] W) :
    (A.adjoint ∘L Q ∘L A).IsNonnegOp := by
  intro v
  simp only [comp_apply]
  rw [adjoint_inner_left]
  exact hQ (A v)

/-- Right-adjoint congruence $A Q A^\dagger$ preserves operator nonnegativity. -/
theorem IsNonnegOp.adjoint_comp_right {Q : W →L[ℝ] W} (hQ : Q.IsNonnegOp) (A : W →L[ℝ] V) :
    (A ∘L Q ∘L A.adjoint).IsNonnegOp := by
  simpa using hQ.comp_adjoint_left A.adjoint

end Complete

end IsNonnegOp

/-! ### Feature-block operator, orthogonal projection, factorization, and representer theorem -/

private lemma finiteDimensional_piLp_two {V I : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Finite I] :
    FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := by
  let e : PiLp 2 (fun _ : I ↦ V) ≃ₗ[ℝ] (I → V) := WithLp.linearEquiv 2 ℝ (I → V)
  exact e.symm.finiteDimensional

section FeatureBlock

variable {W V I : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype I]

/-- The bounded feature-block synthesis operator
$\Phi(z) = \sum_{i \in I} \varphi_i(z_i)$ mapping $\ell^2(I, V)$ into $W$. -/
def featureBlockOp (φ : I → V →L[ℝ] W) : PiLp 2 (fun _ : I ↦ V) →L[ℝ] W :=
  ∑ i : I, (φ i).comp (PiLp.proj 2 (fun _ : I ↦ V) i)

/-- Definitional formula for `ContinuousLinearMap.featureBlockOp`. -/
theorem featureBlockOp_def (φ : I → V →L[ℝ] W) :
    featureBlockOp φ = ∑ i : I, (φ i).comp (PiLp.proj 2 (fun _ : I ↦ V) i) := by
  rfl

@[simp, grind =]
theorem featureBlockOp_apply (φ : I → V →L[ℝ] W) (z : PiLp 2 (fun _ : I ↦ V)) :
    featureBlockOp φ z = ∑ i : I, φ i (z i) := by
  simp [featureBlockOp_def]

end FeatureBlock

section FeatureAdjoint

variable {W V I : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype I]

@[simp, grind =]
theorem adjoint_featureBlockOp_apply (φ : I → V →L[ℝ] W) (w : W) (i : I) :
    ((featureBlockOp φ).adjoint w) i = (φ i).adjoint w := by
  classical
  have : CompleteSpace (PiLp 2 (fun _ : I ↦ V)) := by
    have : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
    exact FiniteDimensional.completeSpace ℝ _
  refine ext_inner_right ℝ fun v ↦ ?_
  let z : PiLp 2 (fun _ : I ↦ V) := PiLp.single 2 i v
  have hinner : ⟪(featureBlockOp φ).adjoint w, z⟫_ℝ = ⟪((featureBlockOp φ).adjoint w) i, v⟫_ℝ := by
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hj
      simp [z, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← hinner, adjoint_inner_left, featureBlockOp_apply]
  have hsum : ∑ j : I, φ j (z j) = φ i v := by
    rw [Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hj
      simp [z, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, adjoint_inner_left]

end FeatureAdjoint

section FeatureProj

variable {W V I : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype I]

/-- The range of `featureBlockOp φ` is finite-dimensional and hence admits an orthogonal
projection in any real inner product space. -/
instance hasOrthogonalProjection_range_featureBlockOp (φ : I → V →L[ℝ] W) :
    (LinearMap.range (featureBlockOp φ).toLinearMap).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
  have : FiniteDimensional ℝ (LinearMap.range (featureBlockOp φ).toLinearMap) :=
    FiniteDimensional.of_surjective (featureBlockOp φ).toLinearMap.rangeRestrict
      (fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩)
  have : CompleteSpace (LinearMap.range (featureBlockOp φ).toLinearMap) :=
    FiniteDimensional.completeSpace ℝ _
  infer_instance

/-- The orthogonal compression $P \circ Q \circ P$ of $Q : W \to_L W$ onto the finite-dimensional
feature subspace $\mathrm{ran}(\Phi_\varphi)$. -/
def projOp (φ : I → V →L[ℝ] W) (Q : W →L[ℝ] W) : W →L[ℝ] W :=
  (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection ∘L Q ∘L
    (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection

/-- Definitional formula for `ContinuousLinearMap.projOp`. -/
theorem projOp_def (φ : I → V →L[ℝ] W) (Q : W →L[ℝ] W) :
    projOp φ Q =
      (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection ∘L Q ∘L
        (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection := by
  rfl

@[simp, grind =]
theorem projOp_apply (φ : I → V →L[ℝ] W) (Q : W →L[ℝ] W) (w : W) :
    projOp φ Q w =
      (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection
        (Q ((LinearMap.range (featureBlockOp φ).toLinearMap).starProjection w)) := by
  rfl

private lemma starProjection_comp_feature_eq (φ : I → V →L[ℝ] W) (i : I) :
    (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection ∘L φ i = φ i := by
  classical
  ext v
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  refine ⟨PiLp.single 2 i v, ?_⟩
  change featureBlockOp φ (PiLp.single 2 i v) = φ i v
  rw [featureBlockOp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private def featureBlockIso (φ : I → V →L[ℝ] W) :
    (LinearMap.ker (featureBlockOp φ).toLinearMap)ᗮ ≃ₗ[ℝ]
      LinearMap.range (featureBlockOp φ).toLinearMap :=
  let instFD : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
  let Φ := featureBlockOp φ
  let S := LinearMap.range Φ.toLinearMap
  let K := LinearMap.ker Φ.toLinearMap
  let instCompK : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let Φ₀ : Kᗮ →ₗ[ℝ] S :=
    (Φ.toLinearMap.codRestrict S (fun z ↦ LinearMap.mem_range_self Φ.toLinearMap z)).comp
      Kᗮ.subtype
  have hbij : Function.Bijective Φ₀ := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hx
      have hsub : Φ ((x₁ - x₂ : Kᗮ) : PiLp 2 (fun _ : I ↦ V)) = 0 := by
        have hx' := congrArg Subtype.val hx
        simpa [Φ₀, sub_eq_zero] using hx'
      have hmemK : ((x₁ - x₂ : Kᗮ) : PiLp 2 (fun _ : I ↦ V)) ∈ K := hsub
      have hmemKo : ((x₁ - x₂ : Kᗮ) : PiLp 2 (fun _ : I ↦ V)) ∈ Kᗮ := Submodule.coe_mem _
      have hzero : ((x₁ - x₂ : Kᗮ) : PiLp 2 (fun _ : I ↦ V)) = 0 :=
        Submodule.disjoint_def.mp K.orthogonal_disjoint _ hmemK hmemKo
      exact sub_eq_zero.mp (Subtype.ext hzero)
    · rintro ⟨w, z, rfl⟩
      refine ⟨⟨Kᗮ.starProjection z, Submodule.starProjection_apply_mem _ _⟩, ?_⟩
      ext
      have hker : Φ (K.starProjection z) = 0 :=
        LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K z)
      have hadd := K.starProjection_add_starProjection_orthogonal z
      have hΦ := congrArg Φ hadd
      rw [map_add, hker, zero_add] at hΦ
      simpa [Φ₀] using hΦ
  LinearEquiv.ofBijective Φ₀ hbij

private def featureBlockPinv (φ : I → V →L[ℝ] W) :
    W →L[ℝ] PiLp 2 (fun _ : I ↦ V) :=
  let Φ := featureBlockOp φ
  let S := LinearMap.range Φ.toLinearMap
  let K := LinearMap.ker Φ.toLinearMap
  let _ : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
  let _ : S.HasOrthogonalProjection := hasOrthogonalProjection_range_featureBlockOp φ
  let _ : FiniteDimensional ℝ S :=
    FiniteDimensional.of_surjective Φ.toLinearMap.rangeRestrict (fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩)
  Kᗮ.subtypeL ∘L (featureBlockIso φ).symm.toLinearMap.toContinuousLinearMap ∘L
    S.orthogonalProjectionOnto

private lemma featureBlockOp_comp_pinv (φ : I → V →L[ℝ] W) :
    featureBlockOp φ ∘L featureBlockPinv φ =
      (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection := by
  have : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
  let Φ := featureBlockOp φ
  let S := LinearMap.range Φ.toLinearMap
  let K := LinearMap.ker Φ.toLinearMap
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.of_surjective Φ.toLinearMap.rangeRestrict (fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩)
  ext w
  dsimp only [featureBlockPinv, comp_apply, Submodule.subtypeL_apply,
    LinearMap.coe_toContinuousLinearMap']
  exact congrArg Subtype.val ((featureBlockIso φ).apply_symm_apply (S.orthogonalProjectionOnto w))

end FeatureProj

section FeatureRepresenter

variable {W V I : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype I]

/-- Orthogonal range projection preserves the Hilbert–Schmidt property. -/
theorem IsHilbertSchmidt.projOp (φ : I → V →L[ℝ] W) {Q : W →L[ℝ] W} (hQ : Q.IsHilbertSchmidt) :
    (projOp φ Q).IsHilbertSchmidt := by
  let P := (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection
  rw [projOp_def]
  exact (hQ.comp_right P).comp_left P

/-- Orthogonal range projection contracts the Hilbert–Schmidt norm:
$\|\mathrm{projOp}_\varphi(Q)\|_{\mathrm{HS}} \le \|Q\|_{\mathrm{HS}}$. -/
theorem hilbertSchmidtNorm_projOp_le (φ : I → V →L[ℝ] W) {Q : W →L[ℝ] W}
    (hQ : Q.IsHilbertSchmidt) :
    (projOp φ Q).hilbertSchmidtNorm ≤ Q.hilbertSchmidtNorm := by
  let S := LinearMap.range (featureBlockOp φ).toLinearMap
  let P := S.starProjection
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ W
  have he1 : (P ∘L Q ∘L P).hilbertSchmidtEnergy b ≤ (Q ∘L P).hilbertSchmidtEnergy b := by
    have hpyth := hilbertSchmidtEnergy_starProjection_comp_add_orthogonal (Q ∘L P) b S
    exact le_of_le_of_eq le_self_add hpyth
  have he2 : (Q ∘L P).hilbertSchmidtEnergy b ≤ Q.hilbertSchmidtEnergy b := by
    have hpyth := hilbertSchmidtEnergy_comp_starProjection_add_orthogonal Q b S
    exact le_of_le_of_eq le_self_add hpyth
  have he : (projOp φ Q).hilbertSchmidtEnergy b ≤ Q.hilbertSchmidtEnergy b := by
    rw [projOp_def]
    exact he1.trans he2
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono (hQ.hilbertSchmidtEnergy_ne_top b) he)

/-- Compressing $Q$ by `projOp φ` leaves all feature-map observations
$\varphi_i^\dagger Q \varphi_i$ invariant. -/
theorem adjoint_comp_projOp_comp (φ : I → V →L[ℝ] W) (Q : W →L[ℝ] W) (i : I) :
    (φ i).adjoint ∘L projOp φ Q ∘L φ i = (φ i).adjoint ∘L Q ∘L φ i := by
  have hR : (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection ∘L φ i = φ i :=
    starProjection_comp_feature_eq φ i
  have hL : (φ i).adjoint ∘L
      (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection = (φ i).adjoint := by
    have hadj := congrArg ContinuousLinearMap.adjoint hR
    rw [adjoint_comp, (isSelfAdjoint_starProjection _).adjoint_eq] at hadj
    exact hadj
  calc
    (φ i).adjoint ∘L projOp φ Q ∘L φ i
        = ((φ i).adjoint ∘L
            (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection) ∘L Q ∘L
            ((LinearMap.range (featureBlockOp φ).toLinearMap).starProjection ∘L φ i) := by
            rw [projOp_def]
            simp only [comp_assoc]
    _ = (φ i).adjoint ∘L Q ∘L φ i := by rw [hL, hR]

/-- Orthogonal range projection preserves operator nonnegativity. -/
theorem IsNonnegOp.projOp (φ : I → V →L[ℝ] W) {Q : W →L[ℝ] W} (hQ : Q.IsNonnegOp) :
    (projOp φ Q).IsNonnegOp := by
  let P := (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection
  have hP : P.adjoint = P := (isSelfAdjoint_starProjection _).adjoint_eq
  rw [projOp_def]
  simpa only [hP] using hQ.adjoint_comp_right P

/-- **Pseudoinverse factorization of the range projection.** Every projected operator
`projOp φ Q` factors as $\Phi_\varphi \circ M \circ \Phi_\varphi^\dagger$ for an operator $M$ on
$\ell^2(I, V)$, and $M$ inherits operator nonnegativity from $Q$. -/
theorem exists_projOp_eq_featureBlockOp (φ : I → V →L[ℝ] W) (Q : W →L[ℝ] W) :
    ∃ M : PiLp 2 (fun _ : I ↦ V) →L[ℝ] PiLp 2 (fun _ : I ↦ V),
      projOp φ Q = featureBlockOp φ ∘L M ∘L (featureBlockOp φ).adjoint ∧
      (Q.IsNonnegOp → M.IsNonnegOp) := by
  have : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
  have : CompleteSpace (PiLp 2 (fun _ : I ↦ V)) := FiniteDimensional.completeSpace ℝ _
  let P := (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection
  let Φpinv := featureBlockPinv φ
  have hleft : featureBlockOp φ ∘L Φpinv = P := featureBlockOp_comp_pinv φ
  have hright : Φpinv.adjoint ∘L (featureBlockOp φ).adjoint = P := by
    have hadj := congrArg ContinuousLinearMap.adjoint hleft
    rw [adjoint_comp, (isSelfAdjoint_starProjection _).adjoint_eq] at hadj
    exact hadj
  refine ⟨Φpinv ∘L Q ∘L Φpinv.adjoint, ?_, fun hQ ↦ hQ.adjoint_comp_right Φpinv⟩
  calc
    projOp φ Q = P ∘L Q ∘L P := rfl
    _ = (featureBlockOp φ ∘L Φpinv) ∘L Q ∘L (Φpinv.adjoint ∘L (featureBlockOp φ).adjoint) := by
        rw [hleft, hright]
    _ = featureBlockOp φ ∘L (Φpinv ∘L Q ∘L Φpinv.adjoint) ∘L (featureBlockOp φ).adjoint := by
        simp only [comp_assoc]

/-- Concrete sharpness witness: orthogonal range projection can strictly decrease the
Hilbert–Schmidt norm of a nonnegative Hilbert–Schmidt operator. -/
theorem exists_hilbertSchmidtNorm_projOp_lt :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W)
      (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V)
      (I : Type) (_ : Fintype I) (φ : I → V →L[ℝ] W) (Q : W →L[ℝ] W),
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
        (projOp φ Q).hilbertSchmidtNorm < Q.hilbertSchmidtNorm := by
  let W := EuclideanSpace ℝ (Fin 2)
  let e₀ : W := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : W := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let φ : Unit → ℝ →L[ℝ] W := fun _ ↦ ContinuousLinearMap.toSpanSingleton ℝ e₀
  let Q : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
  have hQ_hs : Q.IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional Q
  have hQ_nn : Q.IsNonnegOp := fun w ↦ real_inner_self_nonneg
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide)
  have hrange : LinearMap.range (featureBlockOp φ).toLinearMap = ℝ ∙ e₀ := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨z (), ?_⟩
      simp [φ]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨PiLp.single 2 () (1 : ℝ), ?_⟩
      simp [φ]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hQ_sq : Q.hilbertSchmidtNorm ^ 2 = 2 := by
    rw [← hQ_hs.tsum_norm_sq_apply b, tsum_fintype, Fin.sum_univ_two]
    simp only [Q, id_apply, b, OrthonormalBasis.coe_toHilbertBasis]
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1]
    norm_num
  have hproj_eq : projOp φ Q = (ℝ ∙ e₀).starProjection := by
    ext w
    simp only [projOp_apply, Q, id_apply]
    have hP : (LinearMap.range (featureBlockOp φ).toLinearMap).starProjection =
        (ℝ ∙ e₀).starProjection := by
      congr 1
    rw [hP]
    exact congrArg (fun x : W ↦ x.ofLp _)
      (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem (ℝ ∙ e₀) w))
  have hproj_sq : (projOp φ Q).hilbertSchmidtNorm ^ 2 = 1 := by
    rw [← (hQ_hs.projOp φ).tsum_norm_sq_apply b, tsum_fintype, Fin.sum_univ_two, hproj_eq]
    have hp0 : (ℝ ∙ e₀).starProjection e₀ = e₀ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₀)
    have hp1 : (ℝ ∙ e₀).starProjection e₁ = 0 := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) ?_
      intro u hu
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [sub_zero, inner_smul_right, real_inner_comm e₀ e₁, he01, mul_zero]
    simp only [b, OrthonormalBasis.coe_toHilbertBasis]
    change ‖(ℝ ∙ e₀).starProjection e₀‖ ^ 2 + ‖(ℝ ∙ e₀).starProjection e₁‖ ^ 2 = 1
    rw [hp0, hp1, he0_norm, norm_zero]
    norm_num
  have hlt_sq : (projOp φ Q).hilbertSchmidtNorm ^ 2 < Q.hilbertSchmidtNorm ^ 2 := by
    rw [hproj_sq, hQ_sq]; norm_num
  have hlt : (projOp φ Q).hilbertSchmidtNorm < Q.hilbertSchmidtNorm := by
    nlinarith [hilbertSchmidtNorm_nonneg (projOp φ Q), hilbertSchmidtNorm_nonneg Q]
  exact ⟨W, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance,
    Unit, inferInstance, φ, Q, hQ_hs, hQ_nn, hlt⟩

private lemma hilbertSchmidtNorm_subtypeL_comp_orthogonalProjectionOnto
    (S : Submodule ℝ W) [CompleteSpace S] (T : S →L[ℝ] S) :
    (S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto).hilbertSchmidtNorm =
      T.hilbertSchmidtNorm := by
  refine hilbertSchmidtNorm_isometry_comp_coisometry S.subtypeL (fun x ↦ rfl) T
    S.orthogonalProjectionOnto (fun x ↦ ?_)
  rw [Submodule.adjoint_orthogonalProjectionOnto]
  rfl

private lemma continuous_hilbertSchmidtNorm_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Continuous (fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := (stdOrthonormalBasis ℝ E).toHilbertBasis
  have hfn : (fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm) =
      fun T : E →L[ℝ] E ↦ √(∑ i : Fin (Module.finrank ℝ E), ‖T (b i)‖ ^ 2) := by
    ext T
    have hT : T.IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional T
    rw [← Real.sqrt_sq (hilbertSchmidtNorm_nonneg T), ← hT.tsum_norm_sq_apply b, tsum_fintype]
  rw [hfn]
  fun_prop

/-- **Hilbert–Schmidt operator representer theorem.** Minimizing a continuous, bounded-below
empirical risk $L(\{\varphi_i^\dagger Q \varphi_i\}_{i \in I}) + \gamma \|Q\|_{\mathrm{HS}}^2$
over nonnegative Hilbert–Schmidt operators $Q$ ($\gamma > 0$) attains a minimizer of the factored
form $\Phi_\varphi \circ M \circ \Phi_\varphi^\dagger$ with $M$ nonnegative. -/
theorem exists_isMinOn_hilbertSchmidt_nonneg
    (φ : I → V →L[ℝ] W)
    (L : (I → V →L[ℝ] V) → ℝ) (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ Q ∈ {Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp},
      IsMinOn
        (fun Q : W →L[ℝ] W ↦
          L (fun i ↦ (φ i).adjoint ∘L Q ∘L φ i) + γ * Q.hilbertSchmidtNorm ^ 2)
        {Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} Q ∧
      ∃ M : PiLp 2 (fun _ : I ↦ V) →L[ℝ] PiLp 2 (fun _ : I ↦ V),
        M.IsNonnegOp ∧ Q = featureBlockOp φ ∘L M ∘L (featureBlockOp φ).adjoint := by
  have : FiniteDimensional ℝ (PiLp 2 (fun _ : I ↦ V)) := finiteDimensional_piLp_two
  let S := LinearMap.range (featureBlockOp φ).toLinearMap
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.of_surjective (featureBlockOp φ).toLinearMap.rangeRestrict
      (fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : S.HasOrthogonalProjection := hasOrthogonalProjection_range_featureBlockOp φ
  let embed : (S →L[ℝ] S) → (W →L[ℝ] W) := fun T ↦
    S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto
  have hembed_apply (T : S →L[ℝ] S) : embed T = S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto :=
    rfl
  have hproj_embed (T : S →L[ℝ] S) : projOp φ (embed T) = embed T := by
    ext w
    rw [projOp_def]
    change S.starProjection (T (S.orthogonalProjectionOnto (S.starProjection w)) : W) =
      (T (S.orthogonalProjectionOnto w) : W)
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)]
    congr 2
    ext
    change S.starProjection (S.starProjection w) = S.starProjection w
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S w)
  have hembed_hs (T : S →L[ℝ] S) : (embed T).IsHilbertSchmidt := by
    rw [hembed_apply]
    exact ((isHilbertSchmidt_of_finiteDimensional T).comp_right _).comp_left _
  have hembed_norm (T : S →L[ℝ] S) : (embed T).hilbertSchmidtNorm = T.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_subtypeL_comp_orthogonalProjectionOnto S T
  have hembed_nn (T : S →L[ℝ] S) (hT : T.IsNonnegOp) : (embed T).IsNonnegOp := by
    rw [hembed_apply]
    have hadj : S.orthogonalProjectionOnto.adjoint = S.subtypeL :=
      Submodule.adjoint_orthogonalProjectionOnto S
    rw [← hadj]
    exact hT.comp_adjoint_left S.orthogonalProjectionOnto
  let J : (W →L[ℝ] W) → ℝ := fun Q ↦
    L (fun i ↦ (φ i).adjoint ∘L Q ∘L φ i) + γ * Q.hilbertSchmidtNorm ^ 2
  let J₀ : (S →L[ℝ] S) → ℝ := fun T ↦ J (embed T)
  have hembed_cont : Continuous embed :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hJ₀_cont : Continuous J₀ := by
    have hobs : Continuous fun T : S →L[ℝ] S ↦ (fun i ↦ (φ i).adjoint ∘L embed T ∘L φ i) := by
      refine continuous_pi fun i ↦ ?_
      exact continuous_const.clm_comp (hembed_cont.clm_comp continuous_const)
    have hnorm_sq : Continuous fun T : S →L[ℝ] S ↦ γ * (embed T).hilbertSchmidtNorm ^ 2 := by
      simp_rw [hembed_norm]
      exact continuous_const.mul (continuous_hilbertSchmidtNorm_of_finiteDimensional.pow 2)
    exact (hL_cont.comp hobs).add hnorm_sq
  let Kset : Set (S →L[ℝ] S) := {T : S →L[ℝ] S | T.IsNonnegOp}
  have hK_closed : IsClosed Kset := by
    have hEq : Kset = ⋂ s : S, {T : S →L[ℝ] S | 0 ≤ ⟪T s, s⟫_ℝ} := by
      ext T
      simp [Kset, isNonnegOp_iff]
    rw [hEq]
    refine isClosed_iInter fun s ↦ isClosed_le continuous_const ?_
    exact ((ContinuousLinearMap.apply ℝ S s).continuous).inner continuous_const
  obtain ⟨c, hc⟩ := hL_bdd
  have hc_le (A : I → V →L[ℝ] V) : c ≤ L A := hc (Set.mem_range_self A)
  let R : ℝ := √((J₀ 0 - c + 1) / γ)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let B : Set (S →L[ℝ] S) := Kset ∩ Metric.closedBall 0 R
  have hB_compact : IsCompact B :=
    (isCompact_closedBall (0 : S →L[ℝ] S) R).inter_left hK_closed
  have hB_ne : B.Nonempty := ⟨0, IsNonnegOp.zero, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ := hB_compact.exists_isMinOn hB_ne hJ₀_cont.continuousOn
  have hT₀_min_all : IsMinOn J₀ Kset T₀ := by
    intro T hT
    by_cases hnorm : ‖T‖ ≤ R
    · exact hT₀_min ⟨hT, Metric.mem_closedBall.mpr (by simpa using hnorm)⟩
    · have hlt_R : R < ‖T‖ := lt_of_not_ge hnorm
      have hT_hs : T.IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional T
      have hR_sq : (J₀ 0 - c + 1) / γ ≤ ‖T‖ ^ 2 := by
        have hpos_val : 0 ≤ (J₀ 0 - c + 1) / γ := by
          have hc0 : c ≤ L (fun _ ↦ 0) := hc_le _
          have hJ0_ge : c ≤ J₀ 0 := by
            simpa [J₀, J, embed] using hc0
          exact div_nonneg (by linarith) hγ.le
        calc
          (J₀ 0 - c + 1) / γ = R ^ 2 := (Real.sq_sqrt hpos_val).symm
          _ ≤ ‖T‖ ^ 2 := by nlinarith [hR_nonneg, norm_nonneg T]
      have hJ_gt : J₀ 0 < J₀ T := by
        have hnorm_le := T.norm_le_hilbertSchmidtNorm (stdOrthonormalBasis ℝ S).toHilbertBasis
          (hT_hs.hilbertSchmidtEnergy_ne_top _)
        have hsq_le : ‖T‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
          nlinarith [norm_nonneg T, T.hilbertSchmidtNorm_nonneg]
        have hmul : J₀ 0 - c + 1 ≤ γ * T.hilbertSchmidtNorm ^ 2 := by
          have := mul_le_mul_of_nonneg_left (hR_sq.trans hsq_le) hγ.le
          rwa [mul_div_cancel₀ _ hγ.ne'] at this
        have hcT : c ≤ L (fun i ↦ (φ i).adjoint ∘L embed T ∘L φ i) := hc_le _
        have hJ_def : J₀ T = L (fun i ↦ (φ i).adjoint ∘L embed T ∘L φ i) +
            γ * T.hilbertSchmidtNorm ^ 2 := by
          simp [J₀, J, hembed_norm]
        linarith
      exact (hT₀_min ⟨IsNonnegOp.zero, Metric.mem_closedBall_self hR_nonneg⟩).trans hJ_gt.le
  obtain ⟨M, hM_eq, hM_nn⟩ := exists_projOp_eq_featureBlockOp φ (embed T₀)
  rw [hproj_embed T₀] at hM_eq
  refine ⟨embed T₀, ⟨hembed_hs T₀, hembed_nn T₀ hT₀_mem.1⟩, ?_, M, hM_nn (hembed_nn T₀ hT₀_mem.1),
    hM_eq⟩
  intro Q hQ
  let TQ : S →L[ℝ] S := S.orthogonalProjectionOnto ∘L Q ∘L S.subtypeL
  have hTQ_mem : TQ ∈ Kset := by
    have hadj : S.subtypeL.adjoint = S.orthogonalProjectionOnto := Submodule.adjoint_subtypeL S
    change TQ.IsNonnegOp
    dsimp only [TQ]
    rw [← hadj]
    exact hQ.2.comp_adjoint_left S.subtypeL
  have hembed_TQ : embed TQ = projOp φ Q := by
    ext w
    rfl
  have hJ_le_proj : J (projOp φ Q) ≤ J Q := by
    have hobs : (fun i ↦ (φ i).adjoint ∘L projOp φ Q ∘L φ i) =
        fun i ↦ (φ i).adjoint ∘L Q ∘L φ i :=
      funext (adjoint_comp_projOp_comp φ Q)
    have hnorm := hilbertSchmidtNorm_projOp_le φ hQ.1
    have hsq : (projOp φ Q).hilbertSchmidtNorm ^ 2 ≤ Q.hilbertSchmidtNorm ^ 2 := by
      nlinarith [hilbertSchmidtNorm_nonneg (projOp φ Q), hilbertSchmidtNorm_nonneg Q]
    have hmul := mul_le_mul_of_nonneg_left hsq hγ.le
    dsimp only [J]
    rw [hobs]
    linarith
  have hmin_TQ : J₀ T₀ ≤ J₀ TQ := hT₀_min_all hTQ_mem
  have hJ_TQ : J₀ TQ = J (projOp φ Q) := by
    simp only [J₀, hembed_TQ]
  dsimp only [J₀] at hmin_TQ hJ_TQ
  exact hmin_TQ.trans (hJ_TQ.le.trans hJ_le_proj)

end FeatureRepresenter

/-! ### Hilbert–Schmidt Gram norm and Kronecker trace identities -/

section GramKronecker

section GramDefs

variable {W κ : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype κ]

/-- The finite-dimensional feature Gram matrix $F \in M_{\kappa \times \kappa}(\mathbb{R})$ of a
bounded linear map $\Phi : \mathbb{R}^\kappa \to_L W$, given by
$F_{ij} = \langle \Phi(e_i), \Phi(e_j) \rangle_{\mathbb{R}}$ in the standard orthonormal basis
`EuclideanSpace.basisFun κ ℝ`. -/
def featureGramMatrix (Φ : EuclideanSpace ℝ κ →L[ℝ] W) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    ⟪Φ (EuclideanSpace.basisFun κ ℝ i), Φ (EuclideanSpace.basisFun κ ℝ j)⟫_ℝ

/-- Definitional characterization of `ContinuousLinearMap.featureGramMatrix`. -/
theorem featureGramMatrix_def (Φ : EuclideanSpace ℝ κ →L[ℝ] W) :
    featureGramMatrix Φ =
      Matrix.of fun i j ↦
        ⟪Φ (EuclideanSpace.basisFun κ ℝ i), Φ (EuclideanSpace.basisFun κ ℝ j)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem featureGramMatrix_apply (Φ : EuclideanSpace ℝ κ →L[ℝ] W) (i j : κ) :
    featureGramMatrix Φ i j =
      ⟪Φ (EuclideanSpace.basisFun κ ℝ i), Φ (EuclideanSpace.basisFun κ ℝ j)⟫_ℝ := by
  rfl

/-- `featureGramMatrix Φ` represents $\Phi^\dagger \circ \Phi$ in the standard orthonormal basis
`EuclideanSpace.basisFun κ ℝ`. -/
theorem featureGramMatrix_eq_toMatrix [CompleteSpace W] [DecidableEq κ]
    (Φ : EuclideanSpace ℝ κ →L[ℝ] W) :
    featureGramMatrix Φ =
      LinearMap.toMatrix (EuclideanSpace.basisFun κ ℝ).toBasis
        (EuclideanSpace.basisFun κ ℝ).toBasis (Φ.adjoint ∘L Φ).toLinearMap := by
  ext i j
  rw [featureGramMatrix_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  simp [adjoint_inner_right]

/-- The feature Gram matrix is symmetric. -/
theorem isSymm_featureGramMatrix (Φ : EuclideanSpace ℝ κ →L[ℝ] W) :
    (featureGramMatrix Φ).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, real_inner_comm]

/-- The feature Gram matrix is positive semidefinite. -/
theorem posSemidef_featureGramMatrix (Φ : EuclideanSpace ℝ κ →L[ℝ] W) :
    (featureGramMatrix Φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa [Matrix.IsHermitian] using (isSymm_featureGramMatrix Φ).eq
  · set e := EuclideanSpace.basisFun κ ℝ
    set v : EuclideanSpace ℝ κ := ∑ i : κ, x i • e i
    have hv : star x ⬝ᵥ (featureGramMatrix Φ *ᵥ x) = ‖Φ v‖ ^ 2 := by
      have hΦv : Φ v = ∑ i : κ, x i • Φ (e i) := by
        simp [v]
      rw [← real_inner_self_eq_norm_sq, hΦv, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, featureGramMatrix_apply, e]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hv]
    exact sq_nonneg _

/-- The self-Kronecker product $F \otimes F$ of a feature Gram matrix is positive semidefinite. -/
theorem posSemidef_kronecker_featureGramMatrix (Φ : EuclideanSpace ℝ κ →L[ℝ] W) :
    (featureGramMatrix Φ ⊗ₖ featureGramMatrix Φ).PosSemidef :=
  (posSemidef_featureGramMatrix Φ).kronecker (posSemidef_featureGramMatrix Φ)

/-- If the feature Gram matrix $F$ is positive definite, then $F \otimes F$ is positive definite. -/
theorem posDef_kronecker_featureGramMatrix {Φ : EuclideanSpace ℝ κ →L[ℝ] W}
    (hF : (featureGramMatrix Φ).PosDef) :
    (featureGramMatrix Φ ⊗ₖ featureGramMatrix Φ).PosDef :=
  hF.kronecker hF

end GramDefs

section TraceParseval

variable {W κ : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype κ] [DecidableEq κ]

private lemma toEuclideanLin_toContinuousLinearMap_eq_toEuclideanCLM (M : Matrix κ κ ℝ) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) M :=
  rfl

private lemma adjoint_toEuclideanCLM_apply_basisFun (M : Matrix κ κ ℝ) (j : κ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint (EuclideanSpace.basisFun κ ℝ j) =
      ∑ k : κ, M j k • EuclideanSpace.basisFun κ ℝ k := by
  let e := EuclideanSpace.basisFun κ ℝ
  refine (e.sum_repr' _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [adjoint_inner_right]
  have hek : e k = WithLp.toLp 2 (Pi.single k (1 : ℝ)) := by
    ext i
    simp [e, PiLp.single_apply, Pi.single_apply]
  rw [hek, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_basisFun_real, PiLp.toLp_apply,
    Matrix.mulVec_single]
  simp [Matrix.col_apply]

/-- **Hilbert–Schmidt Gram norm identity.** For $\Phi : \mathbb{R}^\kappa \to_L W$ and
$M \in M_{\kappa \times \kappa}(\mathbb{R})$ acting via `Matrix.toEuclideanLin`,
$\|\Phi \circ M_{\mathrm{op}} \circ \Phi^\dagger\|_{\mathrm{HS}}^2 = \mathrm{tr}(F M F M^\top)$
where $F = \mathrm{featureGramMatrix}(\Phi)$. -/
theorem sq_hilbertSchmidtNorm_comp_adjoint_eq_trace
    (Φ : EuclideanSpace ℝ κ →L[ℝ] W) (M : Matrix κ κ ℝ) :
    (Φ ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L Φ.adjoint).hilbertSchmidtNorm ^ 2 =
      (featureGramMatrix Φ * M * featureGramMatrix Φ * Mᵀ).trace := by
  let M_op := (Matrix.toEuclideanLin M).toContinuousLinearMap
  let e := EuclideanSpace.basisFun κ ℝ
  let B := M_op ∘L Φ.adjoint
  have hB_hs : (Φ ∘L B).IsHilbertSchmidt :=
    ((isHilbertSchmidt_of_finiteDimensional M_op).comp_right Φ.adjoint).comp_left Φ
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ W
  have htsum : (Φ ∘L B).hilbertSchmidtNorm ^ 2 = ∑' n, ‖(Φ ∘L B) (b n)‖ ^ 2 :=
    (hB_hs.tsum_norm_sq_apply b).symm
  have hterm (n) : ‖(Φ ∘L B) (b n)‖ ^ 2 =
      ∑ j₁ : κ, ∑ j₂ : κ,
        (⟪B.adjoint (e j₁), b n⟫_ℝ * ⟪B.adjoint (e j₂), b n⟫_ℝ) *
          ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ := by
    have hB_exp : B (b n) = ∑ j : κ, ⟪B.adjoint (e j), b n⟫_ℝ • e j := by
      have hrep := (e.sum_repr' (B (b n))).symm
      refine hrep.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [adjoint_inner_left]
    have hΦB : (Φ ∘L B) (b n) = ∑ j : κ, ⟪B.adjoint (e j), b n⟫_ℝ • Φ (e j) := by
      simp only [comp_apply, hB_exp, map_sum, map_smul]
    rw [← real_inner_self_eq_norm_sq, hΦB, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  have hhasSum_pair (j₁ j₂ : κ) :
      HasSum (fun n ↦ (⟪B.adjoint (e j₁), b n⟫_ℝ * ⟪B.adjoint (e j₂), b n⟫_ℝ) *
          ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ)
        (⟪B.adjoint (e j₁), B.adjoint (e j₂)⟫_ℝ * ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ) := by
    have hpar := b.hasSum_inner_mul_inner (B.adjoint (e j₁)) (B.adjoint (e j₂))
    have hpar' : HasSum (fun n ↦ ⟪B.adjoint (e j₁), b n⟫_ℝ * ⟪B.adjoint (e j₂), b n⟫_ℝ)
        ⟪B.adjoint (e j₁), B.adjoint (e j₂)⟫_ℝ := by
      simpa only [real_inner_comm (b _)] using hpar
    exact hpar'.mul_right _
  have hhasSum : HasSum (fun n ↦ ‖(Φ ∘L B) (b n)‖ ^ 2)
      (∑ j₁ : κ, ∑ j₂ : κ, ⟪B.adjoint (e j₁), B.adjoint (e j₂)⟫_ℝ * ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ) := by
    have hsum : HasSum
        (fun n ↦ ∑ j₁ : κ, ∑ j₂ : κ,
          (⟪B.adjoint (e j₁), b n⟫_ℝ * ⟪B.adjoint (e j₂), b n⟫_ℝ) *
            ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ)
        (∑ j₁ : κ, ∑ j₂ : κ,
          ⟪B.adjoint (e j₁), B.adjoint (e j₂)⟫_ℝ * ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ) :=
      hasSum_sum fun j₁ _ ↦ hasSum_sum fun j₂ _ ↦ hhasSum_pair j₁ j₂
    refine hsum.congr_fun fun n ↦ ?_
    rw [hterm n]
  rw [htsum, hhasSum.tsum_eq]
  have hBadj (j : κ) : B.adjoint (e j) = ∑ k : κ, M j k • Φ (e k) := by
    have hB_adj : B.adjoint = Φ ∘L M_op.adjoint := by
      simp [B, adjoint_comp]
    rw [hB_adj, comp_apply]
    dsimp only [M_op]
    rw [toEuclideanLin_toContinuousLinearMap_eq_toEuclideanCLM,
      adjoint_toEuclideanCLM_apply_basisFun, map_sum]
    simp only [map_smul, e]
  have hinner_B (j₁ j₂ : κ) :
      ⟪B.adjoint (e j₁), B.adjoint (e j₂)⟫_ℝ = (M * featureGramMatrix Φ * Mᵀ) j₁ j₂ := by
    rw [hBadj j₁, hBadj j₂, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, featureGramMatrix_apply, e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    ring
  have htrace : (∑ j₁ : κ, ∑ j₂ : κ,
      (M * featureGramMatrix Φ * Mᵀ) j₁ j₂ * ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ) =
      (featureGramMatrix Φ * M * featureGramMatrix Φ * Mᵀ).trace := by
    rw [show featureGramMatrix Φ * M * featureGramMatrix Φ * Mᵀ =
        featureGramMatrix Φ * (M * featureGramMatrix Φ * Mᵀ) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_comm]
    rfl
  calc
    (∑ j₁ : κ, ∑ j₂ : κ, ⟪B.adjoint (e j₁), B.adjoint (e j₂)⟫_ℝ * ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ)
        = ∑ j₁ : κ, ∑ j₂ : κ,
            (M * featureGramMatrix Φ * Mᵀ) j₁ j₂ * ⟪Φ (e j₁), Φ (e j₂)⟫_ℝ := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [hinner_B j₁ j₂]
    _ = (featureGramMatrix Φ * M * featureGramMatrix Φ * Mᵀ).trace := htrace

end TraceParseval

end GramKronecker

end ContinuousLinearMap

namespace Matrix

section KroneckerTrace

variable {κ m n : Type*}

/-- **Kronecker trace identity.** For symmetric $F \in M_{\kappa \times \kappa}(\mathbb{R})$ and
arbitrary $M \in M_{\kappa \times \kappa}(\mathbb{R})$,
$\mathrm{tr}(F M F M^\top) = \mathrm{vec}(M) \cdot ((F \otimes F) \mathrm{vec}(M))$. -/
theorem trace_mul_kronecker_vec [Fintype κ] {F : Matrix κ κ ℝ} (hF : F.IsSymm)
    (M : Matrix κ κ ℝ) :
    (F * M * F * Mᵀ).trace = M.vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ M.vec) := by
  rw [Matrix.kronecker_mulVec_vec, hF.eq, Matrix.vec_dotProduct_vec,
    Matrix.trace_mul_comm Mᵀ (F * M * F)]

/-- Loewner monotonicity of the Kronecker product on positive semidefinite real matrices:
$0 \le A \le B$ and $0 \le C \le D$ imply $A \otimes C \le B \otimes D$. -/
theorem kronecker_le_kronecker
    {A B : Matrix m m ℝ} {C D : Matrix n n ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hC : 0 ≤ C) (hCD : C ≤ D) :
    A ⊗ₖ C ≤ B ⊗ₖ D := by
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA.trans hAB)
  have hC_psd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hC
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hDC : (D - C).PosSemidef := Matrix.le_iff.mp hCD
  have hdiff : B ⊗ₖ D - A ⊗ₖ C = (B - A) ⊗ₖ C + B ⊗ₖ (D - C) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring
  rw [Matrix.le_iff, hdiff]
  exact (hBA.kronecker hC_psd).add (hB.kronecker hDC)

/-- Spectral lower bound for self-Kronecker products: if $0 \le \mu$ and $\mu I \le F$, then
$\mu^2 I \le F \otimes F$. -/
theorem smul_sq_one_le_kronecker [DecidableEq κ] {μ : ℝ} {F : Matrix κ κ ℝ}
    (hμ : 0 ≤ μ) (hF : μ • (1 : Matrix κ κ ℝ) ≤ F) :
    μ ^ 2 • (1 : Matrix (κ × κ) (κ × κ) ℝ) ≤ F ⊗ₖ F := by
  have hnn : (0 : Matrix κ κ ℝ) ≤ μ • (1 : Matrix κ κ ℝ) := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul hμ
  have hkron := kronecker_le_kronecker hnn hF hnn hF
  simpa [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, sq,
    Matrix.one_kronecker_one] using hkron

/-- Trace lower bound from a spectral lower bound $\mu I \le F$ ($\mu \ge 0$):
$\mu^2 \mathrm{tr}(M^\top M) \le \mathrm{tr}(F M F M^\top)$. -/
theorem smul_sq_trace_mul_le_trace_mul_kronecker [Fintype κ] [DecidableEq κ]
    {μ : ℝ} {F : Matrix κ κ ℝ} (hμ : 0 ≤ μ) (hF : μ • (1 : Matrix κ κ ℝ) ≤ F)
    (M : Matrix κ κ ℝ) :
    μ ^ 2 * (Mᵀ * M).trace ≤ (F * M * F * Mᵀ).trace := by
  have hP : (F - μ • (1 : Matrix κ κ ℝ)).PosSemidef := Matrix.le_iff.mp hF
  have hF_symm : F.IsSymm := by
    have hP_symm : (F - μ • (1 : Matrix κ κ ℝ))ᵀ = F - μ • (1 : Matrix κ κ ℝ) := by
      simpa [Matrix.IsHermitian] using hP.isHermitian
    have h1_symm : (μ • (1 : Matrix κ κ ℝ))ᵀ = μ • (1 : Matrix κ κ ℝ) := by
      simp [Matrix.transpose_smul, Matrix.transpose_one]
    have hadd := congrArg₂ (· + ·) hP_symm h1_symm
    change Fᵀ = F
    simpa [Matrix.transpose_add] using hadd
  have hdiff : (F ⊗ₖ F - μ ^ 2 • (1 : Matrix (κ × κ) (κ × κ) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (smul_sq_one_le_kronecker hμ hF)
  have hquad : 0 ≤ M.vec ⬝ᵥ ((F ⊗ₖ F - μ ^ 2 • (1 : Matrix (κ × κ) (κ × κ) ℝ)) *ᵥ M.vec) :=
    hdiff.dotProduct_mulVec_nonneg M.vec
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.vec_dotProduct_vec,
    ← trace_mul_kronecker_vec hF_symm M] at hquad
  linarith

end KroneckerTrace

end Matrix

namespace ContinuousLinearMap

section GramLowerBound

variable {W κ : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype κ] [DecidableEq κ]

/-- Spectral lower bound on the Hilbert–Schmidt Gram norm: if $\mu I \le F$ with $\mu \ge 0$,
then $\mu^2 \mathrm{tr}(M^\top M) \le \|\Phi M_{\mathrm{op}} \Phi^\dagger\|_{\mathrm{HS}}^2$. -/
theorem smul_sq_trace_le_sq_hilbertSchmidtNorm_comp_adjoint
    (Φ : EuclideanSpace ℝ κ →L[ℝ] W) {μ : ℝ} (hμ : 0 ≤ μ)
    (hF : μ • (1 : Matrix κ κ ℝ) ≤ featureGramMatrix Φ) (M : Matrix κ κ ℝ) :
    μ ^ 2 * (Mᵀ * M).trace ≤
      (Φ ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L
        Φ.adjoint).hilbertSchmidtNorm ^ 2 := by
  rw [sq_hilbertSchmidtNorm_comp_adjoint_eq_trace]
  exact Matrix.smul_sq_trace_mul_le_trace_mul_kronecker hμ hF M

end GramLowerBound

end ContinuousLinearMap
