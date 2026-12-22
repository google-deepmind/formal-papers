module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.HaarDensity

/-!
# Group-Like Projections, Idempotent States, Subgroup Corners, and Cesàro Limits

Following Franz--Skalski, Landstad--Van Daele, Woronowicz, and Franz--Gohm, this module classifies
idempotent states on finite-dimensional unital complex $C^*$-Hopf algebras via group-like
$*$-projections, characterizes central group-like projections and quantum subgroup corners, and
establishes Cesàro convergence of convolution powers to an idempotent state:
1. **Group-like projections and Franz--Skalski bijection**: `CStarHopfAlgebra.IsGroupLikeProj` and
   `WeakDual.IsIdempotentState` correspond bijectively via `idempotentStateEquivGroupLikeProj`.
2. **Central group-like projections and subgroup corners**: `IsGroupLikeProj.mem_center_tfae`,
   quotient `CStarHopfAlgebra` structure on `SubgroupCorner` via `subgroupCornerProj`, and
   converse `existsUnique_central_isGroupLikeProj_of_surjective`.
3. **Franz--Gohm Cesàro limit of convolution powers**: Cesàro averages of convolution powers
   converge weak-$*$ to the idempotent state `WeakDual.cesaroLimitState`.

## Main declarations

* `CStarHopfAlgebra.IsGroupLikeProj`, `CStarHopfAlgebra.isGroupLikeProj_one`,
  `CStarHopfAlgebra.isGroupLikeProj_haarProjection`, `CStarHopfAlgebra.isGroupLikeProj_tfae`,
  `CStarHopfAlgebra.IsGroupLikeProj.counit_eq_one`,
  `CStarHopfAlgebra.IsGroupLikeProj.antipode_eq_self`.
* `WeakDual.IsIdempotentState`, `WeakDual.isIdempotentState_haarState`,
  `WeakDual.isIdempotentState_counitState`, `CStarHopfAlgebra.IsGroupLikeProj.idempotentState`,
  `CStarHopfAlgebra.IsGroupLikeProj.supportProjection_idempotentState`,
  `CStarHopfAlgebra.IsGroupLikeProj.isIdempotentState_idempotentState`,
  `WeakDual.isIdempotentState_iff_markovSlice_comp_self`,
  `WeakDual.IsIdempotentState.antipodePullback_eq_self`,
  `WeakDual.IsIdempotentState.rieszDensity_eq`,
  `WeakDual.IsIdempotentState.isGroupLikeProj_supportProjection`,
  `WeakDual.IsIdempotentState.eq_idempotentState`,
  `CStarHopfAlgebra.idempotentStateEquivGroupLikeProj`.
* `CStarHopfAlgebra.IsGroupLikeProj.mem_center_tfae`, `CStarHopfAlgebra.SubgroupCorner`,
  `CStarHopfAlgebra.subgroupCornerProj`,
  `CStarHopfAlgebra.existsUnique_central_isGroupLikeProj_of_surjective`.
* `WeakDual.cesaroLimitState`, `WeakDual.tendsto_cesaro_convPow_Icc`,
  `WeakDual.conv_cesaroLimitState`, `WeakDual.isIdempotentState_cesaroLimitState`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

/-! ### 1. Group-Like Projections and Franz--Skalski Idempotent States -/

namespace CStarHopfAlgebra
section GroupLikeGeneral
variable {A : Type*} [CStarHopfAlgebra A]

/-- A $*$-projection $p \in \mathcal{P}(A)$ in a complex unital $C^*$-Hopf algebra is
**group-like** if $p \neq 0$ and $\Delta(p)(1_A \otimes p) = p \otimes p$. -/
def IsGroupLikeProj (p : A) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p

/-- Definitional unfolding of `CStarHopfAlgebra.IsGroupLikeProj`. -/
theorem isGroupLikeProj_def (p : A) : IsGroupLikeProj p =
    (IsStarProjection p ∧ p ≠ 0 ∧ Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p) := rfl

@[simp, grind =] theorem isGroupLikeProj_iff {p : A} : IsGroupLikeProj p ↔
    IsStarProjection p ∧ p ≠ 0 ∧ Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p := Iff.rfl

/-- Every group-like projection is a $*$-projection. -/
theorem IsGroupLikeProj.isStarProjection {p : A} (hp : IsGroupLikeProj p) :
    IsStarProjection p := hp.1

/-- Every group-like projection is nonzero. -/
theorem IsGroupLikeProj.ne_zero {p : A} (hp : IsGroupLikeProj p) : p ≠ 0 := hp.2.1

/-- Right absorption $\Delta(p)(1_A \otimes p) = p \otimes p$ of a group-like projection. -/
theorem IsGroupLikeProj.comul_mul_one_tmul {p : A} (hp : IsGroupLikeProj p) :
    Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p := hp.2.2

theorem IsGroupLikeProj.mul_self {p : A} (hp : IsGroupLikeProj p) : p * p = p :=
  hp.isStarProjection.isIdempotentElem.eq

theorem IsGroupLikeProj.star_eq {p : A} (hp : IsGroupLikeProj p) : star p = p :=
  hp.isStarProjection.isSelfAdjoint.star_eq

/-- Adjoint left absorption $(1_A \otimes p)\Delta(p) = p \otimes p$ of a group-like projection. -/
theorem IsGroupLikeProj.one_tmul_mul_comul {p : A} (hp : IsGroupLikeProj p) :
    (1 ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) p = p ⊗ₜ[ℂ] p := by
  simpa only [star_mul, TensorProduct.star_tmul, star_one, hp.star_eq,
    ← TauCeti.StarCoalgebra.comul_star] using congrArg star hp.comul_mul_one_tmul

/-- The multiplicative identity $1_A$ is a group-like $*$-projection. -/
theorem isGroupLikeProj_one : IsGroupLikeProj (1 : A) :=
  ⟨IsStarProjection.one A, one_ne_zero, by
    rw [Bialgebra.comul_one, ← Algebra.TensorProduct.one_def, mul_one]⟩

private lemma lid_rTensor_comul_mul_self {p : A} (hp : IsGroupLikeProj p) (φ : A →ₗ[ℂ] ℂ) :
    TensorProduct.lid ℂ A (φ.rTensor A (Coalgebra.comul (R := ℂ) p)) * p = φ p • p := by
  let r := ℛ ℂ p; let L : A ⊗[ℂ] A →ₗ[ℂ] A := TensorProduct.lid ℂ A ∘ₗ φ.rTensor A
  have h := congrArg L hp.comul_mul_one_tmul
  have hlhs : L (Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p)) =
      TensorProduct.lid ℂ A (φ.rTensor A (Coalgebra.comul (R := ℂ) p)) * p := by
    rw [← r.eq, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [L, Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_mul_assoc]
  rw [hlhs] at h; exact h.trans (by simp [L])

/-- Every group-like projection $p$ has counit $\varepsilon(p) = 1$. -/
theorem IsGroupLikeProj.counit_eq_one {p : A} (hp : IsGroupLikeProj p) :
    Coalgebra.counit (R := ℂ) p = 1 := by
  have h := lid_rTensor_comul_mul_self hp (Coalgebra.counit (R := ℂ))
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, hp.mul_self] at h
  have hsub : (Coalgebra.counit (R := ℂ) p - 1) • p = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hp.ne_zero)

/-- Slicing a group-like projection $p$ against $\nu$ satisfies $T_\nu(p) p = \nu(p) p$. -/
theorem IsGroupLikeProj.markovSlice_mul_self {p : A} (hp : IsGroupLikeProj p)
    (ν : WeakDual ℂ A) : markovSlice ν p * p = ν p • p :=
  lid_rTensor_comul_mul_self hp (WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ)
end GroupLikeGeneral
section TensorHaarHelpers
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private def haarTensorHaar : A ⊗[ℂ] A →ₗ[ℂ] ℂ :=
  (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ) ∘ₗ
    TensorProduct.lid ℂ A ∘ₗ (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).rTensor A

private lemma haarTensorHaar_tmul (x y : A) :
    haarTensorHaar (x ⊗ₜ[ℂ] y) = haarState A x * haarState A y := by
  simp only [haarTensorHaar, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, map_smul, smul_eq_mul]; rfl

private lemma haarTensorHaar_mul_comm (u v : A ⊗[ℂ] A) :
    haarTensorHaar (u * v) = haarTensorHaar (v * u) := by
  let B₁ := (LinearMap.mul ℂ (A ⊗[ℂ] A)).compr₂ haarTensorHaar
  let B₂ := (LinearMap.mul ℂ (A ⊗[ℂ] A)).flip.compr₂ haarTensorHaar
  have hB : B₁ = B₂ := by
    ext x₁ x₂ y₁ y₂
    simp only [B₁, B₂, LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, Algebra.TensorProduct.tmul_mul_tmul, haarTensorHaar_tmul]
    rw [haarState_mul_comm x₁ y₁, haarState_mul_comm x₂ y₂]
  exact DFunLike.congr_fun (DFunLike.congr_fun hB u) v

private lemma haarTensorHaar_comul_mul_one_tmul (a b : A) :
    haarTensorHaar (Coalgebra.comul (R := ℂ) a * (1 ⊗ₜ[ℂ] b)) =
      haarState A a * haarState A b := by
  let r := ℛ ℂ a
  have hslice : ∑ i ∈ r.index, haarState A (r.left i) • r.right i = haarState A a • (1 : A) := by
    rw [← markovSlice_apply_repr (haarState A) r, markovSlice_haarState]
  calc haarTensorHaar (Coalgebra.comul (R := ℂ) a * (1 ⊗ₜ[ℂ] b))
      = ∑ i ∈ r.index, haarState A (r.left i) * haarState A (r.right i * b) := by
          rw [← r.eq, Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, haarTensorHaar_tmul]
    _ = haarState A ((∑ i ∈ r.index, haarState A (r.left i) • r.right i) * b) := by
          rw [Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    _ = haarState A a * haarState A b := by
          rw [hslice, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

private lemma haarTensorHaar_comul_mul_tmul_one (a b : A) :
    haarTensorHaar (Coalgebra.comul (R := ℂ) a * (b ⊗ₜ[ℂ] 1)) =
      haarState A a * haarState A b := by
  let r := ℛ ℂ a
  have hleft : ∑ i ∈ r.index, haarState A (r.right i) • r.left i = haarState A a • (1 : A) :=
    isLeftInvariantIntegral_haarState.sum_smul r
  calc haarTensorHaar (Coalgebra.comul (R := ℂ) a * (b ⊗ₜ[ℂ] 1))
      = ∑ i ∈ r.index, haarState A (r.left i * b) * haarState A (r.right i) := by
          rw [← r.eq, Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, haarTensorHaar_tmul]
    _ = haarState A ((∑ i ∈ r.index, haarState A (r.right i) • r.left i) * b) := by
          rw [Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
    _ = haarState A a * haarState A b := by
          rw [hleft, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

private lemma conv_apply_eq_haarTensorHaar {p : A} (φ : WeakDual ℂ A) (c : ℂ)
    (hφ : ∀ x : A, φ x = c * haarState A (x * p)) (a : A) :
    φ.conv φ a = c * c * haarTensorHaar (Coalgebra.comul (R := ℂ) a * (p ⊗ₜ[ℂ] p)) := by
  let r := ℛ ℂ a
  rw [WeakDual.conv_apply_repr _ _ r, ← r.eq, Finset.sum_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.TensorProduct.tmul_mul_tmul, haarTensorHaar_tmul, hφ, hφ]; ring

private lemma haarTensorHaar_star_mul_self_eq_zero_iff {u : A ⊗[ℂ] A} :
    haarTensorHaar (star u * u) = 0 ↔ u = 0 := by
  refine ⟨fun hu0 ↦ ?_, fun hu ↦ by simp [hu]⟩
  let hfaith := WeakDual.isFaithful_iff.mp (isFaithful_haarState (A := A))
  let L := CStarAlgebra.FaithfulStateL2 (haarState A) haarState_mem_stateSpace hfaith
  let e : A ≃ₗ[ℂ] L := CStarAlgebra.toFaithfulStateL2 (haarState A) haarState_mem_stateSpace hfaith
  let n := Module.finrank ℂ L
  let bL : OrthonormalBasis (Fin n) ℂ L := stdOrthonormalBasis ℂ L
  let b : Module.Basis (Fin n) ℂ A := bL.toBasis.map e.symm
  have hb_orth (i j : Fin n) : haarState A (star (b i) * b j) = if i = j then 1 else 0 := by
    have hinner := bL.inner_eq_ite i j; rwa [CStarAlgebra.inner_faithfulStateL2_eq] at hinner
  let B := b.tensorProduct b
  have hu_repr : u = ∑ p : Fin n × Fin n, B.repr u p • (b p.1 ⊗ₜ[ℂ] b p.2) :=
    (B.sum_repr u).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ by rw [Module.Basis.tensorProduct_apply])
  have hprod (p q : Fin n × Fin n) :
      haarState A (star (b p.1) * b q.1) * haarState A (star (b p.2) * b q.2) =
        if p = q then 1 else 0 := by
    rw [hb_orth p.1 q.1, hb_orth p.2 q.2]; rcases p with ⟨i₁, i₂⟩; rcases q with ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  have hval : haarTensorHaar (star u * u) = ∑ p, ((‖B.repr u p‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hu_repr]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_smul, TensorProduct.star_tmul, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, map_sum, map_smul, haarTensorHaar_tmul, smul_eq_mul,
      hprod]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.star_def, Complex.conj_mul']
    exact Finset.sum_congr rfl fun p _ ↦ (Complex.ofReal_pow ‖B.repr u p‖ 2).symm
  have hre0 : ∑ p, ‖B.repr u p‖ ^ 2 = 0 := by
    simpa only [hval, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using
      congrArg Complex.re hu0
  have hcoeff0 (p) : B.repr u p = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
    (hre0 ▸ Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖B.repr u q‖) (Finset.mem_univ p))
    (sq_nonneg _)
  rw [hu_repr]; simp [hcoeff0]
end TensorHaarHelpers
section GroupLikeFiniteDim
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The Haar projection `haarProjection A` is a group-like $*$-projection. -/
theorem isGroupLikeProj_haarProjection : IsGroupLikeProj (haarProjection A) := by
  refine ⟨isStarProjection_haarProjection, haarProjection_ne_zero, ?_⟩
  let r := ℛ ℂ (haarProjection A)
  have hrcounit : ∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.right i) • r.left i =
      haarProjection A := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid ℂ A) (Coalgebra.sum_tmul_counit_eq r)
  calc Coalgebra.comul (R := ℂ) (haarProjection A) * (1 ⊗ₜ[ℂ] haarProjection A)
      = ∑ i ∈ r.index, (Coalgebra.counit (R := ℂ) (r.right i) • r.left i) ⊗ₜ[ℂ]
          haarProjection A := by
          rw [← r.eq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_haarProjection,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = haarProjection A ⊗ₜ[ℂ] haarProjection A := by rw [← TensorProduct.sum_tmul, hrcounit]

/-- Strict positivity $\pi(p) > 0$ (in the complex order) of the Haar state on $p$. -/
theorem IsGroupLikeProj.haarState_pos {p : A} (hp : IsGroupLikeProj p) : 0 < haarState A p :=
  (WeakDual.isFaithful_iff_forall_nonneg_pos isPositive_haarState).mp
    isFaithful_haarState p hp.isStarProjection.nonneg hp.ne_zero

/-- Strict positivity $\mathrm{Re}\,\pi(p) > 0$ of the Haar state on a group-like projection $p$. -/
theorem IsGroupLikeProj.haarState_re_pos {p : A} (hp : IsGroupLikeProj p) :
    0 < (haarState A p).re := (Complex.lt_def.mp hp.haarState_pos).1

/-- Nonvanishing $\pi(p) \neq 0$ of the Haar state on a group-like projection $p$. -/
theorem IsGroupLikeProj.haarState_ne_zero {p : A} (hp : IsGroupLikeProj p) :
    haarState A p ≠ 0 := hp.haarState_pos.ne'

private lemma comul_mul_eq_tmul_self_of_leg {p : A} (hp_proj : IsStarProjection p)
    (h0 : Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p) = 0)
    (q : A ⊗[ℂ] A) (hq_star : star q = q) (hq_idem : q * q = q)
    (hpy_q : (p ⊗ₜ[ℂ] p) * q = p ⊗ₜ[ℂ] p)
    (hH_q : haarTensorHaar (Coalgebra.comul (R := ℂ) p * q) = haarState A p * haarState A p) :
    Coalgebra.comul (R := ℂ) p * q = p ⊗ₜ[ℂ] p := by
  have hp_star : star p = p := hp_proj.isSelfAdjoint.star_eq
  have hp_idem : p * p = p := hp_proj.isIdempotentElem.eq
  have hpp : Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p :=
    (sub_eq_zero.mp (by simpa only [map_sub, Bialgebra.comul_one, sub_mul, one_mul] using h0)).symm
  have hpp_left : (p ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) p = p ⊗ₜ[ℂ] p := by
    simpa only [star_mul, TensorProduct.star_tmul, hp_star,
      ← TauCeti.StarCoalgebra.comul_star] using congrArg star hpp
  let x : A ⊗[ℂ] A := Coalgebra.comul (R := ℂ) p * q; let y : A ⊗[ℂ] A := p ⊗ₜ[ℂ] p
  have hy_star : star y = y := by simp [y, hp_star]
  have hyx : star y * x = y := by dsimp only [x, y]; rw [hy_star, ← mul_assoc, hpp_left, hpy_q]
  have hxy : star x * y = y := by simpa only [star_mul, star_star, hy_star] using congrArg star hyx
  have hyy : star y * y = y := by
    dsimp only [y]; rw [hy_star, Algebra.TensorProduct.tmul_mul_tmul, hp_idem]
  have hquad : star (x - y) * (x - y) = star x * x - y := by
    rw [star_sub, sub_mul, mul_sub, mul_sub, hxy, hyx, hyy]; abel
  have hxx : star x * x = q * (Coalgebra.comul (R := ℂ) p * q) := by
    dsimp only [x]; rw [star_mul, hq_star, ← TauCeti.StarCoalgebra.comul_star, hp_star,
      ← mul_assoc, mul_assoc q, ← Bialgebra.comul_mul, hp_idem, mul_assoc]
  have hH0 : haarTensorHaar (star (x - y) * (x - y)) = 0 := by
    rw [hquad, map_sub, hxx, haarTensorHaar_mul_comm, mul_assoc, hq_idem, hH_q,
      haarTensorHaar_tmul, sub_self]
  exact sub_eq_zero.mp (haarTensorHaar_star_mul_self_eq_zero_iff.mp hH0)

private lemma comul_mul_one_tmul_of_comul_one_sub_mul_tmul_self {p : A}
    (hp_proj : IsStarProjection p) (h0 : Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p) = 0) :
    Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p :=
  comul_mul_eq_tmul_self_of_leg hp_proj h0 (1 ⊗ₜ[ℂ] p) (by simp [hp_proj.isSelfAdjoint.star_eq])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hp_proj.isIdempotentElem.eq])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hp_proj.isIdempotentElem.eq])
    (haarTensorHaar_comul_mul_one_tmul p p)

/-- **Characterizations of group-like projections** for nonzero $p \in \mathcal{P}(A)$. -/
theorem isGroupLikeProj_tfae {p : A} (hp_proj : IsStarProjection p) (hp_ne : p ≠ 0) :
    List.TFAE [IsGroupLikeProj p, Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p,
      (1 ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) p = p ⊗ₜ[ℂ] p,
      Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] 1) = p ⊗ₜ[ℂ] p,
      (p ⊗ₜ[ℂ] 1) * Coalgebra.comul (R := ℂ) p = p ⊗ₜ[ℂ] p,
      Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p) = 0,
      (p ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) (1 - p) = 0] := by
  have hp_star : star p = p := hp_proj.isSelfAdjoint.star_eq
  have hp_idem : p * p = p := hp_proj.isIdempotentElem.eq
  have hstar_leg (q : A ⊗[ℂ] A) (hq : star q = q) :
      Coalgebra.comul (R := ℂ) p * q = p ⊗ₜ[ℂ] p ↔ q * Coalgebra.comul (R := ℂ) p = p ⊗ₜ[ℂ] p :=
    ⟨fun h ↦ by simpa only [star_mul, hq, TensorProduct.star_tmul, hp_star,
        ← TauCeti.StarCoalgebra.comul_star] using congrArg star h,
     fun h ↦ by simpa only [star_mul, hq, TensorProduct.star_tmul, hp_star,
        ← TauCeti.StarCoalgebra.comul_star] using congrArg star h⟩
  tfae_have 1 ↔ 2 := ⟨IsGroupLikeProj.comul_mul_one_tmul, fun h ↦ ⟨hp_proj, hp_ne, h⟩⟩
  tfae_have 2 ↔ 3 := hstar_leg (1 ⊗ₜ[ℂ] p) (by simp [hp_star])
  tfae_have 4 ↔ 5 := hstar_leg (p ⊗ₜ[ℂ] 1) (by simp [hp_star])
  tfae_have 6 ↔ 7 := ⟨fun h ↦ by
    simpa only [star_mul, TensorProduct.star_tmul, hp_star, hp_proj.one_sub.isSelfAdjoint.star_eq,
      ← TauCeti.StarCoalgebra.comul_star, star_zero] using congrArg star h,
    fun h ↦ by
    simpa only [star_mul, TensorProduct.star_tmul, hp_star, hp_proj.one_sub.isSelfAdjoint.star_eq,
      ← TauCeti.StarCoalgebra.comul_star, star_zero] using congrArg star h⟩
  tfae_have 2 → 6 := fun h ↦ by
    have hmul : Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p := by
      calc Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p)
          = (Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p)) * (p ⊗ₜ[ℂ] 1) := by
              rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        _ = p ⊗ₜ[ℂ] p := by rw [h, Algebra.TensorProduct.tmul_mul_tmul, hp_idem, mul_one]
    rw [map_sub, Bialgebra.comul_one, sub_mul, one_mul, hmul, sub_self]
  tfae_have 4 → 6 := fun h ↦ by
    have hmul : Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p := by
      calc Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p)
          = (Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] 1)) * (1 ⊗ₜ[ℂ] p) := by
              rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = p ⊗ₜ[ℂ] p := by rw [h, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hp_idem]
    rw [map_sub, Bialgebra.comul_one, sub_mul, one_mul, hmul, sub_self]
  tfae_have 6 → 2 := comul_mul_one_tmul_of_comul_one_sub_mul_tmul_self hp_proj
  tfae_have 6 → 4 := fun h0 ↦ comul_mul_eq_tmul_self_of_leg hp_proj h0 (p ⊗ₜ[ℂ] 1)
    (by simp [hp_star]) (by rw [Algebra.TensorProduct.tmul_mul_tmul, hp_idem, mul_one])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, hp_idem, mul_one])
    (haarTensorHaar_comul_mul_tmul_one p p)
  tfae_finish

/-- Left-leg right absorption $\Delta(p)(p \otimes 1_A) = p \otimes p$ for group-like $p$. -/
theorem IsGroupLikeProj.comul_mul_tmul_one {p : A} (hp : IsGroupLikeProj p) :
    Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] 1) = p ⊗ₜ[ℂ] p :=
  ((isGroupLikeProj_tfae hp.isStarProjection hp.ne_zero).out 1 4).mp hp

/-- Left-leg left absorption $(p \otimes 1_A)\Delta(p) = p \otimes p$ for group-like $p$. -/
theorem IsGroupLikeProj.tmul_one_mul_comul {p : A} (hp : IsGroupLikeProj p) :
    (p ⊗ₜ[ℂ] 1) * Coalgebra.comul (R := ℂ) p = p ⊗ₜ[ℂ] p :=
  ((isGroupLikeProj_tfae hp.isStarProjection hp.ne_zero).out 1 5).mp hp

/-- Annihilation $\Delta(1_A - p)(p \otimes p) = 0$ for group-like $p$. -/
theorem IsGroupLikeProj.comul_one_sub_mul_tmul_self {p : A} (hp : IsGroupLikeProj p) :
    Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p) = 0 :=
  ((isGroupLikeProj_tfae hp.isStarProjection hp.ne_zero).out 1 6).mp hp

/-- Symmetric left identity $(p \otimes 1_A)\Delta(p) = (1_A \otimes p)\Delta(p)$. -/
theorem IsGroupLikeProj.tmul_one_mul_comul_eq_one_tmul_mul_comul {p : A} (hp : IsGroupLikeProj p) :
    (p ⊗ₜ[ℂ] 1) * Coalgebra.comul (R := ℂ) p = (1 ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) p := by
  rw [hp.tmul_one_mul_comul, hp.one_tmul_mul_comul]

/-- Symmetric right identity $\Delta(p)(p \otimes 1_A) = \Delta(p)(1_A \otimes p)$. -/
theorem IsGroupLikeProj.comul_mul_tmul_one_eq_comul_mul_one_tmul {p : A} (hp : IsGroupLikeProj p) :
    Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] 1) = Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) := by
  rw [hp.comul_mul_tmul_one, hp.comul_mul_one_tmul]
end GroupLikeFiniteDim
end CStarHopfAlgebra

namespace WeakDual
section IdempotentStateBasic
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [FiniteDimensional ℂ A]

/-- A state $\varphi \in S(A)$ on a finite-dimensional complex $C^*$-Hopf algebra is an
**idempotent state** if $\varphi \star \varphi = \varphi$. -/
def IsIdempotentState (φ : WeakDual ℂ A) : Prop := φ ∈ TauCeti.stateSpace A ∧ φ.conv φ = φ

/-- Definitional unfolding of `WeakDual.IsIdempotentState`. -/
theorem isIdempotentState_def (φ : WeakDual ℂ A) :
    φ.IsIdempotentState = (φ ∈ TauCeti.stateSpace A ∧ φ.conv φ = φ) := rfl

@[simp, grind =] theorem isIdempotentState_iff {φ : WeakDual ℂ A} :
    φ.IsIdempotentState ↔ φ ∈ TauCeti.stateSpace A ∧ φ.conv φ = φ := Iff.rfl

/-- Every idempotent state belongs to `TauCeti.stateSpace A`. -/
theorem IsIdempotentState.mem_stateSpace {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) :
    φ ∈ TauCeti.stateSpace A := hφ.1

/-- Convolution idempotence $\varphi \star \varphi = \varphi$ of an idempotent state. -/
theorem IsIdempotentState.conv_self {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) :
    φ.conv φ = φ := hφ.2

/-- Every idempotent state is a positive weak-$*$ functional. -/
theorem IsIdempotentState.isPositive {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) :
    φ.IsPositive := isPositive_of_mem_stateSpace hφ.mem_stateSpace

section StarOrdered
variable [StarOrderedRing A]
theorem IsIdempotentState.map_one {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) : φ 1 = 1 :=
  TauCeti.map_one_of_mem_stateSpace hφ.mem_stateSpace

/-- The Van Daele Haar state `haarState A` is an idempotent state. -/
theorem isIdempotentState_haarState : (CStarHopfAlgebra.haarState A).IsIdempotentState :=
  ⟨CStarHopfAlgebra.haarState_mem_stateSpace, CStarHopfAlgebra.haarState_conv_self⟩

/-- The counit state `counitState A` is an idempotent state. -/
theorem isIdempotentState_counitState :
    (CStarHopfAlgebra.counitState A).IsIdempotentState :=
  ⟨CStarHopfAlgebra.counitState_mem_stateSpace, counitState_conv _⟩
end StarOrdered
end IdempotentStateBasic
end WeakDual

namespace CStarHopfAlgebra
section GroupLikeToIdempotentState
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] {p : A}

/-- The **idempotent state** $\varphi_p(a) = \pi(p)^{-1} \pi(a p)$ associated with a group-like
projection $p \in \mathcal{P}(A)$. -/
def IsGroupLikeProj.idempotentState (_hp : IsGroupLikeProj p) : WeakDual ℂ A :=
  (rieszDensityEquiv A).symm ((haarState A p)⁻¹ • p)

/-- Definitional unfolding of `CStarHopfAlgebra.IsGroupLikeProj.idempotentState`. -/
theorem IsGroupLikeProj.idempotentState_def (hp : IsGroupLikeProj p) :
    hp.idempotentState = (rieszDensityEquiv A).symm ((haarState A p)⁻¹ • p) := rfl

@[simp, grind =] theorem IsGroupLikeProj.idempotentState_apply (hp : IsGroupLikeProj p) (a : A) :
    hp.idempotentState a = (haarState A p)⁻¹ * haarState A (a * p) := by
  rw [idempotentState_def, rieszDensityEquiv_symm_apply, mul_smul_comm, map_smul, smul_eq_mul]

@[simp, grind =] theorem IsGroupLikeProj.rieszDensity_idempotentState (hp : IsGroupLikeProj p) :
    hp.idempotentState.rieszDensity = (haarState A p)⁻¹ • p :=
  WeakDual.rieszDensity_rieszDensityEquiv_symm _

/-- For every group-like projection $p$, `hp.idempotentState` belongs to the state space $S(A)$. -/
theorem IsGroupLikeProj.idempotentState_mem_stateSpace (hp : IsGroupLikeProj p) :
    hp.idempotentState ∈ TauCeti.stateSpace A := by
  rw [WeakDual.mem_stateSpace_iff_rieszDensity, hp.rieszDensity_idempotentState]
  have hre_eq : haarState A p = ((haarState A p).re : ℂ) :=
    Complex.ext rfl (Complex.lt_def.mp hp.haarState_pos).2.symm
  refine ⟨?_, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp.haarState_ne_zero]⟩
  rw [hre_eq, ← Complex.ofReal_inv, Complex.coe_smul]
  exact smul_nonneg (inv_nonneg.mpr hp.haarState_re_pos.le) hp.isStarProjection.nonneg

/-- Positivity of `hp.idempotentState`. -/
theorem IsGroupLikeProj.isPositive_idempotentState (hp : IsGroupLikeProj p) :
    hp.idempotentState.IsPositive :=
  WeakDual.isPositive_of_mem_stateSpace hp.idempotentState_mem_stateSpace

@[grind =] theorem IsGroupLikeProj.idempotentState_apply_self (hp : IsGroupLikeProj p) :
    hp.idempotentState p = 1 := by
  rw [hp.idempotentState_apply, hp.mul_self, inv_mul_cancel₀ hp.haarState_ne_zero]

/-- The support projection of `hp.idempotentState` recovers $p$. -/
@[simp, grind =] theorem IsGroupLikeProj.supportProjection_idempotentState (hp : IsGroupLikeProj p)
    (hpos : hp.idempotentState.IsPositive) : hp.idempotentState.supportProjection hpos = p := by
  let q := hp.idempotentState.supportProjection hpos
  have hq : IsStarProjection q := WeakDual.isStarProjection_supportProjection _ hpos
  refine le_antisymm ((WeakDual.apply_eq_one_iff_supportProjection_le
    hp.idempotentState_mem_stateSpace hp.isStarProjection).mp hp.idempotentState_apply_self) ?_
  let u : A := (1 - q) * p
  have huu : haarState A (star u * u) = haarState A ((1 - q) * p) := by
    dsimp only [u]; rw [star_mul, hp.star_eq, hq.one_sub.isSelfAdjoint.star_eq, ← mul_assoc,
      mul_assoc p (1 - q) (1 - q), hq.one_sub.isIdempotentElem.eq, mul_assoc,
      haarState_mul_comm p ((1 - q) * p), mul_assoc, hp.mul_self]
  have h0 : hp.idempotentState (1 - q) = 0 := by
    simpa only [one_mul] using
      WeakDual.apply_mul_one_sub_supportProjection hp.idempotentState hpos 1
  rw [hp.idempotentState_apply, ← huu, mul_eq_zero] at h0
  have hu0 : u = 0 := WeakDual.isFaithful_iff.mp isFaithful_haarState u
    (h0.resolve_left (inv_ne_zero hp.haarState_ne_zero))
  exact (hp.isStarProjection.le_iff_mul_eq_right hq).mpr
    (sub_eq_zero.mp (by simpa only [u, sub_mul, one_mul] using hu0)).symm

/-- Membership in $N_{\varphi_p}$ is equivalent to right-annihilation $x p = 0$. -/
@[grind =] theorem IsGroupLikeProj.mem_leftNullIdeal_idempotentState_iff
    (hp : IsGroupLikeProj p) (hpos : hp.idempotentState.IsPositive) {x : A} :
    x ∈ hp.idempotentState.leftNullIdeal hpos ↔ x * p = 0 := by
  rw [WeakDual.mem_leftNullIdeal_iff, WeakDual.apply_star_mul_self_eq_zero_iff _ hpos,
    hp.supportProjection_idempotentState hpos]

/-- Convolution idempotence $\varphi_p \star \varphi_p = \varphi_p$ of `hp.idempotentState`. -/
@[simp, grind =] theorem IsGroupLikeProj.conv_idempotentState (hp : IsGroupLikeProj p) :
    hp.idempotentState.conv hp.idempotentState = hp.idempotentState :=
  DFunLike.ext _ _ fun a ↦ by
    rw [conv_apply_eq_haarTensorHaar hp.idempotentState (haarState A p)⁻¹ hp.idempotentState_apply,
      ← hp.comul_mul_one_tmul, ← mul_assoc, ← Bialgebra.comul_mul,
      haarTensorHaar_comul_mul_one_tmul, hp.idempotentState_apply]
    calc (haarState A p)⁻¹ * (haarState A p)⁻¹ * (haarState A (a * p) * haarState A p)
        = ((haarState A p)⁻¹ * haarState A (a * p)) * ((haarState A p)⁻¹ * haarState A p) := by ring
      _ = (haarState A p)⁻¹ * haarState A (a * p) := by
          rw [inv_mul_cancel₀ hp.haarState_ne_zero, mul_one]

/-- Every group-like projection $p$ induces an idempotent state `hp.idempotentState`. -/
theorem IsGroupLikeProj.isIdempotentState_idempotentState (hp : IsGroupLikeProj p) :
    hp.idempotentState.IsIdempotentState :=
  ⟨hp.idempotentState_mem_stateSpace, hp.conv_idempotentState⟩
end GroupLikeToIdempotentState
end CStarHopfAlgebra

namespace WeakDual
section FranzSkalskiConverse
variable {A : Type*} [CStarHopfAlgebra A] [FiniteDimensional ℂ A]
/-- Functional convolution idempotence $\varphi \star \varphi = \varphi$ is equivalent to Markov
slice idempotence $T_\varphi \circ T_\varphi = T_\varphi$. -/
theorem conv_self_eq_iff_markovSlice_comp_self {φ : WeakDual ℂ A} :
    φ.conv φ = φ ↔ (CStarHopfAlgebra.markovSlice φ).comp (CStarHopfAlgebra.markovSlice φ) =
      CStarHopfAlgebra.markovSlice φ := by
  refine ⟨fun h ↦ by rw [← CStarHopfAlgebra.markovSlice_conv, h],
    fun h ↦ DFunLike.ext _ _ fun a ↦ ?_⟩
  rw [← CStarHopfAlgebra.counit_markovSlice (φ.conv φ) a, CStarHopfAlgebra.markovSlice_conv,
    h, CStarHopfAlgebra.counit_markovSlice]
section Ordered
variable [PartialOrder A]
/-- **Markov-slice characterization of idempotent states**: for $\varphi \in S(A)$,
$\varphi$ is idempotent if and only if $T_\varphi \circ T_\varphi = T_\varphi$. -/
theorem isIdempotentState_iff_markovSlice_comp_self {φ : WeakDual ℂ A}
    (hφs : φ ∈ TauCeti.stateSpace A) : φ.IsIdempotentState ↔
      (CStarHopfAlgebra.markovSlice φ).comp (CStarHopfAlgebra.markovSlice φ) =
        CStarHopfAlgebra.markovSlice φ := by
  rw [isIdempotentState_iff, and_iff_right hφs, conv_self_eq_iff_markovSlice_comp_self]

/-- For every idempotent state $\varphi$, `markovSlice φ` is an idempotent operator. -/
theorem IsIdempotentState.markovSlice_comp_self {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) :
    (CStarHopfAlgebra.markovSlice φ).comp (CStarHopfAlgebra.markovSlice φ) =
      CStarHopfAlgebra.markovSlice φ := conv_self_eq_iff_markovSlice_comp_self.mp hφ.conv_self

@[grind =] theorem IsIdempotentState.markovSlice_markovSlice {φ : WeakDual ℂ A}
    (hφ : φ.IsIdempotentState) (a : A) :
    CStarHopfAlgebra.markovSlice φ (CStarHopfAlgebra.markovSlice φ a) =
      CStarHopfAlgebra.markovSlice φ a := LinearMap.congr_fun hφ.markovSlice_comp_self a
section StarOrdered
variable [StarOrderedRing A]
/-- For every idempotent state $\varphi$, `markovSlice φ` coincides with the $L^2(\pi)$-orthogonal
Cesàro projection onto the fixed-point $*$-subalgebra $\ker(T_\varphi - \mathrm{id}_A)$. -/
theorem IsIdempotentState.markovSlice_eq_cesaroProjection {φ : WeakDual ℂ A}
    (hφ : φ.IsIdempotentState) : CStarHopfAlgebra.markovSlice φ =
      (CStarHopfAlgebra.isSchwarzMap_markovSlice hφ.mem_stateSpace).cesaroProjection
        CStarHopfAlgebra.haarState_mem_stateSpace
        (isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) := by
  let hT := CStarHopfAlgebra.isSchwarzMap_markovSlice hφ.mem_stateSpace
  let hπ := CStarHopfAlgebra.haarState_mem_stateSpace (A := A)
  let hfaith := isFaithful_iff.mp (CStarHopfAlgebra.isFaithful_haarState (A := A)); ext a
  exact ((hT.cesaroProjection_eq_self_iff hπ hfaith).mpr (hφ.markovSlice_markovSlice a)).symm.trans
    (hT.cesaroProjection_apply_map hπ hfaith
      (CStarHopfAlgebra.haarState_markovSlice hφ.mem_stateSpace) a)

/-- **Franz--Skalski symmetry theorem**: every idempotent state $\varphi \in S(A)$ on a
finite-dimensional complex $C^*$-Hopf algebra is symmetric ($\varphi \circ S = \varphi$). -/
@[grind =] theorem IsIdempotentState.antipodePullback_eq_self {φ : WeakDual ℂ A}
    (hφ : φ.IsIdempotentState) : φ.antipodePullback = φ := by
  let hT := CStarHopfAlgebra.isSchwarzMap_markovSlice hφ.mem_stateSpace
  let hπ := CStarHopfAlgebra.haarState_mem_stateSpace (A := A)
  let hfaith := isFaithful_iff.mp (CStarHopfAlgebra.isFaithful_haarState (A := A))
  have hsymm (a b : A) :
      CStarHopfAlgebra.haarState A (star (CStarHopfAlgebra.markovSlice φ a) * b) =
        CStarHopfAlgebra.haarState A (star a * CStarHopfAlgebra.markovSlice φ b) := by
    rw [hφ.markovSlice_eq_cesaroProjection]; exact hT.state_star_cesaroProjection_mul hπ hfaith a b
  have hslice_eq (b : A) :
      CStarHopfAlgebra.markovSlice φ.antipodePullback b = CStarHopfAlgebra.markovSlice φ b := by
    refine sub_eq_zero.mp (hfaith _ ?_)
    let d := CStarHopfAlgebra.markovSlice φ.antipodePullback b - CStarHopfAlgebra.markovSlice φ b
    rw [mul_sub, map_sub,
      ← CStarHopfAlgebra.haarState_star_markovSlice_mul_of_mem_stateSpace hφ.mem_stateSpace d b,
      hsymm d b, sub_self]
  refine DFunLike.ext _ _ fun b ↦ ?_
  rw [← CStarHopfAlgebra.counit_markovSlice φ.antipodePullback b, hslice_eq b,
    CStarHopfAlgebra.counit_markovSlice]

/-- Every group-like projection $p$ is antipode-invariant: $S(p) = p$. -/
theorem _root_.CStarHopfAlgebra.IsGroupLikeProj.antipode_eq_self {p : A}
    (hp : CStarHopfAlgebra.IsGroupLikeProj p) : HopfAlgebra.antipode ℂ p = p := by
  have hS := antipodePullback_eq_self_iff_antipode_rieszDensity.mp
    hp.isIdempotentState_idempotentState.antipodePullback_eq_self
  rw [hp.rieszDensity_idempotentState, map_smul] at hS
  exact smul_right_injective A (inv_ne_zero hp.haarState_ne_zero) hS

/-- Right absorption $f_\omega p_\omega = f_\omega$ of the Riesz density by `supportProjection`. -/
theorem rieszDensity_mul_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    ω.rieszDensity * ω.supportProjection hω = ω.rieszDensity := eq_rieszDensity_iff.mpr fun a ↦ by
  rw [← mul_assoc, CStarHopfAlgebra.haarState_mul_comm, ← mul_assoc,
    CStarHopfAlgebra.haarState_mul_rieszDensity, apply_supportProjection_mul]

/-- Left absorption $p_\omega f_\omega = f_\omega$ of the Riesz density by `supportProjection`. -/
theorem supportProjection_mul_rieszDensity (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    ω.supportProjection hω * ω.rieszDensity = ω.rieszDensity := eq_rieszDensity_iff.mpr fun a ↦ by
  rw [← mul_assoc, CStarHopfAlgebra.haarState_mul_rieszDensity, apply_mul_supportProjection]

/-- **Riesz density formula for idempotent states**: $f_\varphi = \pi(p_\varphi)^{-1} p_\varphi$. -/
theorem IsIdempotentState.rieszDensity_eq {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState)
    (hpos : φ.IsPositive) : φ.rieszDensity =
      (CStarHopfAlgebra.haarState A (φ.supportProjection hpos))⁻¹ • φ.supportProjection hpos := by
  let p := φ.supportProjection hpos; let f := φ.rieszDensity
  let hT := CStarHopfAlgebra.isSchwarzMap_markovSlice hφ.mem_stateSpace
  let hfaith := isFaithful_iff.mp (CStarHopfAlgebra.isFaithful_haarState (A := A))
  have hinv := CStarHopfAlgebra.haarState_markovSlice hφ.mem_stateSpace
  let B := hT.fixedPointStarSubalgebra hfaith hinv
  have hf_fix : CStarHopfAlgebra.markovSlice φ f = f := by
    calc CStarHopfAlgebra.markovSlice φ f
        = CStarHopfAlgebra.markovSlice φ.antipodePullback f := by rw [hφ.antipodePullback_eq_self]
      _ = CStarHopfAlgebra.densityConv f f :=
          (CStarHopfAlgebra.densityConv_rieszDensity_eq_markovSlice_antipodePullback φ f).symm
      _ = f := by rw [← rieszDensity_conv φ φ, hφ.conv_self]
  have hB_eval : ∀ z ∈ B, φ z = Coalgebra.counit (R := ℂ) z := fun z hz ↦ by
    rw [← CStarHopfAlgebra.counit_markovSlice φ z,
      (hT.mem_fixedPointStarSubalgebra_iff hfaith hinv).mp hz]
  let y : A := f - Coalgebra.counit (R := ℂ) f • (1 : A)
  have hyB : y ∈ B := B.toSubmodule.sub_mem
    ((hT.mem_fixedPointStarSubalgebra_iff hfaith hinv).mpr hf_fix)
    (B.toSubmodule.smul_mem _ B.one_mem)
  have hφ_yy : φ (star y * y) = 0 := by
    rw [hB_eval _ (B.mul_mem (B.star_mem' hyB) hyB), Bialgebra.counit_mul,
      show Coalgebra.counit (R := ℂ) y = 0 by simp [y], mul_zero]
  have hyp : y * p = 0 := (apply_star_mul_self_eq_zero_iff φ hpos y).mp hφ_yy
  have hfp : f = Coalgebra.counit (R := ℂ) f • p := by
    dsimp only [y] at hyp
    rwa [sub_mul, smul_mul_assoc, one_mul, rieszDensity_mul_supportProjection φ hpos,
      sub_eq_zero] at hyp
  have hprod : Coalgebra.counit (R := ℂ) f * CStarHopfAlgebra.haarState A p = 1 := by
    have h1 := congrArg (CStarHopfAlgebra.haarState A) hfp
    rwa [CStarHopfAlgebra.haarState_rieszDensity, hφ.map_one, map_smul, smul_eq_mul, eq_comm] at h1
  exact hfp.trans (by rw [eq_inv_of_mul_eq_one_left hprod])

/-- **Franz--Skalski theorem**: the support projection $p_\varphi$ of every idempotent state
$\varphi \in S(A)$ is a group-like $*$-projection. -/
theorem IsIdempotentState.isGroupLikeProj_supportProjection {φ : WeakDual ℂ A}
    (hφ : φ.IsIdempotentState) (hpos : φ.IsPositive) :
    CStarHopfAlgebra.IsGroupLikeProj (φ.supportProjection hpos) := by
  let p := φ.supportProjection hpos
  have hp_proj : IsStarProjection p := isStarProjection_supportProjection φ hpos
  have hf_eq : φ.rieszDensity = (CStarHopfAlgebra.haarState A p)⁻¹ • p := hφ.rieszDensity_eq hpos
  have hp_ne : p ≠ 0 := fun hp0 ↦ one_ne_zero <| hφ.map_one.symm.trans <| by
    rw [← CStarHopfAlgebra.haarState_rieszDensity, hf_eq, hp0, smul_zero, map_zero]
  have hπp_ne : CStarHopfAlgebra.haarState A p ≠ 0 :=
    ((isFaithful_iff_forall_nonneg_pos CStarHopfAlgebra.isPositive_haarState).mp
      CStarHopfAlgebra.isFaithful_haarState p hp_proj.nonneg hp_ne).ne'
  have hφ_apply (a : A) :
      φ a = (CStarHopfAlgebra.haarState A p)⁻¹ * CStarHopfAlgebra.haarState A (a * p) := by
    rw [← CStarHopfAlgebra.haarState_mul_rieszDensity φ a, hf_eq, mul_smul_comm, map_smul,
      smul_eq_mul]
  have hconv_p := CStarHopfAlgebra.conv_apply_eq_haarTensorHaar φ
    (CStarHopfAlgebra.haarState A p)⁻¹ hφ_apply p
  have hH_pp : CStarHopfAlgebra.haarTensorHaar (Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p)) =
      CStarHopfAlgebra.haarState A p * CStarHopfAlgebra.haarState A p := by
    refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hπp_ne) (inv_ne_zero hπp_ne)) ?_
    rw [← hconv_p, hφ.conv_self, apply_supportProjection_eq_one hφ.mem_stateSpace]; symm
    calc ((CStarHopfAlgebra.haarState A p)⁻¹ * (CStarHopfAlgebra.haarState A p)⁻¹) *
            (CStarHopfAlgebra.haarState A p * CStarHopfAlgebra.haarState A p)
        = ((CStarHopfAlgebra.haarState A p)⁻¹ * CStarHopfAlgebra.haarState A p) *
            ((CStarHopfAlgebra.haarState A p)⁻¹ * CStarHopfAlgebra.haarState A p) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hπp_ne, one_mul]
  have h0 : Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p) = 0 := by
    let w := Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p)
    have hww : star w * w = (p ⊗ₜ[ℂ] p) * (Coalgebra.comul (R := ℂ) (1 - p) * (p ⊗ₜ[ℂ] p)) := by
      dsimp only [w]
      rw [star_mul, TensorProduct.star_tmul, hp_proj.isSelfAdjoint.star_eq,
        ← TauCeti.StarCoalgebra.comul_star, hp_proj.one_sub.isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc (p ⊗ₜ[ℂ] p), ← Bialgebra.comul_mul, hp_proj.one_sub.isIdempotentElem.eq,
        mul_assoc]
    have hHw : CStarHopfAlgebra.haarTensorHaar (star w * w) = 0 := by
      rw [hww, CStarHopfAlgebra.haarTensorHaar_mul_comm, mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, hp_proj.isIdempotentElem.eq, map_sub,
        Bialgebra.comul_one, sub_mul, one_mul, map_sub, CStarHopfAlgebra.haarTensorHaar_tmul,
        hH_pp, sub_self]
    exact CStarHopfAlgebra.haarTensorHaar_star_mul_self_eq_zero_iff.mp hHw
  exact ⟨hp_proj, hp_ne,
    CStarHopfAlgebra.comul_mul_one_tmul_of_comul_one_sub_mul_tmul_self hp_proj h0⟩

/-- Every idempotent state $\varphi$ coincides with `idempotentState` of its support projection. -/
theorem IsIdempotentState.eq_idempotentState {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState)
    (hpos : φ.IsPositive) : φ = (hφ.isGroupLikeProj_supportProjection hpos).idempotentState :=
  rieszDensity_injective <| (hφ.rieszDensity_eq hpos).trans
    (hφ.isGroupLikeProj_supportProjection hpos).rieszDensity_idempotentState.symm

/-- An idempotent state $\varphi$ equals `haarState A` iff its support projection is $1_A$. -/
theorem IsIdempotentState.eq_haarState_iff_supportProjection_eq_one {φ : WeakDual ℂ A}
    (hφ : φ.IsIdempotentState) (hpos : φ.IsPositive) :
    φ = CStarHopfAlgebra.haarState A ↔ φ.supportProjection hpos = 1 := by
  refine ⟨fun h ↦ ?_, fun hp1 ↦ rieszDensity_injective ?_⟩
  · subst h; exact CStarHopfAlgebra.supportProjection_haarState
  · rw [hφ.rieszDensity_eq hpos, hp1, CStarHopfAlgebra.haarState_one, inv_one, one_smul,
      rieszDensity_haarState]
end StarOrdered
end Ordered
end FranzSkalskiConverse
end WeakDual

namespace CStarHopfAlgebra

section FranzSkalskiBijection
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

variable (A) in
/-- **Franz--Skalski bijection**: idempotent states on a finite-dimensional complex $C^*$-Hopf
algebra $A$ are in canonical bijection with group-like $*$-projections in $A$. -/
def idempotentStateEquivGroupLikeProj :
    {φ : WeakDual ℂ A // φ.IsIdempotentState} ≃ {p : A // IsGroupLikeProj p} where
  toFun φ := ⟨φ.val.supportProjection φ.property.isPositive,
    φ.property.isGroupLikeProj_supportProjection φ.property.isPositive⟩
  invFun p := ⟨p.property.idempotentState, p.property.isIdempotentState_idempotentState⟩
  left_inv φ := Subtype.ext (φ.property.eq_idempotentState φ.property.isPositive).symm
  right_inv p := Subtype.ext
      (p.property.supportProjection_idempotentState p.property.isPositive_idempotentState)

/-- Definitional unfolding of `CStarHopfAlgebra.idempotentStateEquivGroupLikeProj`. -/
theorem idempotentStateEquivGroupLikeProj_def : idempotentStateEquivGroupLikeProj A =
    { toFun := fun φ ↦ ⟨φ.val.supportProjection φ.property.isPositive,
        φ.property.isGroupLikeProj_supportProjection φ.property.isPositive⟩
      invFun := fun p ↦ ⟨p.property.idempotentState, p.property.isIdempotentState_idempotentState⟩
      left_inv := fun φ ↦ Subtype.ext (φ.property.eq_idempotentState φ.property.isPositive).symm
      right_inv := fun p ↦ Subtype.ext
        (p.property.supportProjection_idempotentState p.property.isPositive_idempotentState) } :=
            rfl

@[simp, grind =] theorem idempotentStateEquivGroupLikeProj_apply
    (φ : {φ : WeakDual ℂ A // φ.IsIdempotentState}) :
    (idempotentStateEquivGroupLikeProj A φ : A) =
        φ.val.supportProjection φ.property.isPositive := rfl

@[simp, grind =] theorem idempotentStateEquivGroupLikeProj_symm_apply
    (p : {p : A // IsGroupLikeProj p}) :
    ((idempotentStateEquivGroupLikeProj A).symm p : WeakDual ℂ A) =
        p.property.idempotentState := rfl

/-- The support projection of `counitState A` is `haarProjection A`. -/
@[simp, grind =] theorem supportProjection_counitState (hpos : (counitState A).IsPositive) :
    (counitState A).supportProjection hpos = haarProjection A := by
  have heq : counitState A = (isGroupLikeProj_haarProjection (A := A)).idempotentState :=
    WeakDual.rieszDensity_injective <| WeakDual.rieszDensity_counitState.trans
      (isGroupLikeProj_haarProjection (A := A)).rieszDensity_idempotentState.symm
  have h := congrArg (fun φ : WeakDual ℂ A ↦ ∀ hp : φ.IsPositive,
    φ.supportProjection hp = haarProjection A) heq
  exact (Eq.mp h.symm (fun hp ↦
    (isGroupLikeProj_haarProjection (A := A)).supportProjection_idempotentState hp)) hpos
end FranzSkalskiBijection

/-! ### 2. Central Group-Like Projections and Quantum Subgroup Corners -/

section CenterHelper
variable {A : Type*} [CStarHopfAlgebra A]
private lemma mem_center_of_one_sub_mul_mul_eq_zero {p : A} (hp : IsStarProjection p)
    (h : ∀ a : A, (1 - p) * a * p = 0) : p ∈ Subalgebra.center ℂ A :=
  Subalgebra.mem_center_iff.mpr fun a ↦ by
    have hap : a * p = p * a * p := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h a)
    have hs := congrArg star (h (star a))
    rw [star_zero, star_mul, star_mul, hp.isSelfAdjoint.star_eq, star_star,
      hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_sub, mul_one, sub_eq_zero] at hs
    exact hap.trans hs.symm
end CenterHelper

section CentralEquiv
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] {p : A}

/-- **Franz--Skalski centrality equivalences**: for a group-like projection $p \in \mathcal{P}(A)$
with associated idempotent state $\varphi = \varphi_p$, centrality $p \in Z(A)$ is equivalent to
two-sidedness, $*$-invariance, or $S$-invariance of $N_\varphi$, traciality of $\varphi$,
commutation of $p \otimes p$ with $\Delta(A)$, and multiplicativity of $a \mapsto p a p$. -/
theorem IsGroupLikeProj.mem_center_tfae (hp : IsGroupLikeProj p)
    (hpos : hp.idempotentState.IsPositive) :
    List.TFAE [p ∈ Subalgebra.center ℂ A,
      ∀ x ∈ hp.idempotentState.leftNullIdeal hpos, ∀ a : A,
        x * a ∈ hp.idempotentState.leftNullIdeal hpos,
      ∀ x ∈ hp.idempotentState.leftNullIdeal hpos,
        star x ∈ hp.idempotentState.leftNullIdeal hpos,
      ∀ x ∈ hp.idempotentState.leftNullIdeal hpos,
        HopfAlgebra.antipode ℂ x ∈ hp.idempotentState.leftNullIdeal hpos,
      ∀ a b : A, hp.idempotentState (a * b) = hp.idempotentState (b * a),
      ∀ a : A, Coalgebra.comul (R := ℂ) a * (p ⊗ₜ[ℂ] p) =
        (p ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) a,
      ∀ a b : A, p * (a * b) * p = (p * a * p) * (p * b * p)] := by
  tfae_have 1 → 2 := fun hc x hx a ↦ by
    rw [hp.mem_leftNullIdeal_idempotentState_iff hpos] at hx ⊢
    rw [mul_assoc, Subalgebra.mem_center_iff.mp hc a, ← mul_assoc, hx, zero_mul]
  tfae_have 2 → 1 := fun h2 ↦ mem_center_of_one_sub_mul_mul_eq_zero hp.isStarProjection fun a ↦
    (hp.mem_leftNullIdeal_idempotentState_iff hpos).mp <| h2 (1 - p)
      ((hp.mem_leftNullIdeal_idempotentState_iff hpos).mpr hp.isStarProjection.one_sub_mul_self) a
  tfae_have 1 → 3 := fun hc x hx ↦ by
    rw [hp.mem_leftNullIdeal_idempotentState_iff hpos] at hx ⊢
    rw [Subalgebra.mem_center_iff.mp hc (star x), ← hp.star_eq, ← star_mul, hx, star_zero]
  tfae_have 3 → 1 := fun h3 ↦ mem_center_of_one_sub_mul_mul_eq_zero hp.isStarProjection fun a ↦ by
    have hmem : star a * (1 - p) ∈ hp.idempotentState.leftNullIdeal hpos := by
      rw [hp.mem_leftNullIdeal_idempotentState_iff hpos, mul_assoc,
        hp.isStarProjection.one_sub_mul_self, mul_zero]
    have hs := (hp.mem_leftNullIdeal_idempotentState_iff hpos).mp (h3 _ hmem)
    rwa [star_mul, hp.isStarProjection.one_sub.isSelfAdjoint.star_eq, star_star] at hs
  tfae_have 1 → 4 := fun hc x hx ↦ by
    rw [hp.mem_leftNullIdeal_idempotentState_iff hpos] at hx ⊢
    rw [Subalgebra.mem_center_iff.mp hc (HopfAlgebra.antipode ℂ x), ← hp.antipode_eq_self,
      ← HopfAlgebra.antipode_mul_antidistrib, hx, map_zero]
  tfae_have 4 → 1 := fun h4 ↦ mem_center_of_one_sub_mul_mul_eq_zero hp.isStarProjection fun a ↦ by
    have hmem : HopfAlgebra.antipode ℂ a * (1 - p) ∈ hp.idempotentState.leftNullIdeal hpos := by
      rw [hp.mem_leftNullIdeal_idempotentState_iff hpos, mul_assoc,
        hp.isStarProjection.one_sub_mul_self, mul_zero]
    have hs := (hp.mem_leftNullIdeal_idempotentState_iff hpos).mp (h4 _ hmem)
    rwa [HopfAlgebra.antipode_mul_antidistrib, map_sub, HopfAlgebra.antipode_one,
      hp.antipode_eq_self, antipode_antipode] at hs
  tfae_have 1 → 5 := fun hc a b ↦ by
    rw [hp.idempotentState_apply, hp.idempotentState_apply, mul_assoc a b p,
      Subalgebra.mem_center_iff.mp hc b, ← mul_assoc, haarState_mul_comm (a * p) b, mul_assoc,
      Subalgebra.mem_center_iff.mp hc a, ← mul_assoc]
  tfae_have 5 → 1 := fun h5 ↦ Subalgebra.mem_center_iff.mpr fun b ↦ by
    have heq (a : A) : haarState A (a * (b * p - p * b)) = 0 := by
      have h := h5 a b
      rw [hp.idempotentState_apply, hp.idempotentState_apply, mul_assoc a b p,
        haarState_mul_comm (b * a) p, ← mul_assoc p b a, haarState_mul_comm (p * b) a] at h
      rw [mul_sub, map_sub, mul_left_cancel₀ (inv_ne_zero hp.haarState_ne_zero) h, sub_self]
    exact sub_eq_zero.mp (WeakDual.isFaithful_iff.mp isFaithful_haarState _ (heq _))
  tfae_have 1 → 6 := fun hc a ↦ by
    let r := ℛ ℂ a; rw [← r.eq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Subalgebra.mem_center_iff.mp hc (r.left i), Subalgebra.mem_center_iff.mp hc (r.right i)]
  tfae_have 6 → 1 := fun h6 ↦ Subalgebra.mem_center_iff.mpr fun a ↦ by
    let Φ : A ⊗[ℂ] A →ₐ[ℂ] A := (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ A) (Bialgebra.counitAlgHom ℂ A))
    have hΦ_lin : Φ.toLinearMap =
        (TensorProduct.rid ℂ A).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).lTensor A :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hΦ_a : Φ (Coalgebra.comul (R := ℂ) a) = a := by
      simpa only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, one_smul] using
        LinearMap.congr_fun hΦ_lin (Coalgebra.comul (R := ℂ) a)
    have hΦ_p : Φ (p ⊗ₜ[ℂ] p) = p := by simp [Φ, hp.counit_eq_one]
    simpa only [map_mul, hΦ_a, hΦ_p] using congrArg Φ (h6 a)
  tfae_have 1 → 7 := fun hc a b ↦ by
    have hcomm : ∀ x : A, p * x * p = x * p := fun x ↦ by
      rw [← Subalgebra.mem_center_iff.mp hc x, mul_assoc, hp.mul_self]
    rw [hcomm, hcomm, hcomm, mul_assoc a p (b * p), ← mul_assoc p b p, hcomm b, ← mul_assoc]
  tfae_have 7 → 1 := fun h7 ↦ mem_center_of_one_sub_mul_mul_eq_zero hp.isStarProjection fun x ↦ by
    let u : A := (1 - p) * x * p
    have h7' : p * (star x * x) * p = p * star x * p * x * p := by
      calc p * (star x * x) * p = (p * star x * p) * (p * x * p) := h7 (star x) x
        _ = p * star x * (p * p) * x * p := by noncomm_ring
        _ = p * star x * p * x * p := by rw [hp.mul_self]
    have huu : star u * u = 0 := by
      calc star u * u = p * star x * ((1 - p) * (1 - p)) * x * p := by
            dsimp only [u]
            simp only [star_mul, hp.star_eq, hp.isStarProjection.one_sub.isSelfAdjoint.star_eq,
              mul_assoc]
        _ = p * (star x * x) * p - p * star x * p * x * p := by
            rw [hp.isStarProjection.one_sub.isIdempotentElem.eq]; noncomm_ring
        _ = 0 := sub_eq_zero.mpr h7'
    exact star_mul_self_eq_zero.mp huu
  tfae_finish

/-- Centrality of $p$ is equivalent to $N_{\varphi_p}$ being a two-sided ideal. -/
theorem IsGroupLikeProj.mem_center_iff_leftNullIdeal_mul_mem (hp : IsGroupLikeProj p)
    (hpos : hp.idempotentState.IsPositive) : p ∈ Subalgebra.center ℂ A ↔
      ∀ x ∈ hp.idempotentState.leftNullIdeal hpos, ∀ a : A,
        x * a ∈ hp.idempotentState.leftNullIdeal hpos := (hp.mem_center_tfae hpos).out 1 2

/-- Centrality of $p$ is equivalent to $N_{\varphi_p}$ being self-adjoint. -/
theorem IsGroupLikeProj.mem_center_iff_leftNullIdeal_star_mem (hp : IsGroupLikeProj p)
    (hpos : hp.idempotentState.IsPositive) : p ∈ Subalgebra.center ℂ A ↔
      ∀ x ∈ hp.idempotentState.leftNullIdeal hpos,
        star x ∈ hp.idempotentState.leftNullIdeal hpos := (hp.mem_center_tfae hpos).out 1 3

/-- Centrality of $p$ is equivalent to $N_{\varphi_p}$ being $S$-invariant. -/
theorem IsGroupLikeProj.mem_center_iff_leftNullIdeal_antipode_mem (hp : IsGroupLikeProj p)
    (hpos : hp.idempotentState.IsPositive) : p ∈ Subalgebra.center ℂ A ↔
      ∀ x ∈ hp.idempotentState.leftNullIdeal hpos,
        HopfAlgebra.antipode ℂ x ∈ hp.idempotentState.leftNullIdeal hpos :=
  (hp.mem_center_tfae hpos).out 1 4

/-- Centrality of $p$ is equivalent to traciality of `hp.idempotentState`. -/
theorem IsGroupLikeProj.mem_center_iff_idempotentState_mul_comm (hp : IsGroupLikeProj p) :
    p ∈ Subalgebra.center ℂ A ↔
      ∀ a b : A, hp.idempotentState (a * b) = hp.idempotentState (b * a) :=
  (hp.mem_center_tfae hp.isPositive_idempotentState).out 1 5

/-- Centrality of $p$ is equivalent to $p \otimes p$ commuting with $\Delta(a)$ for all $a$. -/
theorem IsGroupLikeProj.mem_center_iff_comul_mul_tmul_self_comm (hp : IsGroupLikeProj p) :
    p ∈ Subalgebra.center ℂ A ↔ ∀ a : A, Coalgebra.comul (R := ℂ) a * (p ⊗ₜ[ℂ] p) =
      (p ⊗ₜ[ℂ] p) * Coalgebra.comul (R := ℂ) a :=
  (hp.mem_center_tfae hp.isPositive_idempotentState).out 1 6

/-- Centrality of $p$ is equivalent to multiplicativity of corner compression $a \mapsto p a p$. -/
theorem IsGroupLikeProj.mem_center_iff_corner_mul (hp : IsGroupLikeProj p) :
    p ∈ Subalgebra.center ℂ A ↔ ∀ a b : A, p * (a * b) * p = (p * a * p) * (p * b * p) :=
  (hp.mem_center_tfae hp.isPositive_idempotentState).out 1 7
end CentralEquiv
/-! #### Quantum Subgroup Corner $C^*$-Hopf Structure -/
section SubgroupCornerBasic
variable {A : Type*} [CStarHopfAlgebra A] {p : A}
/-- The **quantum subgroup corner** $p A p = \{x \in A : p x p = x\}$ associated with a central
group-like projection $p \in Z(A)$, equipped with identity $p$. -/
def SubgroupCorner (hp : IsGroupLikeProj p) (_hp_center : p ∈ Subalgebra.center ℂ A) : Type _ :=
  hp.isStarProjection.corner

/-- Unital $C^*$-algebra structure on `SubgroupCorner hp hp_center`. -/
instance instCStarAlgebraSubgroupCorner (hp : IsGroupLikeProj p)
    (hp_center : p ∈ Subalgebra.center ℂ A) : CStarAlgebra (SubgroupCorner hp hp_center) :=
  inferInstanceAs (CStarAlgebra hp.isStarProjection.corner)

/-- Finite-dimensionality of `SubgroupCorner hp hp_center`. -/
instance instFiniteDimensionalSubgroupCorner [FiniteDimensional ℂ A] (hp : IsGroupLikeProj p)
    (hp_center : p ∈ Subalgebra.center ℂ A) : FiniteDimensional ℂ (SubgroupCorner hp hp_center) :=
  inferInstanceAs (FiniteDimensional ℂ hp.isStarProjection.corner.toSubmodule)
namespace SubgroupCorner
variable {hp : IsGroupLikeProj p} {hp_center : p ∈ Subalgebra.center ℂ A}
/-- Underlying element of $A$ of an element in `SubgroupCorner hp hp_center`. -/
@[coe] def val (x : SubgroupCorner hp hp_center) : A := Subtype.val x

/-- Coercion from `SubgroupCorner hp hp_center` into the ambient $C^*$-Hopf algebra $A$. -/
instance instCoeOut : CoeOut (SubgroupCorner hp hp_center) A := ⟨val⟩

theorem val_injective : Function.Injective (val (hp := hp) (hp_center := hp_center)) :=
  Subtype.val_injective

@[ext] theorem ext {x y : SubgroupCorner hp hp_center} (h : (x : A) = (y : A)) : x = y :=
  Subtype.ext h

theorem corner_eq (x : SubgroupCorner hp hp_center) : p * (x : A) * p = (x : A) := x.property

theorem mul_proj (x : SubgroupCorner hp hp_center) : (x : A) * p = (x : A) := by
  calc (x : A) * p = (p * (x : A) * p) * p := by rw [x.corner_eq]
    _ = (x : A) := by rw [mul_assoc, hp.mul_self, x.corner_eq]

variable (hp hp_center) in
/-- Linear inclusion `SubgroupCorner hp hp_center →ₗ[ℂ] A`. -/
def incl : SubgroupCorner hp hp_center →ₗ[ℂ] A := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem incl_apply (x : SubgroupCorner hp hp_center) :
    incl hp hp_center x = (x : A) := rfl
end SubgroupCorner
end SubgroupCornerBasic
section SubgroupCornerHopf
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]
section FixedCorner
variable {p : A} (hp : IsGroupLikeProj p) (hp_center : p ∈ Subalgebra.center ℂ A)

/-- The canonical surjective unital $*$-algebra projection $\rho \colon A \to p A p$ onto
`SubgroupCorner hp hp_center` sending $a \mapsto p a p = a p$. -/
def subgroupCornerProj : A →⋆ₐ[ℂ] SubgroupCorner hp hp_center where
  toFun a := ⟨p * a * p, hp.isStarProjection.mul_mem_corner a⟩
  map_one' := SubgroupCorner.ext <| by change p * 1 * p = p; rw [mul_one, hp.mul_self]
  map_mul' a b := SubgroupCorner.ext <| hp.mem_center_iff_corner_mul.mp hp_center a b
  map_zero' := SubgroupCorner.ext <| by change p * 0 * p = 0; simp
  map_add' a b := SubgroupCorner.ext <| by change p * (a + b) * p = _; rw [mul_add, add_mul]; rfl
  commutes' c := SubgroupCorner.ext <| by
    change p * algebraMap ℂ A c * p = c • p
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hp.mul_self]
  map_star' a := SubgroupCorner.ext <| by
    change p * star a * p = star (p * a * p); rw [star_mul, star_mul, hp.star_eq, mul_assoc]

@[simp, grind =] theorem val_subgroupCornerProj (a : A) :
    (subgroupCornerProj hp hp_center a : A) = a * p := by
  change p * a * p = a * p; rw [← Subalgebra.mem_center_iff.mp hp_center a, mul_assoc, hp.mul_self]

@[simp, grind =] theorem subgroupCornerProj_val (x : SubgroupCorner hp hp_center) :
    subgroupCornerProj hp hp_center (x : A) = x :=
  SubgroupCorner.ext <| (val_subgroupCornerProj hp hp_center (x : A)).trans x.mul_proj

@[simp, grind =] theorem subgroupCornerProj_self : subgroupCornerProj hp hp_center p = 1 :=
  SubgroupCorner.ext <| (val_subgroupCornerProj hp hp_center p).trans hp.mul_self

/-- Surjectivity of `subgroupCornerProj hp hp_center`. -/
theorem surjective_subgroupCornerProj : Function.Surjective (subgroupCornerProj hp hp_center) :=
  fun x ↦ ⟨(x : A), subgroupCornerProj_val hp hp_center x⟩

/-- The kernel of `subgroupCornerProj hp hp_center` is `{x : A | x * p = 0}`. -/
theorem ker_subgroupCornerProj :
    (RingHom.ker (subgroupCornerProj hp hp_center : A →+* SubgroupCorner hp hp_center) : Set A) =
      {x : A | x * p = 0} := by
  ext x; change subgroupCornerProj hp hp_center x = 0 ↔ x * p = 0
  rw [← SubgroupCorner.val_injective.eq_iff, val_subgroupCornerProj]; rfl

/-- The kernel of `subgroupCornerProj hp hp_center` equals $N_{\varphi_p}$ as sets. -/
theorem ker_subgroupCornerProj_eq_leftNullIdeal (hpos : hp.idempotentState.IsPositive) :
    (RingHom.ker (subgroupCornerProj hp hp_center : A →+* SubgroupCorner hp hp_center) : Set A) =
      (hp.idempotentState.leftNullIdeal hpos : Set A) := by
  ext x; rw [Set.ext_iff.mp (ker_subgroupCornerProj hp hp_center) x, Set.mem_ofPred_eq,
    SetLike.mem_coe, hp.mem_leftNullIdeal_idempotentState_iff hpos]

/-- Linear comultiplication on `SubgroupCorner hp hp_center`. -/
def subgroupCornerComulLinear : SubgroupCorner hp hp_center →ₗ[ℂ]
    SubgroupCorner hp hp_center ⊗[ℂ] SubgroupCorner hp hp_center :=
  TensorProduct.map (subgroupCornerProj hp hp_center).toLinearMap
    (subgroupCornerProj hp hp_center).toLinearMap ∘ₗ
    Coalgebra.comul (R := ℂ) ∘ₗ SubgroupCorner.incl hp hp_center

/-- Linear counit on `SubgroupCorner hp hp_center`. -/
def subgroupCornerCounitLinear : SubgroupCorner hp hp_center →ₗ[ℂ] ℂ :=
  Coalgebra.counit (R := ℂ) ∘ₗ SubgroupCorner.incl hp hp_center

/-- Linear antipode on `SubgroupCorner hp hp_center`. -/
def subgroupCornerAntipodeLinear : SubgroupCorner hp hp_center →ₗ[ℂ] SubgroupCorner hp hp_center :=
  (subgroupCornerProj hp hp_center).toLinearMap ∘ₗ
    HopfAlgebra.antipode ℂ ∘ₗ SubgroupCorner.incl hp hp_center

private lemma subgroupCornerComul_proj (a : A) :
    subgroupCornerComulLinear hp hp_center (subgroupCornerProj hp hp_center a) =
      TensorProduct.map (subgroupCornerProj hp hp_center).toLinearMap
        (subgroupCornerProj hp hp_center).toLinearMap (Coalgebra.comul (R := ℂ) a) := by
  let ρ := subgroupCornerProj hp hp_center; let ι := SubgroupCorner.incl hp hp_center
  have hret : ρ.toLinearMap ∘ₗ ι = LinearMap.id :=
    LinearMap.ext (subgroupCornerProj_val hp hp_center)
  have hinj : Function.Injective (TensorProduct.map ι ι) :=
    Function.LeftInverse.injective (g := TensorProduct.map ρ.toLinearMap ρ.toLinearMap) fun t ↦ by
      have hc : TensorProduct.map ρ.toLinearMap ρ.toLinearMap ∘ₗ TensorProduct.map ι ι =
          LinearMap.id := by rw [← TensorProduct.map_comp, hret, TensorProduct.map_id]
      exact LinearMap.congr_fun hc t
  have hval_map : TensorProduct.map ι ι ∘ₗ TensorProduct.map ρ.toLinearMap ρ.toLinearMap =
      LinearMap.mulRight ℂ (p ⊗ₜ[ℂ] p) :=
    TensorProduct.ext' fun x y ↦ by simp [ι, ρ, Algebra.TensorProduct.tmul_mul_tmul]
  have hρ_comul_p : TensorProduct.map ρ.toLinearMap ρ.toLinearMap (Coalgebra.comul (R := ℂ) p) =
      (1 : SubgroupCorner hp hp_center ⊗[ℂ] SubgroupCorner hp hp_center) := hinj <| by
    have h1 := LinearMap.congr_fun hval_map (Coalgebra.comul (R := ℂ) p)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at h1
    rw [h1, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
    change Coalgebra.comul (R := ℂ) p * (p ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p
    exact (sub_eq_zero.mp (by
      simpa only [map_sub, Bialgebra.comul_one, sub_mul, one_mul] using
        hp.comul_one_sub_mul_tmul_self)).symm
  have hmap_mul (u v : A ⊗[ℂ] A) : TensorProduct.map ρ.toLinearMap ρ.toLinearMap (u * v) =
      TensorProduct.map ρ.toLinearMap ρ.toLinearMap u *
        TensorProduct.map ρ.toLinearMap ρ.toLinearMap v :=
    map_mul (Algebra.TensorProduct.map ρ.toAlgHom ρ.toAlgHom) u v
  change TensorProduct.map ρ.toLinearMap ρ.toLinearMap (Coalgebra.comul (R := ℂ) (ρ a : A)) = _
  rw [val_subgroupCornerProj, Bialgebra.comul_mul, hmap_mul, hρ_comul_p, mul_one]

private lemma subgroupCornerCounit_proj (a : A) :
    subgroupCornerCounitLinear hp hp_center (subgroupCornerProj hp hp_center a) =
      Coalgebra.counit (R := ℂ) a := by
  change Coalgebra.counit (R := ℂ) (subgroupCornerProj hp hp_center a : A) = _
  rw [val_subgroupCornerProj, Bialgebra.counit_mul, hp.counit_eq_one, mul_one]

private lemma subgroupCornerAntipode_proj (a : A) :
    subgroupCornerAntipodeLinear hp hp_center (subgroupCornerProj hp hp_center a) =
      subgroupCornerProj hp hp_center (HopfAlgebra.antipode ℂ a) :=
  SubgroupCorner.ext <| by
    change (subgroupCornerProj hp hp_center
      (HopfAlgebra.antipode ℂ (subgroupCornerProj hp hp_center a : A)) : A) = _
    rw [val_subgroupCornerProj, val_subgroupCornerProj, val_subgroupCornerProj,
      HopfAlgebra.antipode_mul_antidistrib, hp.antipode_eq_self,
      ← Subalgebra.mem_center_iff.mp hp_center (HopfAlgebra.antipode ℂ a), mul_assoc, hp.mul_self]

/-- Coalgebra structure on `SubgroupCorner hp hp_center`. -/
instance instCoalgebraSubgroupCorner : Coalgebra ℂ (SubgroupCorner hp hp_center) where
  comul := subgroupCornerComulLinear hp hp_center
  counit := subgroupCornerCounitLinear hp hp_center
  coassoc := by
    let ρ := subgroupCornerProj hp hp_center; let ρL := ρ.toLinearMap
    let ΔK := subgroupCornerComulLinear hp hp_center
    let M₃ := TensorProduct.map ρL (TensorProduct.map ρL ρL)
    let M₃' := TensorProduct.map (TensorProduct.map ρL ρL) ρL
    have hassoc : (TensorProduct.assoc ℂ (SubgroupCorner hp hp_center) (SubgroupCorner hp hp_center)
        (SubgroupCorner hp hp_center)).toLinearMap ∘ₗ M₃' =
        M₃ ∘ₗ (TensorProduct.assoc ℂ A A A).toLinearMap :=
      TensorProduct.ext_threefold fun _ _ _ ↦ rfl
    have hrT : ΔK.rTensor _ ∘ₗ TensorProduct.map ρL ρL =
        M₃' ∘ₗ (Coalgebra.comul (R := ℂ)).rTensor A :=
      TensorProduct.ext' fun _ _ ↦ by simp [M₃', ΔK, ρL, ρ, subgroupCornerComul_proj]
    have hlT : ΔK.lTensor _ ∘ₗ TensorProduct.map ρL ρL =
        M₃ ∘ₗ (Coalgebra.comul (R := ℂ)).lTensor A :=
      TensorProduct.ext' fun _ _ ↦ by simp [M₃, ΔK, ρL, ρ, subgroupCornerComul_proj]
    refine LinearMap.ext fun x ↦ ?_; rw [← subgroupCornerProj_val hp hp_center x]
    change (TensorProduct.assoc ℂ _ _ _).toLinearMap (ΔK.rTensor _ (ΔK (ρ (x : A)))) =
      ΔK.lTensor _ (ΔK (ρ (x : A)))
    rw [subgroupCornerComul_proj]
    calc (TensorProduct.assoc ℂ _ _ _).toLinearMap
            ((ΔK.rTensor _ ∘ₗ TensorProduct.map ρL ρL) (Coalgebra.comul (R := ℂ) (x : A)))
        = M₃ (TensorProduct.assoc ℂ A A A
            ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) (x : A)))) := by
          rw [hrT, ← LinearMap.comp_apply, ← LinearMap.comp_assoc, hassoc]; rfl
      _ = ΔK.lTensor _ (TensorProduct.map ρL ρL (Coalgebra.comul (R := ℂ) (x : A))) := by
          rw [Coalgebra.coassoc_apply]; exact LinearMap.congr_fun hlT.symm _
  rTensor_counit_comp_comul := by
    let ρ := subgroupCornerProj hp hp_center; let ρL := ρ.toLinearMap
    let εK := subgroupCornerCounitLinear hp hp_center
    have hrε : εK.rTensor _ ∘ₗ TensorProduct.map ρL ρL =
        TensorProduct.map LinearMap.id ρL ∘ₗ (Coalgebra.counit (R := ℂ)).rTensor A :=
      TensorProduct.ext' fun _ _ ↦ by simp [εK, ρL, ρ, subgroupCornerCounit_proj]
    refine LinearMap.ext fun x ↦ ?_; rw [← subgroupCornerProj_val hp hp_center x]
    change εK.rTensor _ (subgroupCornerComulLinear hp hp_center (ρ (x : A))) = 1 ⊗ₜ[ℂ] ρL (x : A)
    rw [subgroupCornerComul_proj]
    simpa only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, TensorProduct.map_tmul,
      LinearMap.id_apply] using LinearMap.congr_fun hrε (Coalgebra.comul (R := ℂ) (x : A))
  lTensor_counit_comp_comul := by
    let ρ := subgroupCornerProj hp hp_center; let ρL := ρ.toLinearMap
    let εK := subgroupCornerCounitLinear hp hp_center
    have hlε : εK.lTensor _ ∘ₗ TensorProduct.map ρL ρL =
        TensorProduct.map ρL LinearMap.id ∘ₗ (Coalgebra.counit (R := ℂ)).lTensor A :=
      TensorProduct.ext' fun _ _ ↦ by simp [εK, ρL, ρ, subgroupCornerCounit_proj]
    refine LinearMap.ext fun x ↦ ?_; rw [← subgroupCornerProj_val hp hp_center x]
    change εK.lTensor _ (subgroupCornerComulLinear hp hp_center (ρ (x : A))) = ρL (x : A) ⊗ₜ[ℂ] 1
    rw [subgroupCornerComul_proj]
    simpa only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, TensorProduct.map_tmul,
      LinearMap.id_apply] using LinearMap.congr_fun hlε (Coalgebra.comul (R := ℂ) (x : A))

/-- Bialgebra structure on `SubgroupCorner hp hp_center`. -/
instance instBialgebraSubgroupCorner : Bialgebra ℂ (SubgroupCorner hp hp_center) :=
  Bialgebra.mk' ℂ (SubgroupCorner hp hp_center)
    (by have h1 := subgroupCornerCounit_proj hp hp_center 1
        rwa [map_one (subgroupCornerProj hp hp_center), Bialgebra.counit_one] at h1)
    (fun {x y} ↦ by
      rw [← subgroupCornerProj_val hp hp_center x, ← subgroupCornerProj_val hp hp_center y,
        ← map_mul]
      exact (subgroupCornerCounit_proj hp hp_center _).trans ((Bialgebra.counit_mul _ _).trans
        (congrArg₂ (· * ·) (subgroupCornerCounit_proj hp hp_center _).symm
          (subgroupCornerCounit_proj hp hp_center _).symm)))
    (by let ρ := subgroupCornerProj hp hp_center
        have h1 := subgroupCornerComul_proj hp hp_center 1
        rw [show subgroupCornerProj hp hp_center 1 = 1 from map_one ρ, Bialgebra.comul_one] at h1
        exact h1.trans (map_one (Algebra.TensorProduct.map ρ.toAlgHom ρ.toAlgHom)))
    (fun {x y} ↦ by
      let ρ := subgroupCornerProj hp hp_center
      rw [← subgroupCornerProj_val hp hp_center x, ← subgroupCornerProj_val hp hp_center y,
        ← map_mul]
      change subgroupCornerComulLinear hp hp_center _ =
        subgroupCornerComulLinear hp hp_center _ * subgroupCornerComulLinear hp hp_center _
      rw [subgroupCornerComul_proj, subgroupCornerComul_proj, subgroupCornerComul_proj,
        Bialgebra.comul_mul]
      exact map_mul (Algebra.TensorProduct.map ρ.toAlgHom ρ.toAlgHom) _ _)

private lemma subgroupCornerMul_map_proj :
    LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map (subgroupCornerProj hp hp_center).toLinearMap
      (subgroupCornerProj hp hp_center).toLinearMap =
      (subgroupCornerProj hp hp_center).toLinearMap ∘ₗ LinearMap.mul' ℂ A :=
  TensorProduct.ext' fun u v ↦ (map_mul (subgroupCornerProj hp hp_center) u v).symm

/-- Hopf algebra structure on `SubgroupCorner hp hp_center`. -/
instance instHopfAlgebraSubgroupCorner : HopfAlgebra ℂ (SubgroupCorner hp hp_center) where
  __ := instBialgebraSubgroupCorner hp hp_center
  antipode := subgroupCornerAntipodeLinear hp hp_center
  mul_antipode_rTensor_comul := by
    let ρ := subgroupCornerProj hp hp_center; let ρL := ρ.toLinearMap
    let SK := subgroupCornerAntipodeLinear hp hp_center
    have hS : SK.rTensor _ ∘ₗ TensorProduct.map ρL ρL =
        TensorProduct.map ρL ρL ∘ₗ (HopfAlgebra.antipode ℂ).rTensor A :=
      TensorProduct.ext' fun _ _ ↦ by simp [SK, ρL, ρ, subgroupCornerAntipode_proj]
    refine LinearMap.ext fun x ↦ ?_; rw [← subgroupCornerProj_val hp hp_center x]
    change LinearMap.mul' ℂ _ (SK.rTensor _ (subgroupCornerComulLinear hp hp_center (ρ (x : A)))) =
      Algebra.linearMap ℂ _ (subgroupCornerCounitLinear hp hp_center (ρ (x : A)))
    rw [subgroupCornerComul_proj, subgroupCornerCounit_proj]
    have h1 := LinearMap.congr_fun hS (Coalgebra.comul (R := ℂ) (x : A))
    have h2 := LinearMap.congr_fun (subgroupCornerMul_map_proj hp hp_center)
      ((HopfAlgebra.antipode ℂ).rTensor A (Coalgebra.comul (R := ℂ) (x : A)))
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, HopfAlgebra.mul_antipode_rTensor_comul_apply]
    exact ρ.toAlgHom.commutes (Coalgebra.counit (R := ℂ) (x : A))
  mul_antipode_lTensor_comul := by
    let ρ := subgroupCornerProj hp hp_center; let ρL := ρ.toLinearMap
    let SK := subgroupCornerAntipodeLinear hp hp_center
    have hS : SK.lTensor _ ∘ₗ TensorProduct.map ρL ρL =
        TensorProduct.map ρL ρL ∘ₗ (HopfAlgebra.antipode ℂ).lTensor A :=
      TensorProduct.ext' fun _ _ ↦ by simp [SK, ρL, ρ, subgroupCornerAntipode_proj]
    refine LinearMap.ext fun x ↦ ?_; rw [← subgroupCornerProj_val hp hp_center x]
    change LinearMap.mul' ℂ _ (SK.lTensor _ (subgroupCornerComulLinear hp hp_center (ρ (x : A)))) =
      Algebra.linearMap ℂ _ (subgroupCornerCounitLinear hp hp_center (ρ (x : A)))
    rw [subgroupCornerComul_proj, subgroupCornerCounit_proj]
    have h1 := LinearMap.congr_fun hS (Coalgebra.comul (R := ℂ) (x : A))
    have h2 := LinearMap.congr_fun (subgroupCornerMul_map_proj hp hp_center)
      ((HopfAlgebra.antipode ℂ).lTensor A (Coalgebra.comul (R := ℂ) (x : A)))
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, HopfAlgebra.mul_antipode_lTensor_comul_apply]
    exact ρ.toAlgHom.commutes (Coalgebra.counit (R := ℂ) (x : A))

/-- $*$-coalgebra compatibility on `SubgroupCorner hp hp_center`. -/
instance instStarCoalgebraSubgroupCorner :
    TauCeti.StarCoalgebra ℂ (SubgroupCorner hp hp_center) where
  comul_star x := by
    let ρ := subgroupCornerProj hp hp_center
    have hstar_map (u : A ⊗[ℂ] A) : TensorProduct.map ρ.toLinearMap ρ.toLinearMap (star u) =
        star (TensorProduct.map ρ.toLinearMap ρ.toLinearMap u) := by
      induction u using TensorProduct.inductionOn with
      | tmul a b => simp [TensorProduct.star_tmul, map_star]
      | add u₁ u₂ ih₁ ih₂ => rw [star_add, map_add, ih₁, ih₂, map_add, star_add]
    rw [← subgroupCornerProj_val hp hp_center x, ← map_star]
    change subgroupCornerComulLinear hp hp_center (ρ (star (x : A))) =
      star (subgroupCornerComulLinear hp hp_center (ρ (x : A)))
    rw [subgroupCornerComul_proj, subgroupCornerComul_proj, TauCeti.StarCoalgebra.comul_star,
      hstar_map]

/-- **Quotient $C^*$-Hopf algebra instance** on `SubgroupCorner hp hp_center`. -/
instance instCStarHopfAlgebraSubgroupCorner : CStarHopfAlgebra (SubgroupCorner hp hp_center) where
  __ := instCStarAlgebraSubgroupCorner hp hp_center
  __ := instHopfAlgebraSubgroupCorner hp hp_center
  __ := instStarCoalgebraSubgroupCorner hp hp_center

/-- `subgroupCornerProj` intertwines comultiplication:
$\Delta_{p A p}(\rho(a)) = (\rho \otimes \rho)(\Delta(a))$. -/
theorem comul_subgroupCornerProj (a : A) :
    Coalgebra.comul (R := ℂ) (subgroupCornerProj hp hp_center a) =
      TensorProduct.map (subgroupCornerProj hp hp_center).toLinearMap
        (subgroupCornerProj hp hp_center).toLinearMap (Coalgebra.comul (R := ℂ) a) :=
  subgroupCornerComul_proj hp hp_center a

/-- `subgroupCornerProj` intertwines the counit: $\varepsilon_{p A p}(\rho(a)) = \varepsilon(a)$. -/
@[grind =] theorem counit_subgroupCornerProj (a : A) :
    Coalgebra.counit (R := ℂ) (subgroupCornerProj hp hp_center a) = Coalgebra.counit (R := ℂ) a :=
  subgroupCornerCounit_proj hp hp_center a

@[simp, grind =] theorem counit_subgroupCorner_eq (x : SubgroupCorner hp hp_center) :
    Coalgebra.counit (R := ℂ) x = Coalgebra.counit (R := ℂ) (x : A) := rfl

/-- `subgroupCornerProj` intertwines the antipode: $S_{p A p}(\rho(a)) = \rho(S(a))$. -/
theorem antipode_subgroupCornerProj (a : A) :
    HopfAlgebra.antipode ℂ (subgroupCornerProj hp hp_center a) =
      subgroupCornerProj hp hp_center (HopfAlgebra.antipode ℂ a) :=
  subgroupCornerAntipode_proj hp hp_center a

@[simp, grind =] theorem val_antipode_subgroupCorner (x : SubgroupCorner hp hp_center) :
    ((HopfAlgebra.antipode ℂ x : SubgroupCorner hp hp_center) : A) =
      HopfAlgebra.antipode ℂ (x : A) := by
  change (subgroupCornerProj hp hp_center (HopfAlgebra.antipode ℂ (x : A)) : A) = _
  rw [val_subgroupCornerProj,
    Subalgebra.mem_center_iff.mp hp_center (HopfAlgebra.antipode ℂ (x : A))]
  calc p * HopfAlgebra.antipode ℂ (x : A)
      = HopfAlgebra.antipode ℂ p * HopfAlgebra.antipode ℂ (x : A) := by rw [hp.antipode_eq_self]
    _ = HopfAlgebra.antipode ℂ (x : A) := by rw [← HopfAlgebra.antipode_mul_antidistrib, x.mul_proj]
end FixedCorner

/-- **Converse quantum subgroup quotient theorem**: every surjective comultiplication-intertwining
unital $*$-homomorphism $\pi_{\mathrm{hom}} \colon A \to B$ has kernel generated by a unique
central group-like projection $p \in Z(A)$ with $\pi_{\mathrm{hom}}(p) = 1_B$. -/
theorem existsUnique_central_isGroupLikeProj_of_surjective
    {B : Type*} [CStarHopfAlgebra B] (π_hom : A →⋆ₐ[ℂ] B) (hsurj : Function.Surjective π_hom)
    (hcomul : ∀ a : A, Coalgebra.comul (R := ℂ) (π_hom a) =
      TensorProduct.map π_hom.toLinearMap π_hom.toLinearMap (Coalgebra.comul (R := ℂ) a)) :
    ∃! p : A, p ∈ Subalgebra.center ℂ A ∧ ∃ hp : IsGroupLikeProj p,
      (RingHom.ker (π_hom : A →+* B) : Set A) =
        (hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState : Set A) ∧
      (RingHom.ker (π_hom : A →+* B) : Set A) = {x : A | x * p = 0} ∧ π_hom p = 1 := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have _ : FiniteDimensional ℂ B := Module.Finite.of_surjective π_hom.toLinearMap hsurj
  let φ : WeakDual ℂ A := StrongDual.toWeakDual (((WeakDual.toStrongDual (haarState B) :
    B →ₗ[ℂ] ℂ).comp π_hom.toLinearMap).toContinuousLinearMap)
  have hφ_apply (a : A) : φ a = haarState B (π_hom a) := rfl
  have hφ_state : φ ∈ TauCeti.stateSpace A := TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨fun a ha ↦ by
      obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      rw [hφ_apply, map_mul, map_star]; exact isPositive_haarState _ (star_mul_self_nonneg _),
     by rw [hφ_apply, map_one, haarState_one]⟩
  have hφ_conv : φ.conv φ = φ := DFunLike.ext _ _ fun a ↦ by
    let r := ℛ ℂ a
    let rB : Coalgebra.Repr ℂ (π_hom a) (A × A) := ⟨r.index, fun i ↦ π_hom (r.left i),
      fun i ↦ π_hom (r.right i), by rw [hcomul a, ← r.eq, map_sum]; simp⟩
    exact (WeakDual.conv_apply_repr φ φ r).trans ((WeakDual.conv_apply_repr (haarState B)
      (haarState B) rB).symm.trans (by rw [haarState_conv_self, hφ_apply]))
  have hφ_idem : φ.IsIdempotentState := ⟨hφ_state, hφ_conv⟩
  let hpos := hφ_idem.isPositive; let p := φ.supportProjection hpos
  let hp : IsGroupLikeProj p := hφ_idem.isGroupLikeProj_supportProjection hpos
  have hker_null : (RingHom.ker (π_hom : A →+* B) : Set A) =
      (hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState : Set A) := by
    ext x; change π_hom x = 0 ↔ _
    rw [SetLike.mem_coe, WeakDual.mem_leftNullIdeal_iff, ← hφ_idem.eq_idempotentState hpos,
      hφ_apply, map_mul, map_star]
    exact ⟨fun hx ↦ by rw [hx, mul_zero, map_zero],
      WeakDual.isFaithful_iff.mp isFaithful_haarState _⟩
  have hker_set : (RingHom.ker (π_hom : A →+* B) : Set A) = {x : A | x * p = 0} := by
    ext x; rw [Set.ext_iff.mp hker_null x, SetLike.mem_coe,
      hp.mem_leftNullIdeal_idempotentState_iff hp.isPositive_idempotentState, Set.mem_ofPred_eq]
  have hp_center : p ∈ Subalgebra.center ℂ A := by
    rw [hp.mem_center_iff_leftNullIdeal_mul_mem hp.isPositive_idempotentState]; intro x hx a
    have hxa_ker : x * a ∈ (RingHom.ker (π_hom : A →+* B) : Set A) := by
      change π_hom (x * a) = 0
      rw [map_mul, show π_hom x = 0 from (Set.ext_iff.mp hker_null x).mpr hx, zero_mul]
    exact (Set.ext_iff.mp hker_null (x * a)).mp hxa_ker
  have hπp : π_hom p = 1 := by
    have h0 : π_hom (1 - p) = 0 :=
      (Set.ext_iff.mp hker_set (1 - p)).mpr hp.isStarProjection.one_sub_mul_self
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h0
  refine ⟨p, ⟨hp_center, hp, hker_null, hker_set, hπp⟩, fun q ⟨_, hq, _, hker_q, _⟩ ↦ ?_⟩
  have heq_ann (x : A) : x * q = 0 ↔ x * p = 0 := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp (hker_q.symm.trans hker_set) x
  have h1 : (1 - p) * q = 0 := (heq_ann (1 - p)).mpr hp.isStarProjection.one_sub_mul_self
  have h2 : (1 - q) * p = 0 := (heq_ann (1 - q)).mp hq.isStarProjection.one_sub_mul_self
  have hpq : p * q = q := (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h1)).symm
  have hqp : q * p = p := (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h2)).symm
  calc q = star (p * q) := by rw [hpq, hq.star_eq]
    _ = p := by rw [star_mul, hq.star_eq, hp.star_eq, hqp]
end SubgroupCornerHopf
end CStarHopfAlgebra

/-! ### 3. Franz--Gohm Cesàro Convergence of Convolution Powers -/

namespace WeakDual
section WeakDualEvalHelper
variable {A : Type*} [CStarHopfAlgebra A]
private lemma weakDual_sum_eval {ι : Type*} (s : Finset ι) (f : ι → WeakDual ℂ A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (f i a + ·) ih
end WeakDualEvalHelper

section CesaroLimit
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The **Cesàro limit state** $\nu_{\mathrm{Ces}} = \lim_{n \to \infty} \frac{1}{n}\sum_{k=1}^n
\nu^{\star k} \in S(A)$ of $\nu \in S(A)$, realized as $\varepsilon \circ P_\nu$. -/
def cesaroLimitState (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) : WeakDual ℂ A :=
  StrongDual.toWeakDual (((Coalgebra.counit (R := ℂ)).comp
    ((CStarHopfAlgebra.isSchwarzMap_markovSlice hν).cesaroProjection
      CStarHopfAlgebra.haarState_mem_stateSpace
      (isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState))).toContinuousLinearMap)

/-- Definitional unfolding of `WeakDual.cesaroLimitState`. -/
theorem cesaroLimitState_def (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A) :
    ν.cesaroLimitState hν = StrongDual.toWeakDual (((Coalgebra.counit (R := ℂ)).comp
      ((CStarHopfAlgebra.isSchwarzMap_markovSlice hν).cesaroProjection
        CStarHopfAlgebra.haarState_mem_stateSpace
        (isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState))).toContinuousLinearMap) := rfl

@[simp, grind =] theorem cesaroLimitState_apply (ν : WeakDual ℂ A) (hν : ν ∈ TauCeti.stateSpace A)
    (a : A) : ν.cesaroLimitState hν a = Coalgebra.counit (R := ℂ)
      ((CStarHopfAlgebra.isSchwarzMap_markovSlice hν).cesaroProjection
        CStarHopfAlgebra.haarState_mem_stateSpace
        (isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) a) := rfl

/-- Every positive-length Cesàro average $(n : \mathbb{C})^{-1} \bullet \sum_{j=1}^n \nu^{\star j}$
($1 \le n$) of a state $\nu \in S(A)$ belongs to `TauCeti.stateSpace A`. -/
theorem cesaroAvg_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℂ)⁻¹ • ∑ j ∈ Finset.Icc 1 n, ν.convPow j) ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · change 0 ≤ (n : ℂ)⁻¹ * (∑ j ∈ Finset.Icc 1 n, ν.convPow j) a
    rw [weakDual_sum_eval, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hn_pos.le))
      (Finset.sum_nonneg fun j _ ↦
        TauCeti.map_nonneg_of_mem_stateSpace (ν.convPow_mem_stateSpace hν j) ha)
  · change (n : ℂ)⁻¹ * (∑ j ∈ Finset.Icc 1 n, ν.convPow j) 1 = 1
    have hsum1 : (∑ j ∈ Finset.Icc 1 n, ν.convPow j 1) = (n : ℂ) := by
      calc ∑ j ∈ Finset.Icc 1 n, ν.convPow j 1
          = ∑ _j ∈ Finset.Icc 1 n, (1 : ℂ) := Finset.sum_congr rfl fun j _ ↦
              TauCeti.map_one_of_mem_stateSpace (ν.convPow_mem_stateSpace hν j)
        _ = (n : ℂ) := by rw [Finset.sum_const, Nat.card_Icc]; simp [show n + 1 - 1 = n by omega]
    rw [weakDual_sum_eval, hsum1]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- **Cesàro convergence of convolution powers** (`Icc 1 n`, real scaling). -/
theorem tendsto_cesaro_convPow_Icc {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, ν.convPow k)
      atTop (𝓝 (ν.cesaroLimitState hν)) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]; intro a
  let εCLM : A →L[ℂ] ℂ := (Coalgebra.counit (R := ℂ)).toContinuousLinearMap
  have htend := (εCLM.continuous.tendsto _).comp
    ((CStarHopfAlgebra.isSchwarzMap_markovSlice hν).tendsto_cesaro_Icc
      CStarHopfAlgebra.haarState_mem_stateSpace
      (isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
      (CStarHopfAlgebra.haarState_markovSlice hν) a)
  refine htend.congr fun n ↦ ?_
  simp only [Function.comp_apply, εCLM, LinearMap.coe_toContinuousLinearMap', map_smul, map_sum,
    smul_eq_mul]
  have hpow (k : ℕ) :
      Coalgebra.counit (R := ℂ) (((CStarHopfAlgebra.markovSlice ν) ^ k) a) = ν.convPow k a := by
    rw [← CStarHopfAlgebra.markovSlice_convPow, CStarHopfAlgebra.counit_markovSlice]
  simp_rw [hpow]; change (n : ℂ)⁻¹ * _ = (n : ℝ)⁻¹ • ((∑ k ∈ Finset.Icc 1 n, ν.convPow k) a)
  rw [weakDual_sum_eval, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- **Cesàro convergence of convolution powers** (`Icc 1 n`, complex scaling). -/
theorem tendsto_cesaro_convPow_Icc_complex {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, ν.convPow k)
      atTop (𝓝 (ν.cesaroLimitState hν)) :=
  (tendsto_cesaro_convPow_Icc hν).congr fun n ↦ DFunLike.ext _ _ fun a ↦ by
    change (n : ℝ)⁻¹ • ((∑ k ∈ Finset.Icc 1 n, ν.convPow k) a) =
      (n : ℂ)⁻¹ * ((∑ k ∈ Finset.Icc 1 n, ν.convPow k) a)
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- `ν.cesaroLimitState hν` belongs to the state space $S(A)$. -/
theorem cesaroLimitState_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ν.cesaroLimitState hν ∈ TauCeti.stateSpace A :=
  TauCeti.isCompact_stateSpace.isClosed.mem_of_tendsto (tendsto_cesaro_convPow_Icc_complex hν)
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact cesaroAvg_mem_stateSpace hν hn)

/-- Positivity of `ν.cesaroLimitState hν`. -/
theorem isPositive_cesaroLimitState {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    (ν.cesaroLimitState hν).IsPositive :=
  isPositive_of_mem_stateSpace (cesaroLimitState_mem_stateSpace hν)

/-- Left convolution invariance $\nu \star \nu_{\mathrm{Ces}} = \nu_{\mathrm{Ces}}$. -/
@[simp, grind =] theorem conv_cesaroLimitState {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ν.conv (ν.cesaroLimitState hν) = ν.cesaroLimitState hν :=
  DFunLike.ext _ _ fun a ↦ by
    rw [conv_apply_eq_markovSlice, cesaroLimitState_apply, cesaroLimitState_apply,
      (CStarHopfAlgebra.isSchwarzMap_markovSlice hν).cesaroProjection_apply_map
        CStarHopfAlgebra.haarState_mem_stateSpace
        (isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
        (CStarHopfAlgebra.haarState_markovSlice hν)]

/-- **Idempotence of the Cesàro limit state**: `ν.cesaroLimitState hν` is an idempotent state. -/
theorem isIdempotentState_cesaroLimitState {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    (ν.cesaroLimitState hν).IsIdempotentState := by
  refine ⟨cesaroLimitState_mem_stateSpace hν, DFunLike.ext _ _ fun a ↦ ?_⟩
  obtain ⟨φ, hφ_eq⟩ : ∃ φ, ν.cesaroLimitState hν = φ := ⟨_, rfl⟩
  rw [hφ_eq]
  have hνφ : ν.conv φ = φ := by rw [← hφ_eq, conv_cesaroLimitState hν]
  have hpow (k : ℕ) : (ν.convPow k).conv φ = φ := by
    induction k with
    | zero => exact counitState_conv φ
    | succ k ih => rw [convPow_succ, conv_assoc, ih, hνφ]
  let r := ℛ ℂ a
  let σ : ℕ → WeakDual ℂ A := fun n ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, ν.convPow k
  have hσ_eval (n : ℕ) (x : A) : σ n x = (n : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ν.convPow k x := by
    change (n : ℂ)⁻¹ * (∑ k ∈ Finset.Icc 1 n, ν.convPow k) x = _; rw [weakDual_sum_eval]
  have heval_lim (x : A) : Tendsto (fun n ↦ σ n x) atTop (𝓝 (φ x)) :=
    ((WeakDual.continuous_eval continuous_id x).tendsto φ).comp
      (hφ_eq ▸ tendsto_cesaro_convPow_Icc_complex hν)
  have htend₁ : Tendsto (fun n ↦ ∑ i ∈ r.index, σ n (r.left i) * φ (r.right i)) atTop
      (𝓝 ((φ.conv φ) a)) := by
    rw [conv_apply_repr φ φ r]
    exact tendsto_finsetSum r.index fun i _ ↦ (heval_lim (r.left i)).mul_const (φ (r.right i))
  have htend₂ : Tendsto (fun n ↦ ∑ i ∈ r.index, σ n (r.left i) * φ (r.right i)) atTop
      (𝓝 (φ a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp_rw [hσ_eval, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (k : ℕ) : ∑ i ∈ r.index, ν.convPow k (r.left i) * φ (r.right i) = φ a := by
      rw [← conv_apply_repr (ν.convPow k) φ r, hpow k]
    simp_rw [hinner]
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  exact tendsto_nhds_unique htend₁ htend₂
end CesaroLimit
end WeakDual
end
end
