module

public import PaperLib.Analysis.MvPolynomial.CircleZonal
public import PaperLib.Analysis.MvPolynomial.FunkHeckeGeneral
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Geometry.Sphere.Covering

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Schoenberg's Positive-Definite Zonal Kernel Theorem on Spheres

Establishes **Schoenberg's theorem (1942)** characterizing continuous, orthogonally invariant,
positive semidefinite real-valued kernels
$K : \mathbb{S}^{n-1} \times \mathbb{S}^{n-1} \to \mathbb{R}$
on the Euclidean unit sphere $\mathbb{S}^{n-1} = \{x \in \mathbb{R}^n : \|x\| = 1\}$ for every
ambient dimension $n \ge 2$ (including the unit circle $n = 2$ and all higher spheres $n \ge 3$):
$K$ is jointly continuous, positive semidefinite, and $O(n)$-invariant if and only if
$$K(x, y) = \sum_{k=0}^\infty a_k\, P_k^{(n)}(\langle x, y \rangle)$$
for a summable sequence of nonnegative coefficients $a_k \ge 0$, where $P_k^{(n)}$ is the
normalized spherical Gegenbauer polynomial ($P_k^{(n)}(1) = 1$). The series converges uniformly on
$\mathbb{S}^{n-1} \times \mathbb{S}^{n-1}$ and satisfies $\sum_{k=0}^\infty a_k = K(x, x)$.

## Main declarations

* `InnerProductSpace.IsPosSemidefKernel`: positive semidefinite kernels on `Metric.sphere 0 1`
  (`_def`, `_iff_forall_fin`, `_iff`, `_iff_finset`, `.symm`, `.diag_nonneg`, `.zero`, `.add`,
  `.smul`, `isPosSemidefKernel_sphericalGegenbauerPoly`).
* `InnerProductSpace.IsOrthoInvariantKernel`: `O(n)`-invariant kernels (`_def`, `_iff`,
  `orthogonalGroupLinearIsometryEquiv`, `orthogonalGroupUnitSphereAct`,
  `isOrthoInvariantKernel_iff_orthogonalGroup`,
  `exists_continuousOn_profile_of_isOrthoInvariantKernel`).
* `InnerProductSpace.schoenberg_iff`, `InnerProductSpace.tendstoUniformly_schoenberg_sum`,
  `InnerProductSpace.tsum_schoenberg_coeff_eq_apply_self`: Schoenberg's theorem, uniform partial
  sum convergence, and diagonal trace identity.
* `InnerProductSpace.eval_one_jacobiPoly_spherical_pos`,
  `InnerProductSpace.sphericalGegenbauerPoly_eq_jacobiPoly_div`,
  `InnerProductSpace.sphericalGegenbauerPoly_two_eval_cos`: Jacobi and Chebyshev normalizations.
* `InnerProductSpace.isPosSemidefKernel_inner_fin_two`,
  `InnerProductSpace.isOrthoInvariantKernel_inner_fin_two`,
  `InnerProductSpace.inner_fin_two_eq_tsum_sphericalGegenbauerPoly`,
  `InnerProductSpace.not_isPosSemidefKernel_neg_inner`: unit-circle sharpness witnesses.

## References

* Fernando Mário de Oliveira Filho, Frank Vallentin, *On the integrality gap of the maximum-cut
  semidefinite programming relaxation in fixed dimension*, arXiv:1808.02346 (2018) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Polynomial ProbabilityTheory Set
  TauCeti TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### Section 1: Positive Semidefinite Spherical Kernels -/

section PosSemidefKernel

/-- A real-valued kernel `K` on the unit sphere of `EuclideanSpace ℝ (Fin n)` is positive
semidefinite if for every positive integer `m` (`0 < m`) and every `m`-tuple `x` of unit vectors,
the Gram matrix `(K (x i) (x j))_{i, j}` is positive semidefinite. -/
def IsPosSemidefKernel {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Prop :=
  ∀ (m : ℕ) (_ : 0 < m) (x : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
    (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef

/-- Definitional unfolding of `InnerProductSpace.IsPosSemidefKernel`. -/
theorem isPosSemidefKernel_def {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsPosSemidefKernel K ↔
      ∀ (m : ℕ) (_ : 0 < m) (x : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef := Iff.rfl

/-- Equivalence dropping the `0 < m` guard (since `m = 0` yields an empty `0 × 0` matrix). -/
theorem isPosSemidefKernel_iff_forall_fin {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsPosSemidefKernel K ↔
      ∀ (m : ℕ) (x : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef := by
  refine ⟨fun h m x ↦ ?_, fun h m _ x ↦ h m x⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact Fin.elim0 i, fun _ ↦ by simp⟩
  · exact h m hm x

/-- Symmetry of a positive semidefinite kernel on the unit sphere. -/
theorem IsPosSemidefKernel.symm {n : ℕ}
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK : IsPosSemidefKernel K) (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    K x y = K y x := by
  simpa using congrFun (congrFun (hK 2 (by omega) ![x, y]).1 1) 0

/-- Quadratic-form characterization of `InnerProductSpace.IsPosSemidefKernel`. -/
theorem isPosSemidefKernel_iff {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsPosSemidefKernel K ↔
      (∀ x y, K x y = K y x) ∧
      ∀ (m : ℕ) (x : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (c : Fin m → ℝ),
        0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * K (x i) (x j) := by
  have hdot (m : ℕ) (x : Fin m → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (c : Fin m → ℝ) :
      c ⬝ᵥ ((Matrix.of fun i j ↦ K (x i) (x j)) *ᵥ c) =
        ∑ i : Fin m, ∑ j : Fin m, c i * c j * K (x i) (x j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun h ↦ ⟨h.symm, fun m x c ↦ ?_⟩, fun ⟨hsymm, hquad⟩ m _ x ↦ ?_⟩
  · simpa [hdot] using ((isPosSemidefKernel_iff_forall_fin K).mp h m x).dotProduct_mulVec_nonneg c
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨by ext i j; simp [hsymm (x j) (x i)],
      fun c ↦ by simp only [star_trivial]; rw [hdot]; exact hquad m x c⟩

/-- Equivalence between `IsPosSemidefKernel` and nonnegativity of `Finset`-indexed quadratic
forms. -/
theorem isPosSemidefKernel_iff_finset {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsPosSemidefKernel K ↔
      (∀ x y, K x y = K y x) ∧
      ∀ {ι : Type} (s : Finset ι) (x : ι → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (c : ι → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * K (x i) (x j) := by
  rw [isPosSemidefKernel_iff]
  refine ⟨fun ⟨hsymm, hfin⟩ ↦ ⟨hsymm, fun {ι} s x c ↦ ?_⟩, fun ⟨hsymm, hset⟩ ↦
    ⟨hsymm, fun m x c ↦ by simpa using hset Finset.univ x c⟩⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hsum : ∑ i ∈ s, ∑ j ∈ s, c i * c j * K (x i) (x j) =
      ∑ a : Fin s.card, ∑ b : Fin s.card, c (e a) * c (e b) * K (x (e a)) (x (e b)) := by
    rw [← Finset.sum_coe_sort s, ← e.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_coe_sort s, ← e.sum_comp]
  rw [hsum]; exact hfin s.card (fun a ↦ x (e a)) (fun a ↦ c (e a))

/-- Diagonal nonnegativity `0 ≤ K x x` of a positive semidefinite kernel. -/
theorem IsPosSemidefKernel.diag_nonneg {n : ℕ}
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK : IsPosSemidefKernel K) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : 0 ≤ K x x := by
  simpa using ((isPosSemidefKernel_iff K).mp hK).2 1 (fun _ ↦ x) (fun _ ↦ 1)

/-- The zero kernel is positive semidefinite. -/
theorem IsPosSemidefKernel.zero (n : ℕ) :
    IsPosSemidefKernel (fun _ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (0 : ℝ)) :=
  (isPosSemidefKernel_iff _).mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Sum of two positive semidefinite kernels is positive semidefinite. -/
theorem IsPosSemidefKernel.add {n : ℕ}
    {K₁ K₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (h₁ : IsPosSemidefKernel K₁) (h₂ : IsPosSemidefKernel K₂) :
    IsPosSemidefKernel (fun x y ↦ K₁ x y + K₂ x y) := by
  rw [isPosSemidefKernel_iff] at h₁ h₂ ⊢
  refine ⟨fun x y ↦ by rw [h₁.1 x y, h₂.1 x y], fun m x c ↦ ?_⟩
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (h₁.2 m x c) (h₂.2 m x c)

/-- Nonnegative scalar multiple of a positive semidefinite kernel is positive semidefinite. -/
theorem IsPosSemidefKernel.smul {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK : IsPosSemidefKernel K) : IsPosSemidefKernel (fun x y ↦ a * K x y) := by
  rw [isPosSemidefKernel_iff] at hK ⊢
  refine ⟨fun x y ↦ by rw [hK.1 x y], fun m x c ↦ ?_⟩
  have hpull : ∑ i : Fin m, ∑ j : Fin m, c i * c j * (a * K (x i) (x j)) =
      a * ∑ i : Fin m, ∑ j : Fin m, c i * c j * K (x i) (x j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull]; exact mul_nonneg ha (hK.2 m x c)

/-- Every spherical Gegenbauer zonal kernel `(x, y) ↦ P_k^{(n)}(⟪x, y⟫)` is positive semidefinite
for `2 ≤ n`. -/
theorem isPosSemidefKernel_sphericalGegenbauerPoly {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    IsPosSemidefKernel fun x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
  rw [isPosSemidefKernel_iff]
  refine ⟨fun x y ↦ by rw [real_inner_comm], fun m x c ↦ ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simpa [hfin] using sum_sphericalGegenbauerPoly_nonneg (E := EuclideanSpace ℝ (Fin n))
    (by omega) k Finset.univ c (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))
    (fun i _ ↦ norm_eq_of_mem_sphere (x i))

end PosSemidefKernel

/-! ### Section 2: Orthogonally Invariant Kernels and Univariate Profiles -/

section OrthoInvariantKernel

/-- A real-valued kernel `K` on the unit sphere of `EuclideanSpace ℝ (Fin n)` is orthogonally
invariant if `K (U.unitSphereEquiv x) (U.unitSphereEquiv y) = K x y` for every linear isometry
equivalence `U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` and all `x, y`. -/
def IsOrthoInvariantKernel {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Prop :=
  ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
    K (U.unitSphereEquiv x) (U.unitSphereEquiv y) = K x y

/-- Definitional unfolding of `InnerProductSpace.IsOrthoInvariantKernel`. -/
theorem isOrthoInvariantKernel_def {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsOrthoInvariantKernel K ↔
      ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        K (U.unitSphereEquiv x) (U.unitSphereEquiv y) = K x y := Iff.rfl

/-- Equivalence characterization of `InnerProductSpace.IsOrthoInvariantKernel`. -/
theorem isOrthoInvariantKernel_iff {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsOrthoInvariantKernel K ↔
      ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        K (U.unitSphereEquiv x) (U.unitSphereEquiv y) = K x y := Iff.rfl

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` induced by an orthogonal matrix
`g ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
def orthogonalGroupLinearIsometryEquiv {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (g.val *ᵥ v.ofLp)
  invFun v := WithLp.toLp 2 ((g⁻¹).val *ᵥ v.ofLp)
  left_inv v := WithLp.ofLp_injective (p := 2) (by
    change (g⁻¹).val *ᵥ (g.val *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, show (g⁻¹).val * g.val =
        1 from congrArg Subtype.val (inv_mul_cancel g),
      Matrix.one_mulVec])
  right_inv v := WithLp.ofLp_injective (p := 2) (by
    change g.val *ᵥ ((g⁻¹).val *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, show g.val * (g⁻¹).val =
        1 from congrArg Subtype.val (mul_inv_cancel g),
      Matrix.one_mulVec])
  map_add' u v := WithLp.ofLp_injective (p := 2) (Matrix.mulVec_add g.val u.ofLp v.ofLp)
  map_smul' r v := WithLp.ofLp_injective (p := 2) (Matrix.mulVec_smul g.val r v.ofLp)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    change dotProduct (g.val *ᵥ v.ofLp) (g.val *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp
    have hgt : g.valᵀ * g.val = 1 := by
      have h : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
      change star g.val * g.val = 1 at h
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hgt, Matrix.one_mulVec]

/-- Action of `g ∈ Matrix.orthogonalGroup (Fin n) ℝ` on the unit sphere of
`EuclideanSpace ℝ (Fin n)`. -/
def orthogonalGroupUnitSphereAct {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (orthogonalGroupLinearIsometryEquiv g).unitSphereEquiv x

/-- Evaluation of `orthogonalGroupLinearIsometryEquiv g` at `v`. -/
@[simp] theorem orthogonalGroupLinearIsometryEquiv_apply {n : ℕ}
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalGroupLinearIsometryEquiv g v = WithLp.toLp 2 (g.val *ᵥ v.ofLp) := rfl

/-- Evaluation of `(orthogonalGroupLinearIsometryEquiv g).symm` at `v`. -/
@[simp] theorem orthogonalGroupLinearIsometryEquiv_symm_apply {n : ℕ}
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (orthogonalGroupLinearIsometryEquiv g).symm v = WithLp.toLp 2 ((g⁻¹).val *ᵥ v.ofLp) := rfl

/-- Coercion to `EuclideanSpace ℝ (Fin n)` of `orthogonalGroupUnitSphereAct g x`. -/
@[simp] theorem coe_orthogonalGroupUnitSphereAct {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (orthogonalGroupUnitSphereAct g x : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (g.val *ᵥ x.val.ofLp) := by
  rw [orthogonalGroupUnitSphereAct, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    orthogonalGroupLinearIsometryEquiv_apply]

/-- Orthogonal invariance on the unit sphere is equivalent to invariance under
`Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem isOrthoInvariantKernel_iff_orthogonalGroup {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsOrthoInvariantKernel K ↔
      ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ)
        (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        K (orthogonalGroupUnitSphereAct g x) (orthogonalGroupUnitSphereAct g y) = K x y := by
  refine ⟨fun h g x y ↦ h (orthogonalGroupLinearIsometryEquiv g) x y, fun h U x y ↦ ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (U (EuclideanSpace.single j 1)).ofLp i
  have hMx (v : EuclideanSpace ℝ (Fin n)) : M *ᵥ v.ofLp = (U v).ofLp := by
    have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
      ext i; simp [Pi.single_apply]
    ext i
    have hrhs : (U v).ofLp i = ∑ j : Fin n, v j * (U (EuclideanSpace.single j 1)).ofLp i := by
      conv_lhs => rw [hv, map_sum]; simp
    rw [hrhs]; simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hMM : M * Mᵀ = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hc (r j : Fin n) : (U (EuclideanSpace.single j 1)).ofLp r =
        ⟪EuclideanSpace.single j 1, U.symm (EuclideanSpace.single r 1)⟫ := by
      rw [← U.inner_map_map _ (U.symm _), U.apply_symm_apply, EuclideanSpace.inner_single_right]
      simp
    simp_rw [hc i, hc k]
    have hp := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner
      (U.symm (EuclideanSpace.single i 1)) (U.symm (EuclideanSpace.single k 1))
    simp only [EuclideanSpace.basisFun_apply] at hp
    have hsum : ∑ j : Fin n, ⟪EuclideanSpace.single j 1, U.symm (EuclideanSpace.single i 1)⟫ *
        ⟪EuclideanSpace.single j 1, U.symm (EuclideanSpace.single k 1)⟫ =
      ∑ j : Fin n, ⟪U.symm (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ *
        ⟪EuclideanSpace.single j 1, U.symm (EuclideanSpace.single k 1)⟫ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
    rw [hsum, hp, U.symm.inner_map_map, EuclideanSpace.inner_single_left]; simp
  have hg_mem : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; exact hMM
  let g : Matrix.orthogonalGroup (Fin n) ℝ := ⟨M, hg_mem⟩
  have hact (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      orthogonalGroupUnitSphereAct g z = U.unitSphereEquiv z := by
    apply Subtype.ext
    rw [orthogonalGroupUnitSphereAct, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    exact WithLp.ofLp_injective (p := 2) (hMx z.val)
  rw [← hact x, ← hact y]
  exact h g x y

/-- **Univariate profile characterization**: for `2 ≤ n`, every jointly continuous, orthogonally
invariant kernel `K` on the unit sphere factors as `K x y = φ ⟪x, y⟫` for a function `φ : ℝ → ℝ`
continuous on `[-1, 1]`. -/
theorem exists_continuousOn_profile_of_isOrthoInvariantKernel {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K))
    (hK_inv : IsOrthoInvariantKernel K) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (-1) 1) ∧
      ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K x y = φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := (by simp [e₀]); have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let clamp (t : ℝ) : ℝ := max (-1 : ℝ) (min 1 t)
  have hclamp_mem (t : ℝ) : clamp t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : clamp t = t := by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hγ_norm (t : ℝ) : ‖clamp t • e₀ + Real.sqrt (1 - clamp t ^ 2) • e₁‖ = 1 := by
    have h1t : 0 ≤ 1 - clamp t ^ 2 := by have hc := hclamp_mem t; nlinarith [hc.1, hc.2]
    have hsq : ‖clamp t • e₀ + Real.sqrt (1 - clamp t ^ 2) • e₁‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₀₁,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt h1t]; ring
    nlinarith [norm_nonneg (clamp t • e₀ + Real.sqrt (1 - clamp t ^ 2) • e₁)]
  let γ (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨clamp t • e₀ + Real.sqrt (1 - clamp t ^ 2) • e₁, mem_sphere_zero_iff_norm.mpr (hγ_norm t)⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩
  let φ (t : ℝ) : ℝ := K x₀ (γ t)
  refine ⟨φ, (hK_cont.comp (continuous_const.prodMk hγ_cont)).continuousOn, fun x y ↦ ?_⟩
  set t : ℝ := ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
    simpa [t, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] using abs_real_inner_le_norm x.val
        y.val
  let U₁ := (ℝ ∙ (x.val - e₀))ᗮ.reflection
  have hU₁x : U₁.unitSphereEquiv x = x₀ := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    exact Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans he₀.symm)
  let y' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := U₁.unitSphereEquiv y
  have hy'_inner : ⟪e₀, y'.val⟫ = t := by
    have hx₀ : (x₀ : EuclideanSpace ℝ (Fin n)) = e₀ := rfl
    rw [← hx₀, ← hU₁x, LinearIsometryEquiv.coe_unitSphereEquiv_apply]; dsimp only [y']
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; exact U₁.inner_map_map x.val y.val
  let z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := γ t
  have hz_inner : ⟪e₀, z.val⟫ = t := by
    change ⟪e₀, clamp t • e₀ + Real.sqrt (1 - clamp t ^ 2) • e₁⟫ = t
    rw [hclamp_eq ht_mem, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, he₀₁]; ring
  set u' : EuclideanSpace ℝ (Fin n) := y'.val - t • e₀
  set v' : EuclideanSpace ℝ (Fin n) := z.val - t • e₀
  have horth_u : ⟪u', e₀⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀,
      one_pow, mul_one, real_inner_comm, hy'_inner, sub_self]
  have horth_v : ⟪v', e₀⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀,
      one_pow, mul_one, real_inner_comm, hz_inner, sub_self]
  have hnorm_uv : ‖u'‖ = ‖v'‖ := by
    have hsq (w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hw : ⟪e₀, w.val⟫ = t) :
        ‖w.val - t • e₀‖ ^ 2 = 1 - t ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere w, one_pow, inner_smul_right, real_inner_comm,
        hw, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]; ring
    nlinarith [norm_nonneg u', norm_nonneg v', hsq y' hy'_inner, hsq z hz_inner]
  let U₂ := (ℝ ∙ (u' - v'))ᗮ.reflection
  have hU₂e₀ : U₂ e₀ = e₀ := Submodule.reflection_mem_subspace_eq_self <|
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [inner_sub_left, horth_u, horth_v, sub_self])
  have hU₂y' : U₂ y'.val = z.val := by
    rw [show y'.val = t • e₀ + u' by dsimp only [u']; abel, map_add, map_smul, hU₂e₀,
      Submodule.reflection_sub hnorm_uv]; dsimp only [v']; abel
  calc K x y = K (U₁.unitSphereEquiv x) (U₁.unitSphereEquiv y) := (hK_inv U₁ x y).symm
    _ = K x₀ y' := by rw [hU₁x]
    _ = K (U₂.unitSphereEquiv x₀) (U₂.unitSphereEquiv y') := (hK_inv U₂ x₀ y').symm
    _ = K x₀ z := by
        rw [show U₂.unitSphereEquiv x₀ = x₀ from
              Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply U₂ x₀ ▸ hU₂e₀),
            show U₂.unitSphereEquiv y' = z from
              Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply U₂ y' ▸ hU₂y')]
    _ = φ t := rfl

end OrthoInvariantKernel

/-! ### Section 3: Integral Operator Eigenvalues, Riemann Sums, and Parseval Positivity -/

section SchoenbergProofHelpers

private lemma inner_sphere_mem_Icc {n : ℕ} (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp <| by
    simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] using abs_real_inner_le_norm x.val
        y.val

private lemma abs_eval_sphericalGegenbauerPoly_le_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.sphericalGegenbauerPoly ℝ n k).eval t| ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT,
      ← Real.cos_arccos (x := t) ht.1 ht.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  · have hnc : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    set lam : ℝ := ((n : ℝ) - 2) / 2
    have hlam : 0 < lam := by dsimp only [lam]; linarith
    have hc_pos : 0 < (Polynomial.gegenbauerPoly ℝ lam k).eval 1 :=
      Polynomial.eval_one_gegenbauerPoly_pos hlam k
    rw [Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ (by omega) k,
      Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hc_pos,
      inv_mul_le_iff₀ hc_pos, mul_one]
    exact Polynomial.abs_gegenbauerPoly_eval_le_eval_one hlam k ht

private lemma norm_schoenberg_term_le {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖a * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
      ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫‖ ≤ a := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha
    (abs_eval_sphericalGegenbauerPoly_le_one hn k (inner_sphere_mem_Icc x y))

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable (max M 0)
    (ae_of_all _ fun x ↦ (hM x (Set.mem_univ _)).trans (le_max_left _ _))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x : α, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x : α, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : α, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hpt (x : α) : (∑ i ∈ insert a s, f i x) = f a x + ∑ i ∈ s, f i x := Finset.sum_insert ha
    have hadd : Integrable (fun x : α ↦ f a x + ∑ i ∈ s, f i x) μ :=
      (hf a (Finset.mem_insert_self a s)).add ih1
    refine ⟨by simpa only [hpt] using hadd, ?_⟩
    simp_rw [hpt, Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) ih1, ih2]

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_integral_of_continuous_compact {X α : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X] [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : X × α → ℝ} (hF : Continuous F) : Continuous fun x : X ↦ ∫ a : α, F (x, a) ∂μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact MeasureTheory.continuous_of_dominated
    (fun x ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun a ↦ (hM (x, a) (Set.mem_univ _)).trans (le_max_left _ _))
    (integrable_const (max M 0))
    (ae_of_all _ fun a ↦ hF.comp (continuous_id.prodMk continuous_const))

private lemma l2_inner_continuousMap {n : ℕ}
    (h₁ h₂ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℝ h₁,
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℝ h₂⟫ =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h₁ x * h₂ x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [L2.inner_def]
  have e₁ : ∀ᵐ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℝ h₁) u = h₁ u :=
    h₁.coeFn_toLp (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
  have e₂ : ∀ᵐ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℝ h₂) u = h₂ u :=
    h₂.coeFn_toLp (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
  refine integral_congr_ae ?_
  filter_upwards [e₁, e₂] with u hu₁ hu₂
  rw [hu₁, hu₂, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private lemma finrank_harmonicSubmodule_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [finrank_harmonicSubmodule_fin_two k]; split_ifs <;> omega
  · have hpos : (0 : ℝ) < (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) := by
      rw [finrank_harmonicSubmodule_fin (by omega) k]
      have hnc : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      have hnum : 0 < 2 * (k : ℝ) + (n : ℝ) - 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : 0 < (n : ℝ) - 2 := by linarith
      have hgeg := Polynomial.eval_one_gegenbauerPoly_pos
        (show (0 : ℝ) < ((n : ℝ) - 2) / 2 by linarith) k
      positivity
    exact Nat.cast_pos.mp hpos

private lemma exists_funkHecke_eigenvalue {n : ℕ} (hn : 2 ≤ n) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 1)) (k : ℕ) :
    ∃ lam : ℝ, ∀ (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(ξ : EuclideanSpace ℝ (Fin n)), (η : EuclideanSpace ℝ (Fin n))⟫ *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) η
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      lam * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact ⟨(Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        φ (Real.cos θ) * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ),
      fun ξ Y ↦ integral_uniformSphereMeasure_funkHecke_fin_two ξ hφ Y⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨(sphereSurfaceArea (m + 1))⁻¹ * funkHeckeEigenvalueGeneral m k φ, fun ξ Y ↦ ?_⟩
    have h := integral_toSphere_funkHecke_of_continuousOn (by omega : 2 ≤ m) ξ hφ Y
    rw [toSphere_eq_smul_uniformSphereMeasure (by omega : 1 ≤ m + 1), integral_smul_measure,
      ENNReal.toReal_ofReal (sphereSurfaceArea_pos (by omega : 1 ≤ m + 1)).le, smul_eq_mul] at h
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (sphereSurfaceArea_pos (by omega : 1 ≤ m + 1)).ne', h]

private lemma double_integral_nonneg_of_isPosSemidefKernel {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_psd : IsPosSemidefKernel K)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    0 ≤ ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K x y * f x * f y
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let F : S × S → ℝ := fun p ↦ K p.1 p.2 * f p.1 * f p.2
  have hF_cont : Continuous F :=
    (hK_cont.mul (f.continuous.comp continuous_fst)).mul (f.continuous.comp continuous_snd)
  have hF_unif : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF_cont
  suffices hε : ∀ ε > 0, -ε ≤ ∫ x : S, ∫ y : S, F (x, y) ∂σ ∂σ by
    by_contra hlt; push Not at hlt
    linarith [hε ((-∫ x : S, ∫ y : S, F (x, y) ∂σ ∂σ) / 2) (by linarith)]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hF_unif ε hε
  set ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  obtain ⟨C, hC_cov⟩ := Metric.exists_finset_closedBall_sphere_cover (n := n)
    (S := (Set.univ : Set S)) hρ_pos
  let m : ℕ := C.card
  let e : Fin m ≃ C := C.equivFin.symm
  let x : Fin m → S := fun i ↦ (e i).val
  have hx_cov : ∀ u : S, ∃ i : Fin m, u ∈ Metric.closedBall (x i) ρ := fun u ↦ by
    obtain ⟨c, hcC, huc⟩ := Set.mem_iUnion₂.mp (hC_cov.2.1 (Set.mem_univ u))
    exact ⟨C.equivFin ⟨c, hcC⟩, by simpa [x, e] using huc⟩
  let A : Fin m → Set S := fun i ↦
    Metric.closedBall (x i) ρ \ ⋃ j ∈ Finset.univ.filter (· < i), Metric.closedBall (x j) ρ
  have hA_meas : ∀ i : Fin m, MeasurableSet (A i) := fun i ↦
    Metric.isClosed_closedBall.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (by omega)).symm
    rw [Set.disjoint_left]; intro u hui huj; refine huj.2 (Set.mem_biUnion ?_ hui.1); simp [hlt]
  have hA_union : (⋃ i : Fin m, A i) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i₀, hi₀⟩ := hx_cov u
    have hex : ∃ k, ∃ hk : k < m, u ∈ Metric.closedBall (x ⟨k, hk⟩) ρ := ⟨i₀.val, i₀.isLt, hi₀⟩
    obtain ⟨hk₀, hu₀⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hk₀⟩, hu₀, fun hu_prev ↦ ?_⟩
    obtain ⟨j, hj_mem, huj⟩ := Set.mem_iUnion₂.mp hu_prev
    exact Nat.find_min hex (Finset.mem_filter.mp hj_mem).2 ⟨j.isLt, huj⟩
  let w : Fin m → ℝ := fun i ↦ σ.real (A i)
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    have h : σ (⋃ i : Fin m, A i) = ∑' i : Fin m, σ (A i) :=
      measure_iUnion (fun i j hij ↦ hA_disj hij) hA_meas
    rw [hA_union, measure_univ, tsum_fintype] at h
    have h2 := congrArg ENNReal.toReal h
    simpa [w, Measure.real, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top σ (A i))] using h2.symm
  let Q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (w i * f (x i)) * (w j * f (x j)) * K (x i) (x j)
  have hQ_nn : 0 ≤ Q := ((isPosSemidefKernel_iff K).mp hK_psd).2 m x (fun i ↦ w i * f (x i))
  have hQ_eq : Q = ∑ i : Fin m, ∑ j : Fin m, w i * w j * F (x i, x j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; ring
  have hI_split : (∫ u : S, ∫ v : S, F (u, v) ∂σ ∂σ) =
      ∑ i : Fin m, ∑ j : Fin m, ∫ u in A i, ∫ v in A j, F (u, v) ∂σ ∂σ := by
    have h1 : (∫ u : S, ∫ v : S, F (u, v) ∂σ ∂σ) =
        ∑ i : Fin m, ∫ u in A i, ∫ v : S, F (u, v) ∂σ ∂σ := by
      rw [← setIntegral_univ, ← hA_union, integral_iUnion_fintype hA_meas hA_disj
        fun _ ↦ (integrable_of_continuous_compact
          (continuous_integral_of_continuous_compact hF_cont)).integrableOn]
    rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 (u : S) : (∫ v : S, F (u, v) ∂σ) = ∑ j : Fin m, ∫ v in A j, F (u, v) ∂σ := by
      have hu_cont : Continuous fun v : S ↦ F (u, v) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      rw [← setIntegral_univ, ← hA_union, integral_iUnion_fintype hA_meas hA_disj
        fun _ ↦ (integrable_of_continuous_compact hu_cont).integrableOn]
    simp_rw [h2]
    exact integral_finset_sum' (σ.restrict (A i)) Finset.univ fun j _ ↦
      (integrable_of_continuous_compact
        (continuous_integral_of_continuous_compact (μ := σ.restrict (A j)) hF_cont)).integrableOn
  have hQ_split : Q = ∑ i : Fin m, ∑ j : Fin m, ∫ _u in A i, ∫ _v in A j, F (x i, x j) ∂σ ∂σ := by
    rw [hQ_eq]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [setIntegral_const, smul_eq_mul, w]; ring
  have hdiff_le : |∫ u : S, ∫ v : S, F (u, v) ∂σ ∂σ - Q| ≤ ε := by
    rw [hI_split, hQ_split, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ i : Fin m,
        |∑ j : Fin m, ∫ u in A i, ∫ v in A j, F (u, v) ∂σ ∂σ -
          ∑ j : Fin m, ∫ _u in A i, ∫ _v in A j, F (x i, x j) ∂σ ∂σ| ≤
        ∑ j : Fin m, ε * (w i * w j) := fun i ↦ by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hu_int1 : IntegrableOn (fun u : S ↦ ∫ v in A j, F (u, v) ∂σ) (A i) σ :=
        (integrable_of_continuous_compact
          (continuous_integral_of_continuous_compact (μ := σ.restrict (A j)) hF_cont)).integrableOn
      have hu_int2 : IntegrableOn (fun _u : S ↦ ∫ _v in A j, F (x i, x j) ∂σ) (A i) σ :=
        integrableOn_const (hs := measure_ne_top _ _)
      rw [← integral_sub hu_int1 hu_int2]
      refine abs_integral_le_integral_abs.trans ?_
      have hbound : ∀ u ∈ A i,
          |∫ v in A j, F (u, v) ∂σ - ∫ _v in A j, F (x i, x j) ∂σ| ≤ ε * w j := fun u hu ↦ by
        have hv_int1 : IntegrableOn (fun v : S ↦ F (u, v)) (A j) σ :=
          (integrable_of_continuous_compact
            (hF_cont.comp (continuous_const.prodMk continuous_id))).integrableOn
        have hv_int2 : IntegrableOn (fun _v : S ↦ F (x i, x j)) (A j) σ :=
          integrableOn_const (hs := measure_ne_top _ _)
        rw [← integral_sub hv_int1 hv_int2]
        refine abs_integral_le_integral_abs.trans ?_
        have hpt : ∀ v ∈ A j, |F (u, v) - F (x i, x j)| ≤ ε := fun v hv ↦ by
          have hdist : dist (u, v) (x i, x j) < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hu.1) (by dsimp only [ρ]; linarith),
              lt_of_le_of_lt (Metric.mem_closedBall.mp hv.1) (by dsimp only [ρ]; linarith)⟩
          exact (hδ hdist).le
        have hmono := setIntegral_mono_on (hv_int1.sub hv_int2).norm
          (integrableOn_const (hs := measure_ne_top _ _) (C := ε)) (hA_meas j)
          (fun v hv ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hpt v hv)
        rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
        exact hmono
      have hmono2 := setIntegral_mono_on (hu_int1.sub hu_int2).norm
        (integrableOn_const (hs := measure_ne_top _ _) (C := ε * w j)) (hA_meas i)
        (fun u hu ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hbound u hu)
      simp only [setIntegral_const, smul_eq_mul, Measure.real, Pi.sub_apply] at hmono2
      simp only [setIntegral_const, smul_eq_mul, Measure.real]
      have hw_eq : (σ (A i)).toReal * (ε * w j) = ε * (w i * w j) := by
        dsimp only [w, Measure.real]; ring
      simpa only [Real.norm_eq_abs, hw_eq] using hmono2
    calc ∑ i : Fin m, |∑ j : Fin m, ∫ u in A i, ∫ v in A j, F (u, v) ∂σ ∂σ -
          ∑ j : Fin m, ∫ _u in A i, ∫ _v in A j, F (x i, x j) ∂σ ∂σ|
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ε * (w i * w j) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ε * ((∑ i : Fin m, w i) * (∑ j : Fin m, w j)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      _ = ε := by rw [hw_sum, mul_one, mul_one]
  linarith [(abs_le.mp hdiff_le).1]

private lemma eigenvalue_nonneg_of_isPosSemidefKernel {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_psd : IsPosSemidefKernel K) {k : ℕ} {lam : ℝ}
    (hlam : ∀ (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K ξ η * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) η
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      lam * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ) : 0 ≤ lam := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ξ₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let Y : sphericalHarmonicSubmodule (Fin n) k := zonalHarmonic k ξ₀
  have hY_norm_pos : 0 < ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y.val x * Y.val x
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    have h1 := inner_sphericalHarmonicEquivLp_eq_integral k Y Y
    rw [inner_sphericalHarmonicEquivLp_zonalHarmonic, zonalHarmonic_apply_self] at h1
    rw [← h1]; exact Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos_of_two_le hn k)
  have hdbl := double_integral_nonneg_of_isPosSemidefKernel hn hK_cont hK_psd Y.val
  have heq : (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K x y * Y.val x * Y.val y
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      lam * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y.val x * Y.val x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_const_mul lam]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K x y * Y.val x * Y.val y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
        Y.val x * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K x y * Y.val y
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [← integral_const_mul (Y.val x)]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    dsimp only; rw [hinner, hlam x Y]; ring
  rw [heq] at hdbl; exact nonneg_of_mul_nonneg_left hdbl hY_norm_pos

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sphericalGegenbauerPoly_inner {n : ℕ} (k : ℕ) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫ :=
  (Polynomial.sphericalGegenbauerPoly ℝ n k).continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))

private def sphereKernelDoubleIntegral {n : ℕ}
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : ℝ :=
  ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K x y * u x * v y
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

private lemma continuous_tsum_schoenberg {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hsumm : Summable a) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫ := by
  have hfreq : ∃ᶠ N in Filter.atTop,
      Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∑ k ∈ Finset.range N, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
          ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫ :=
    (Filter.Eventually.of_forall fun N ↦ continuous_finset_sum' (Finset.range N) fun k _ ↦
      continuous_const.mul (continuous_sphericalGegenbauerPoly_inner k)).frequently
  exact (tendstoUniformly_tsum_nat hsumm fun k (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
    norm_schoenberg_term_le hn (ha_nn k) k p.1 p.2).continuous hfreq

private lemma parseval_partial_sum_le_double_integral {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_psd : IsPosSemidefKernel K) {lam : ℕ → ℝ}
    (hlam : ∀ (k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K ξ η * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) η
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      lam k * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ)
    (N : ℕ) (f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ∑ k ∈ Finset.range N,
      ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin n) k)),
        lam k * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f y * ((sphericalHarmonicEquivLp k).symm
            (stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) k) j) :
            C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      sphereKernelDoubleIntegral K f f := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let b (k : ℕ) := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) k)
  let Yb (k : ℕ) (j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin n) k))) :
      C(S, ℝ) := (sphericalHarmonicEquivLp k).symm (b k j)
  have hYb_mem (k : ℕ) (j) : Yb k j ∈ sphericalHarmonicSubmodule (Fin n) k :=
    ((sphericalHarmonicEquivLp k).symm (b k j)).property
  have hYb_lp (k : ℕ) (j) : ContinuousMap.toLp 2 σ ℝ (Yb k j) = (b k j : Lp ℝ 2 σ) := by
    rw [← coe_sphericalHarmonicEquivLp_apply k ((sphericalHarmonicEquivLp k).symm (b k j)),
      congrArg Subtype.val ((sphericalHarmonicEquivLp k).apply_symm_apply (b k j))]
  let c (k : ℕ) (j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin n) k))) : ℝ :=
    ∫ y : S, f y * Yb k j y ∂σ
  have hprod_cont {u v : S → ℝ} (hu : Continuous u) (hv : Continuous v) :
      Continuous fun p : S × S ↦ K p.1 p.2 * u p.1 * v p.2 := by fun_prop
  have hslice_cont {u v : S → ℝ} (hu : Continuous u) (hv : Continuous v) (x : S) :
      Continuous fun y : S ↦ K x y * u x * v y := by fun_prop
  have hint_cont {u v : S → ℝ} (hu : Continuous u) (hv : Continuous v) :
      Continuous fun x : S ↦ ∫ y : S, K x y * u x * v y ∂σ :=
    continuous_integral_of_continuous_compact (hprod_cont hu hv)
  have hIdbl_symm {u v : S → ℝ} (hu : Continuous u) (hv : Continuous v) :
      sphereKernelDoubleIntegral K u v = sphereKernelDoubleIntegral K v u := by
    dsimp only [sphereKernelDoubleIntegral]
    rw [integral_integral_swap (integrable_of_continuous_compact (μ := σ.prod σ)
      (f := fun p : S × S ↦ K p.1 p.2 * u p.1 * v p.2) (hprod_cont hu hv))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only; rw [hK_psd.symm x y]; ring
  have hIdbl_sub_self {u v : S → ℝ} (hu : Continuous u) (hv : Continuous v) :
      sphereKernelDoubleIntegral K (fun x ↦ u x - v x) (fun x ↦ u x - v x) =
        sphereKernelDoubleIntegral K u u - 2 * sphereKernelDoubleIntegral K u v +
          sphereKernelDoubleIntegral K v v := by
    have hsubL {a b w : S → ℝ} (ha : Continuous a) (hb : Continuous b) (hw : Continuous w) :
        sphereKernelDoubleIntegral K (fun x ↦ a x - b x) w =
          sphereKernelDoubleIntegral K a w - sphereKernelDoubleIntegral K b w := by
      dsimp only [sphereKernelDoubleIntegral]
      have hinner (x : S) : (∫ y : S, K x y * (a x - b x) * w y ∂σ) =
          (∫ y : S, K x y * a x * w y ∂σ) - ∫ y : S, K x y * b x * w y ∂σ := by
        simp_rw [show ∀ y : S, K x y * (a x - b x) * w y = K x y * a x * w y - K x y * b x * w y
          from fun y ↦ by ring]
        exact integral_sub (integrable_of_continuous_compact (hslice_cont ha hw x))
          (integrable_of_continuous_compact (hslice_cont hb hw x))
      rw [integral_congr_ae (ae_of_all _ hinner)]
      exact integral_sub (integrable_of_continuous_compact (hint_cont ha hw))
        (integrable_of_continuous_compact (hint_cont hb hw))
    have hsubR {w a b : S → ℝ} (hw : Continuous w) (ha : Continuous a) (hb : Continuous b) :
        sphereKernelDoubleIntegral K w (fun x ↦ a x - b x) =
          sphereKernelDoubleIntegral K w a - sphereKernelDoubleIntegral K w b := by
      have hsym : sphereKernelDoubleIntegral K w (fun x ↦ a x - b x) =
          sphereKernelDoubleIntegral K (fun x ↦ a x - b x) w := hIdbl_symm hw (ha.sub hb)
      rw [hsym, hsubL ha hb hw, hIdbl_symm ha hw, hIdbl_symm hb hw]
    have hL : sphereKernelDoubleIntegral K (fun x ↦ u x - v x) (fun x ↦ u x - v x) =
        sphereKernelDoubleIntegral K u (fun x ↦ u x - v x) -
          sphereKernelDoubleIntegral K v (fun x ↦ u x - v x) := hsubL hu hv (hu.sub hv)
    rw [hL, hsubR hu hu hv, hsubR hv hu hv, hIdbl_symm hv hu]; ring
  have hIdbl_sum_right {ι : Type} (s : Finset ι) {u : S → ℝ} (hu : Continuous u)
      (v : ι → S → ℝ) (hv : ∀ i, Continuous (v i)) :
      sphereKernelDoubleIntegral K u (fun x ↦ ∑ i ∈ s, v i x) =
        ∑ i ∈ s, sphereKernelDoubleIntegral K u (v i) := by
    induction s using Finset.induction_on with
    | empty => dsimp only [sphereKernelDoubleIntegral]; simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [← ih]
      have hvs : Continuous (fun x ↦ ∑ i ∈ s, v i x) := continuous_finset_sum' s fun i _ ↦ hv i
      dsimp only [sphereKernelDoubleIntegral] at ih ⊢
      have hinner (x : S) : (∫ y : S, K x y * u x * (v a y + ∑ i ∈ s, v i y) ∂σ) =
          (∫ y : S, K x y * u x * v a y ∂σ) + ∫ y : S, K x y * u x * (∑ i ∈ s, v i y) ∂σ := by
        simp_rw [show ∀ y : S, K x y * u x * (v a y + ∑ i ∈ s, v i y) =
          K x y * u x * v a y + K x y * u x * (∑ i ∈ s, v i y) from fun y ↦ by ring]
        exact integral_add (integrable_of_continuous_compact (hslice_cont hu (hv a) x))
          (integrable_of_continuous_compact (hslice_cont hu hvs x))
      rw [integral_congr_ae (ae_of_all _ hinner)]
      exact integral_add (integrable_of_continuous_compact (hint_cont hu (hv a)))
        (integrable_of_continuous_compact (hint_cont hu hvs))
  have hIdbl_smul_right (r : ℝ) (u v : S → ℝ) :
      sphereKernelDoubleIntegral K u (fun x ↦ r * v x) = r * sphereKernelDoubleIntegral K u v := by
    dsimp only [sphereKernelDoubleIntegral]
    have h1 (x : S) :
        (∫ y : S, K x y * u x * (r * v y) ∂σ) = r * ∫ y : S, K x y * u x * v y ∂σ := by
      rw [← integral_const_mul r]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [← integral_const_mul r]; exact integral_congr_ae (ae_of_all _ h1)
  have hIdbl_right_Yb (u : S → ℝ) (k : ℕ) (j) :
      sphereKernelDoubleIntegral K u (Yb k j) = lam k * ∫ x : S, u x * Yb k j x ∂σ := by
    dsimp only [sphereKernelDoubleIntegral]
    have h1 (x : S) : (∫ y : S, K x y * u x * Yb k j y ∂σ) = lam k * (u x * Yb k j x) := by
      have h2 : (∫ y : S, K x y * u x * Yb k j y ∂σ) = u x * ∫ y : S, K x y * Yb k j y ∂σ := by
        rw [← integral_const_mul (u x)]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [h2, hlam k x ⟨Yb k j, hYb_mem k j⟩]; ring
    rw [← integral_const_mul (lam k)]; exact integral_congr_ae (ae_of_all _ h1)
  have hIdbl_Yb_same (k : ℕ) (j₁ j₂) :
      sphereKernelDoubleIntegral K (Yb k j₁) (Yb k j₂) = if j₁ = j₂ then lam k else 0 := by
    rw [hIdbl_right_Yb, ← l2_inner_continuousMap (Yb k j₁) (Yb k j₂), hYb_lp, hYb_lp]
    split_ifs with hjj
    · subst hjj; rw [real_inner_self_eq_norm_sq]
      change lam k * ‖(b k) j₁‖ ^ 2 = lam k; rw [(b k).orthonormal.1 j₁, one_pow, mul_one]
    · rw [← Submodule.coe_inner, (b k).orthonormal.2 hjj, mul_zero]
  have hIdbl_Yb_ne {k₁ k₂ : ℕ} (hkk : k₁ ≠ k₂) (j₁) (j₂) :
      sphereKernelDoubleIntegral K (Yb k₁ j₁) (Yb k₂ j₂) = 0 := by
    rw [hIdbl_right_Yb, ← l2_inner_continuousMap (Yb k₁ j₁) (Yb k₂ j₂), hYb_lp, hYb_lp]
    exact mul_eq_zero_of_right _
      (orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin n) hkk (b k₁ j₁) (b k₂ j₂))
  let h_N : C(S, ℝ) := ∑ k ∈ Finset.range N, ∑ j, c k j • Yb k j
  have hh_N_eq : (h_N : S → ℝ) = fun x ↦ ∑ k ∈ Finset.range N, ∑ j, c k j * Yb k j x := by
    ext x; simp [h_N]
  have hIdbl_double_sum {u : S → ℝ} (hu : Continuous u) :
      sphereKernelDoubleIntegral K u (fun x ↦ ∑ k ∈ Finset.range N, ∑ j, c k j * Yb k j x) =
        ∑ k ∈ Finset.range N, ∑ j, c k j * sphereKernelDoubleIntegral K u (Yb k j) := by
    rw [hIdbl_sum_right (Finset.range N) hu (fun k x ↦ ∑ j, c k j * Yb k j x)
      (fun k ↦ continuous_finset_sum' Finset.univ fun j _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hIdbl_sum_right Finset.univ hu (fun j x ↦ c k j * Yb k j x) (fun j ↦ by fun_prop)]
    exact Finset.sum_congr rfl fun j _ ↦ hIdbl_smul_right _ _ _
  have h_fh :
      sphereKernelDoubleIntegral K f h_N = ∑ k ∈ Finset.range N, ∑ j, lam k * c k j ^ 2 := by
    rw [hh_N_eq, hIdbl_double_sum f.continuous]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hIdbl_right_Yb]; dsimp only [c]; ring
  have h_hh : sphereKernelDoubleIntegral K h_N h_N =
      ∑ k ∈ Finset.range N, ∑ j, lam k * c k j ^ 2 := by
    conv_lhs => arg 3; rw [hh_N_eq]
    rw [hIdbl_double_sum h_N.continuous]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hIdbl_symm h_N.continuous (Yb k j).continuous, hh_N_eq,
      hIdbl_double_sum (Yb k j).continuous,
      Finset.sum_eq_single k (fun k' _ hkk' ↦ Finset.sum_eq_zero fun j' _ ↦ by
        rw [hIdbl_Yb_ne hkk'.symm, mul_zero]) (fun hnk ↦ (hnk hk).elim),
      Finset.sum_eq_single j (fun j' _ hjj' ↦ by simp [hIdbl_Yb_same, hjj'.symm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim), hIdbl_Yb_same]
    simp; ring
  have hfN_nonneg : 0 ≤ sphereKernelDoubleIntegral K (fun x ↦ f x - h_N x) (fun x ↦ f x - h_N x) :=
    double_integral_nonneg_of_isPosSemidefKernel hn hK_cont hK_psd (f - h_N)
  rw [hIdbl_sub_self f.continuous h_N.continuous, h_fh, h_hh] at hfN_nonneg
  linarith

private lemma gegenbauer_term_double_integral_eq {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) (k : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam) *
          (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
            ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) * f x * f y
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
    ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin n) k)),
      lam * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f y * ((sphericalHarmonicEquivLp k).symm
          (stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) k) j) :
          C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) k)
  let Yb (j) : C(S, ℝ) := (sphericalHarmonicEquivLp k).symm (b j)
  let P (x y : S) : ℝ := (((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam) *
    (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
      ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
  have hYb_cont (j) : Continuous fun y : S ↦ f y * Yb j y := f.continuous.mul (Yb j).continuous
  have hpt (x y : S) : P x y * f x * f y = lam * ∑ j, (f x * Yb j x) * (f y * Yb j y) := by
    have hz := zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn k x y
    rw [zonalHarmonic_apply_eq_sum_orthonormalBasis k b x y, real_inner_comm] at hz
    dsimp only [P]; rw [mul_comm (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ),
      mul_assoc lam, ← hz, mul_assoc lam, Finset.sum_mul, mul_assoc lam, Finset.sum_mul]
    exact congrArg (lam * ·) (Finset.sum_congr rfl fun j _ ↦ by dsimp only [Yb]; ring)
  change (∫ x : S, ∫ y : S, P x y * f x * f y ∂σ ∂σ) = ∑ j, lam * (∫ y : S, f y * Yb j y ∂σ) ^ 2
  clear_value b Yb P
  have hinner_x (x : S) : (∫ y : S, P x y * f x * f y ∂σ) =
      lam * ∑ j, (f x * Yb j x) * ∫ y : S, f y * Yb j y ∂σ := by
    rw [integral_congr_ae (ae_of_all _ (hpt x)), integral_const_mul lam,
      integral_finset_sum' (f := fun j (y : S) ↦ (f x * Yb j x) * (f y * Yb j y)) σ Finset.univ
        fun j _ ↦ integrable_of_continuous_compact (continuous_const.mul (hYb_cont j))]
    exact congrArg (lam * ·) (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)
  calc (∫ x : S, ∫ y : S, P x y * f x * f y ∂σ ∂σ)
    _ = ∫ x : S, lam * ∑ j, (f x * Yb j x) * ∫ y : S, f y * Yb j y ∂σ ∂σ :=
        integral_congr_ae (ae_of_all _ hinner_x)
    _ = lam * ∑ j, ∫ x : S, (f x * Yb j x) * ∫ y : S, f y * Yb j y ∂σ ∂σ :=
        (integral_const_mul lam _).trans (congrArg (lam * ·)
          (integral_finset_sum' (f := fun j (x : S) ↦ (f x * Yb j x) * ∫ y : S, f y * Yb j y ∂σ)
            σ Finset.univ fun j _ ↦
              integrable_of_continuous_compact ((hYb_cont j).mul continuous_const)))
    _ = ∑ j, lam * (∫ y : S, f y * Yb j y ∂σ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_mul_const]; ring

private lemma gegenbauer_partial_sum_double_integral_eq {n : ℕ} (hn : 2 ≤ n)
    (lam : ℕ → ℝ) (N : ℕ) (f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∑ k ∈ Finset.range N,
          ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k) *
            (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
              ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) * f x * f y
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
    ∑ k ∈ Finset.range N,
      ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin n) k)),
        lam k * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f y * ((sphericalHarmonicEquivLp k).symm
            (stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) k) j) :
            C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) y
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let P_term (k : ℕ) (x y : S) : ℝ := ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) *
    lam k) * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
    ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
  have hPf_cont (k : ℕ) : Continuous fun p : S × S ↦ P_term k p.1 p.2 * f p.1 * f p.2 :=
    ((continuous_const.mul (continuous_sphericalGegenbauerPoly_inner k)).mul
      (f.continuous.comp continuous_fst)).mul (f.continuous.comp continuous_snd)
  have hinner_sum (x : S) : (∫ y : S, (∑ k ∈ Finset.range N, P_term k x y) * f x * f y ∂σ) =
      ∑ k ∈ Finset.range N, ∫ y : S, P_term k x y * f x * f y ∂σ := by
    rw [integral_congr_ae (ae_of_all _ fun y : S ↦ show
      (∑ k ∈ Finset.range N, P_term k x y) * f x * f y =
        ∑ k ∈ Finset.range N, P_term k x y * f x * f y by simp_rw [Finset.sum_mul])]
    exact integral_finset_sum' σ (Finset.range N) fun k _ ↦
      integrable_of_continuous_compact ((hPf_cont k).comp (continuous_const.prodMk continuous_id))
  calc (∫ x : S, ∫ y : S, (∑ k ∈ Finset.range N, P_term k x y) * f x * f y ∂σ ∂σ)
    _ = ∫ x : S, ∑ k ∈ Finset.range N, ∫ y : S, P_term k x y * f x * f y ∂σ ∂σ :=
        integral_congr_ae (ae_of_all _ hinner_sum)
    _ = ∑ k ∈ Finset.range N, ∫ x : S, ∫ y : S, P_term k x y * f x * f y ∂σ ∂σ :=
        integral_finset_sum' σ (Finset.range N) fun k _ ↦ integrable_of_continuous_compact
          (continuous_integral_of_continuous_compact (μ := σ) (hPf_cont k))
    _ = _ := Finset.sum_congr rfl fun k _ ↦ gegenbauer_term_double_integral_eq hn (lam k) k f

private lemma remainder_double_integral_nonneg {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_psd : IsPosSemidefKernel K) {lam : ℕ → ℝ}
    (hlam : ∀ (k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K ξ η * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) η
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      lam k * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ)
    (N : ℕ) (f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    0 ≤ ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (K x y - ∑ k ∈ Finset.range N,
          ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k) *
            (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
              ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) * f x * f y
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let P_sum (x y : S) : ℝ := ∑ k ∈ Finset.range N,
    ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k) *
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
  have hPf_cont : Continuous fun p : S × S ↦ P_sum p.1 p.2 * f p.1 * f p.2 :=
    ((continuous_finset_sum' (Finset.range N) fun k _ ↦
      continuous_const.mul (continuous_sphericalGegenbauerPoly_inner k)).mul
        (f.continuous.comp continuous_fst)).mul (f.continuous.comp continuous_snd)
  have hKf_cont : Continuous fun p : S × S ↦ K p.1 p.2 * f p.1 * f p.2 :=
    (hK_cont.mul (f.continuous.comp continuous_fst)).mul (f.continuous.comp continuous_snd)
  have hP_int := gegenbauer_partial_sum_double_integral_eq hn lam N f
  change (∫ x : S, ∫ y : S, P_sum x y * f x * f y ∂σ ∂σ) = _ at hP_int
  change 0 ≤ ∫ x : S, ∫ y : S, (K x y - P_sum x y) * f x * f y ∂σ ∂σ
  clear_value P_sum
  have hsub_int : (∫ x : S, ∫ y : S, (K x y - P_sum x y) * f x * f y ∂σ ∂σ) =
      sphereKernelDoubleIntegral K f f - ∫ x : S, ∫ y : S, P_sum x y * f x * f y ∂σ ∂σ := by
    dsimp only [sphereKernelDoubleIntegral]
    have hinner (x : S) : (∫ y : S, (K x y - P_sum x y) * f x * f y ∂σ) =
        (∫ y : S, K x y * f x * f y ∂σ) - ∫ y : S, P_sum x y * f x * f y ∂σ :=
      (integral_congr_ae (ae_of_all _ fun y : S ↦ by ring)).trans (integral_sub
        (integrable_of_continuous_compact (hKf_cont.comp (continuous_const.prodMk continuous_id)))
        (integrable_of_continuous_compact (hPf_cont.comp (continuous_const.prodMk continuous_id))))
    exact (integral_congr_ae (ae_of_all _ hinner)).trans (integral_sub
      (integrable_of_continuous_compact
        (continuous_integral_of_continuous_compact (μ := σ) hKf_cont))
      (integrable_of_continuous_compact
        (continuous_integral_of_continuous_compact (μ := σ) hPf_cont)))
  rw [hsub_int, hP_int]
  exact sub_nonneg.mpr (parseval_partial_sum_le_double_integral hn hK_cont hK_psd hlam N f)

private lemma partial_sum_le_apply_self {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_psd : IsPosSemidefKernel K) {lam : ℕ → ℝ}
    (hlam : ∀ (k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K ξ η * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) η
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      lam k * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ)
    (N : ℕ) (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ k ∈ Finset.range N, (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k ≤
      K x₀ x₀ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let R : S × S → ℝ := fun p ↦ K p.1 p.2 - ∑ k ∈ Finset.range N,
    ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k) *
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫
  have hR_diag : R (x₀, x₀) = K x₀ x₀ - ∑ k ∈ Finset.range N,
      (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k := by
    dsimp only [R]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow,
        eval_one_sphericalGegenbauerPoly ℝ hn k, mul_one]
  suffices h0 : 0 ≤ R (x₀, x₀) from sub_nonneg.mp (hR_diag ▸ h0)
  by_contra hlt; push Not at hlt
  set η : ℝ := -R (x₀, x₀)
  have hη : 0 < η := neg_pos.mpr hlt
  have hR_cont : Continuous R := hK_cont.sub (continuous_finset_sum' (Finset.range N) fun k _ ↦
    continuous_const.mul (continuous_sphericalGegenbauerPoly_inner k))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hR_cont.continuousAt (η / 2) (half_pos hη)
  let ψ : C(S, ℝ) := ⟨fun x : S ↦ max 0 (r - dist x x₀),
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hψ_nn : ∀ x : S, 0 ≤ ψ x := fun x ↦ le_max_left _ _
  have hψ_int_pos : 0 < ∫ x : S, ψ x ∂σ := by
    rw [integral_pos_iff_support_of_nonneg hψ_nn (integrable_of_continuous_compact ψ.continuous)]
    exact ((Measure.mem_support_iff_forall x₀).mp
      (by rw [support_uniformSphereMeasure]; exact Set.mem_univ x₀) (Metric.ball x₀ r)
      (Metric.ball_mem_nhds x₀ hr_pos)).trans_le (measure_mono fun x hx ↦
        Function.mem_support.mpr (lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hx))).ne')
  have hpt_le : ∀ x y : S, R (x, y) * ψ x * ψ y ≤ (-η / 2) * ψ x * ψ y := fun x y ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · by_cases hy : y ∈ Metric.ball x₀ r
      · have hdist : dist (x, y) (x₀, x₀) < r := by
          rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hx, Metric.mem_ball.mp hy⟩
        have hRxy : R (x, y) ≤ -η / 2 := by have h1 := (abs_lt.mp (hr hdist)).2; linarith
        nlinarith [mul_nonneg (hψ_nn x) (hψ_nn y)]
      · simp [ψ, max_eq_left (sub_nonpos.mpr (not_lt.mp (Metric.mem_ball.not.mp hy)))]
    · simp [ψ, max_eq_left (sub_nonpos.mpr (not_lt.mp (Metric.mem_ball.not.mp hx)))]
  have hF1_cont : Continuous fun p : S × S ↦ R p * ψ p.1 * ψ p.2 := by fun_prop
  have hF2_cont : Continuous fun p : S × S ↦ (-η / 2) * ψ p.1 * ψ p.2 := by fun_prop
  have h2 : (∫ x : S, ∫ y : S, R (x, y) * ψ x * ψ y ∂σ ∂σ) ≤
      ∫ x : S, ∫ y : S, (-η / 2) * ψ x * ψ y ∂σ ∂σ :=
    integral_mono
      (integrable_of_continuous_compact (continuous_integral_of_continuous_compact hF1_cont))
      (integrable_of_continuous_compact (continuous_integral_of_continuous_compact hF2_cont))
      fun x ↦ integral_mono (integrable_of_continuous_compact (by fun_prop))
        (integrable_of_continuous_compact (by fun_prop)) (hpt_le x)
  have h3 : (∫ x : S, ∫ y : S, (-η / 2) * ψ x * ψ y ∂σ ∂σ) = (-η / 2) * (∫ x : S, ψ x ∂σ) ^ 2 := by
    rw [integral_congr_ae (ae_of_all _ fun x : S ↦ integral_const_mul ((-η / 2) * ψ x) _),
      integral_mul_const, integral_const_mul (-η / 2)]; ring
  have hneg : (-η / 2) * (∫ x : S, ψ x ∂σ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hψ_int_pos)
  linarith [remainder_double_integral_nonneg hn hK_cont hK_psd hlam N ψ]

private lemma schoenberg_series_eq_kernel {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) {lam : ℕ → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k)
    (hlam : ∀ (k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K ξ η * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) η
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      lam k * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ξ)
    (hsumm : Summable fun k ↦ (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∑' k, ((Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k) *
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) = K x y := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let a : ℕ → ℝ := fun k ↦ (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hlam_nn k)
  let term (k : ℕ) (p : S × S) : ℝ := a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
    ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫
  have hterm_cont (k : ℕ) : Continuous (term k) :=
    continuous_const.mul (continuous_sphericalGegenbauerPoly_inner k)
  have hunif := tendstoUniformly_tsum_nat hsumm
    (fun k (p : S × S) ↦ norm_schoenberg_term_le hn (ha_nn k) k p.1 p.2)
  have hS_cont : Continuous (fun p : S × S ↦ ∑' k, term k p) :=
    continuous_tsum_schoenberg hn ha_nn hsumm
  let dC : C(S, ℝ) := ⟨fun z : S ↦ (∑' k, term k (x, z)) - K x z,
    (hS_cont.comp (continuous_const.prodMk continuous_id)).sub
      (hK_cont.comp (continuous_const.prodMk continuous_id))⟩
  have hd_orth : ∀ (k : ℕ) (Y : sphericalHarmonicSubmodule (Fin n) k),
      ∫ z : S, dC z * (Y : C(S, ℝ)) z ∂σ = 0 := fun k Y ↦ by
    have hunif_x : TendstoUniformly
        (fun N (z : S) ↦ (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z)
        (fun z : S ↦ (∑' k', term k' (x, z)) * Y.val z) atTop := by
      obtain ⟨MY, hMY⟩ := isCompact_univ.exists_bound_of_continuousOn Y.val.continuous.continuousOn
      have hMY0 : 0 < max MY 0 + 1 := by positivity
      rw [Metric.tendstoUniformly_iff] at hunif ⊢; intro ε hε
      filter_upwards [hunif (ε / (max MY 0 + 1)) (div_pos hε hMY0)] with N hN z
      rw [Real.dist_eq, ← sub_mul, abs_mul]
      have h1 : |(∑' k', term k' (x, z)) - ∑ k' ∈ Finset.range N, term k' (x, z)| <
          ε / (max MY 0 + 1) := by simpa [Real.dist_eq] using hN (x, z)
      have h2 : |Y.val z| ≤ max MY 0 + 1 :=
        ((hMY z (Set.mem_univ _)).trans (le_max_left _ _)).trans (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2
        (abs_nonneg ((∑' k', term k' (x, z)) - ∑ k' ∈ Finset.range N, term k' (x, z)))
      have h4 := mul_lt_mul_of_pos_right h1 hMY0
      rw [div_mul_cancel₀ ε hMY0.ne'] at h4; exact h3.trans_lt h4
    have hprod_lim_cont : Continuous fun z : S ↦ (∑' k', term k' (x, z)) * Y.val z :=
      (hS_cont.comp (continuous_const.prodMk continuous_id)).mul Y.val.continuous
    have htend_int : Tendsto
        (fun N ↦ ∫ z : S, (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z ∂σ)
        atTop (𝓝 (∫ z : S, (∑' k', term k' (x, z)) * Y.val z ∂σ)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      rw [Metric.tendstoUniformly_iff] at hunif_x
      filter_upwards [hunif_x (ε / 2) (half_pos hε)] with N hN
      have hsum_cont : Continuous fun z : S ↦
          (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z :=
        (continuous_finset_sum' (Finset.range N) fun k' _ ↦ by fun_prop).mul Y.val.continuous
      rw [Real.dist_eq, ← integral_sub (integrable_of_continuous_compact hsum_cont)
        (integrable_of_continuous_compact hprod_lim_cont)]
      refine abs_integral_le_integral_abs.trans_lt ?_
      have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const (μ := σ) (ε / 2)) (ae_of_all _ fun z ↦ by
          have hz := hN z; rw [Real.dist_eq, abs_sub_comm] at hz; exact hz.le)
      have hconst : (∫ _z : S, (ε / 2) ∂σ) = ε / 2 := by simp [σ]
      rw [hconst] at hmono; exact hmono.trans_lt (half_lt_self hε)
    have hpartial (N : ℕ) (hNk : k < N) :
        (∫ z : S, (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z ∂σ) =
          ∫ z : S, K x z * Y.val z ∂σ := by
      have hsum_int : (∫ z : S, (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z ∂σ) =
          ∑ k' ∈ Finset.range N, ∫ z : S, term k' (x, z) * Y.val z ∂σ := by
        have hpt (z : S) : (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z =
            ∑ k' ∈ Finset.range N, term k' (x, z) * Y.val z := Finset.sum_mul _ _ _
        simp_rw [hpt]
        exact integral_finset_sum' σ (Finset.range N)
          (f := fun k' (z : S) ↦ term k' (x, z) * Y.val z) fun k' _ ↦
          integrable_of_continuous_compact (by fun_prop)
      have hterm_int (k' : ℕ) :
          (∫ z : S, term k' (x, z) * Y.val z ∂σ) =
            if k' = k then ∫ z : S, K x z * Y.val z ∂σ else 0 := by
        have hrew : (fun z : S ↦ term k' (x, z) * Y.val z) =
            fun z : S ↦ lam k' * ((zonalHarmonic k' x : C(S, ℝ)) z * Y.val z) := by
          ext z; dsimp only [term, a]
          have hz := zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn k' x z
          rw [hz, real_inner_comm (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))]
          ring
        rw [hrew, integral_const_mul (lam k')]
        split_ifs with hkk'
        · subst hkk'; rw [integral_zonalHarmonic_mul k' x Y, hlam k' x Y]
        · have horth := orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin n) hkk'
            (sphericalHarmonicEquivLp k' (zonalHarmonic k' x)) (sphericalHarmonicEquivLp k Y)
          change ⟪(sphericalHarmonicEquivLp k' (zonalHarmonic k' x) : Lp ℝ 2 σ),
            (sphericalHarmonicEquivLp k Y : Lp ℝ 2 σ)⟫ = 0 at horth
          rw [coe_sphericalHarmonicEquivLp_apply, coe_sphericalHarmonicEquivLp_apply,
            l2_inner_continuousMap] at horth
          rw [horth, mul_zero]
      rw [hsum_int]; simp_rw [hterm_int]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr hNk]
    have hev : ∀ᶠ N in atTop,
        (∫ z : S, (∑ k' ∈ Finset.range N, term k' (x, z)) * Y.val z ∂σ) =
          ∫ z : S, K x z * Y.val z ∂σ :=
      eventually_atTop.mpr ⟨k + 1, fun N hN ↦ hpartial N (by omega)⟩
    have hlim_eq : (∫ z : S, (∑' k', term k' (x, z)) * Y.val z ∂σ) = ∫ z : S, K x z * Y.val z ∂σ :=
      tendsto_nhds_unique htend_int (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hsub_eq : (∫ z : S, dC z * Y.val z ∂σ) =
        (∫ z : S, (∑' k', term k' (x, z)) * Y.val z ∂σ) - ∫ z : S, K x z * Y.val z ∂σ := by
      have hpt : (fun z : S ↦ dC z * Y.val z) =
          fun z : S ↦ (∑' k', term k' (x, z)) * Y.val z - K x z * Y.val z := by
        ext z; dsimp only [dC, ContinuousMap.coe_mk]; ring
      rw [hpt]
      exact integral_sub (integrable_of_continuous_compact hprod_lim_cont)
        (integrable_of_continuous_compact (by fun_prop))
    rw [hsub_eq, hlim_eq, sub_self]
  have hd_lp_zero : ContinuousMap.toLp 2 σ ℝ dC = 0 := by
    have hmem_orth : ContinuousMap.toLp 2 σ ℝ dC ∈
        (⨆ k : ℕ, sphericalHarmonicLpSubmodule (Fin n) k)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      induction hu using Submodule.iSup_induction' with
      | mem k u hu_k =>
        rcases mem_sphericalHarmonicLpSubmodule_iff.mp hu_k with ⟨Y, hY_mem, rfl⟩
        rw [l2_inner_continuousMap Y dC]; simp_rw [mul_comm (Y _)]; exact hd_orth k ⟨Y, hY_mem⟩
      | zero => simp
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    rw [orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot] at hmem_orth
    exact (Submodule.mem_bot ℝ).mp hmem_orth
  have hd_zero : dC = 0 := ContinuousMap.toLp_injective σ (hd_lp_zero.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrFun (congrArg DFunLike.coe hd_zero) y)

end SchoenbergProofHelpers

/-! ### Section 4: Schoenberg's Positive-Definite Zonal Kernel Theorem -/

section SchoenbergTheorem

/-- **Schoenberg's Theorem (1942)**: for every ambient dimension `2 ≤ n` and every kernel
`K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ`,
`K` is jointly continuous, positive semidefinite, and orthogonally invariant if and only if
`K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval ⟪x, y⟫` for a summable
sequence of nonnegative coefficients `a : ℕ → ℝ`. -/
theorem schoenberg_iff {n : ℕ} (hn : 2 ≤ n)
    (K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    (Continuous (Function.uncurry K) ∧ IsPosSemidefKernel K ∧ IsOrthoInvariantKernel K) ↔
      ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧
        ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
            ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  constructor
  · rintro ⟨hK_cont, hK_psd, hK_inv⟩
    obtain ⟨φ, hφ_cont, hK_prof⟩ :=
      exists_continuousOn_profile_of_isOrthoInvariantKernel hn hK_cont hK_inv
    choose lam hlam_eq using fun k ↦ exists_funkHecke_eigenvalue hn hφ_cont k
    have hlam_K : ∀ (k : ℕ) (ξ : S) (Y : sphericalHarmonicSubmodule (Fin n) k),
        ∫ η : S, K ξ η * (Y : C(S, ℝ)) η ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
          lam k * (Y : C(S, ℝ)) ξ := fun k ξ Y ↦ by simp_rw [hK_prof]; exact hlam_eq k ξ Y
    have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦
      eigenvalue_nonneg_of_isPosSemidefKernel hn hK_cont hK_psd (hlam_K k)
    let a : ℕ → ℝ := fun k ↦ (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ k) : ℝ) * lam k
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hlam_nn k)
    let x₀ : S := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have hsumm : Summable a := summable_of_sum_range_le ha_nn fun N ↦
      partial_sum_le_apply_self hn hK_cont hK_psd hlam_K N x₀
    exact ⟨a, ha_nn, hsumm, fun x y ↦
      (schoenberg_series_eq_kernel hn hK_cont hlam_nn hlam_K hsumm x y).symm⟩
  · rintro ⟨a, ha_nn, hsumm, hK_ser⟩
    let term (k : ℕ) (p : S × S) : ℝ := a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
      ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫
    have hbound (k : ℕ) (p : S × S) : ‖term k p‖ ≤ a k :=
      norm_schoenberg_term_le hn (ha_nn k) k p.1 p.2
    refine ⟨?_, ?_, ?_⟩
    · rw [show Function.uncurry K = fun p : S × S ↦ ∑' k, term k p by ext ⟨x, y⟩; exact hK_ser x y]
      exact continuous_tsum_schoenberg hn ha_nn hsumm
    · rw [isPosSemidefKernel_iff]
      refine ⟨fun x y ↦ by rw [hK_ser x y, hK_ser y x, real_inner_comm], fun m x c ↦ ?_⟩
      have hpartial_nn (N : ℕ) : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
          c i * c j * (∑ k ∈ Finset.range N, term k (x i, x j)) := by
        have hswap : (∑ i : Fin m, ∑ j : Fin m,
            c i * c j * (∑ k ∈ Finset.range N, term k (x i, x j))) =
            ∑ k ∈ Finset.range N, a k * ∑ i : Fin m, ∑ j : Fin m,
              c i * c j * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
                ⟪(x i : EuclideanSpace ℝ (Fin n)), (x j : EuclideanSpace ℝ (Fin n))⟫ := by
          simp_rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
        rw [hswap]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_nn k)
          (((isPosSemidefKernel_iff _).mp
            (isPosSemidefKernel_sphericalGegenbauerPoly hn k)).2 m x c)
      refine ge_of_tendsto' (tendsto_finset_sum' Finset.univ fun i _ ↦
        tendsto_finset_sum' Finset.univ fun j _ ↦ ?_) hpartial_nn
      rw [hK_ser (x i) (x j)]
      exact tendsto_const_nhds.mul
        (Summable.of_norm_bounded hsumm fun k ↦ hbound k (x i, x j)).hasSum.tendsto_sum_nat
    · intro U x y
      rw [hK_ser (U.unitSphereEquiv x) (U.unitSphereEquiv y), hK_ser x y]
      exact tsum_congr fun k ↦ by
        simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, U.inner_map_map]

/-- Uniform convergence of the Gegenbauer partial sums on `S^{n-1} × S^{n-1}` in Schoenberg's
expansion. -/
theorem tendstoUniformly_schoenberg_sum {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (hsumm : Summable a)
    (hK : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) :
    TendstoUniformly
      (fun N (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        ∑ k ∈ Finset.range N, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
          ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫)
      (Function.uncurry K) Filter.atTop := by
  rw [show Function.uncurry K = fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑' k, a k *
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫ by
    ext ⟨x, y⟩; exact hK x y]
  exact tendstoUniformly_tsum_nat hsumm fun k (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦ norm_schoenberg_term_le hn (ha_nn k) k p.1 p.2

/-- Diagonal trace identity `∑' k, a k = K x x` for the Schoenberg coefficient sequence. -/
theorem tsum_schoenberg_coeff_eq_apply_self {n : ℕ} (hn : 2 ≤ n)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {a : ℕ → ℝ} (hK : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ∑' k, a k = K x x := by
  rw [hK x x]; exact tsum_congr fun k ↦ by rw [real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, eval_one_sphericalGegenbauerPoly ℝ hn k, mul_one]

end SchoenbergTheorem

/-! ### Section 5: Jacobi and Chebyshev Normalization Bridges -/

section NormalizationBridges

/-- Strict positivity of the endpoint normalization `P_k^{((n - 3)/2, (n - 3)/2)}(1) > 0` for
`3 ≤ n`. -/
theorem eval_one_jacobiPoly_spherical_pos {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    0 < (Polynomial.jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) k).eval 1 := by
  have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set α : ℝ := ((n : ℝ) - 3) / 2
  have hα : 0 ≤ α := by dsimp only [α]; linarith
  rw [Polynomial.eval_one_jacobiPoly]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((k : ℝ) + 1) * Ring.choose (α + (k + 1 : ℕ)) (k + 1) =
        (α + (k + 1 : ℕ)) * Ring.choose (α + k) k := by
      simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_add, Nat.cast_one,
        add_sub_assoc] using Ring.choose_smul_choose (α + (k + 1 : ℕ)) (show 1 ≤ k + 1 by omega)
    exact pos_of_mul_pos_right (h1 ▸ mul_pos (by positivity) ih) (by positivity)

/-- Bridge between `sphericalGegenbauerPoly ℝ n k` and normalized Jacobi polynomials
`P_k^{((n - 3)/2, (n - 3)/2)}(t) / P_k^{((n - 3)/2, (n - 3)/2)}(1)` for `3 ≤ n`. -/
theorem sphericalGegenbauerPoly_eq_jacobiPoly_div {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (t : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t =
      (Polynomial.jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) k).eval t /
        (Polynomial.jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) k).eval 1 := by
  have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hlam_sub : lam - 1 / 2 = ((n : ℝ) - 3) / 2 := by dsimp only [lam]; ring
  have hgeg := Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn k
  have hjac := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly hlam k
  rw [hlam_sub] at hjac
  set c₁ : ℝ := (Polynomial.gegenbauerPoly ℝ lam k).eval 1
  set c₂ : ℝ := Ring.choose ((k : ℝ) + 2 * lam - 1) k / Ring.choose ((k : ℝ) + lam - 1 / 2) k
  have hc₁_pos : 0 < c₁ := Polynomial.eval_one_gegenbauerPoly_pos hlam k
  have hc₁_eq : c₁ =
      c₂ * (Polynomial.jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) k).eval 1 := by
    simpa [c₁, c₂] using congrArg (Polynomial.eval (1 : ℝ)) hjac
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hc₁_pos.ne' (by simpa [h0] using hc₁_eq)
  have hev_t := congrArg (Polynomial.eval t) (hgeg.trans (by rw [hjac]))
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev_t
  change (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t =
    c₁⁻¹ * (c₂ * (Polynomial.jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) k).eval t)
    at hev_t
  rw [hev_t, hc₁_eq]
  have hJ1_ne : (Polynomial.jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) k).eval 1 ≠ 0 :=
    (eval_one_jacobiPoly_spherical_pos hn k).ne'
  field_simp [hc₂_ne, hJ1_ne]

/-- Trigonometric evaluation in dimension `n = 2`:
`(Polynomial.sphericalGegenbauerPoly ℝ 2 k).eval (Real.cos θ) = Real.cos (k * θ)`. -/
theorem sphericalGegenbauerPoly_two_eval_cos (k : ℕ) (θ : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ 2 k).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ) := by
  rw [Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT, Polynomial.Chebyshev.T_real_cos]
  congr 1

end NormalizationBridges

/-! ### Section 6: Sharpness and Base-Case Witnesses on the Unit Circle -/

section CircleWitnesses

/-- Positive witness on `S¹` (`n = 2`): the inner-product kernel `K(x, y) = ⟪x, y⟫` is positive
semidefinite. -/
theorem isPosSemidefKernel_inner_fin_two :
    IsPosSemidefKernel fun x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ := by
  simpa only [Polynomial.sphericalGegenbauerPoly_one, Polynomial.eval_X] using
    isPosSemidefKernel_sphericalGegenbauerPoly (n := 2) le_rfl 1

/-- Positive witness on `S¹` (`n = 2`): the inner-product kernel `K(x, y) = ⟪x, y⟫` is
orthogonally invariant. -/
theorem isOrthoInvariantKernel_inner_fin_two :
    IsOrthoInvariantKernel fun x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ := fun U x y ↦ by
  dsimp only; simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, U.inner_map_map]

/-- Explicit Schoenberg expansion witness on `S¹` (`n = 2`): `⟪x, y⟫` equals the Gegenbauer series
with `a_1 = 1` and `a_k = 0` for `k ≠ 1`. -/
theorem inner_fin_two_eq_tsum_sphericalGegenbauerPoly
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ =
      ∑' k : ℕ, (if k = 1 then (1 : ℝ) else 0) *
        (Polynomial.sphericalGegenbauerPoly ℝ 2 k).eval
          ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ := by
  rw [tsum_eq_single 1] <;> simp_all

/-- Negative sharpness witness on `S¹` (`n = 2`): `K(x, y) = -⟪x, y⟫` is jointly continuous and
orthogonally invariant, yet fails `IsPosSemidefKernel`. -/
theorem not_isPosSemidefKernel_neg_inner :
    let K : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
      fun x y ↦ -⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫
    Continuous (Function.uncurry K) ∧ IsOrthoInvariantKernel K ∧ ¬ IsPosSemidefKernel K := by
  dsimp only; refine ⟨by fun_prop, fun U x y ↦ by
    dsimp only; simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, U.inner_map_map],
    fun hpsd ↦ ?_⟩
  have hdiag := hpsd.diag_nonneg ⟨EuclideanSpace.single 0 1, by simp⟩; simp at hdiag; linarith

end CircleWitnesses

end InnerProductSpace
