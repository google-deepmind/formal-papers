module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Planar Projective Conics, Carnot's Theorem, Pascal--Brianchon Duality, and Poncelet Tangency

Symmetric-matrix projective conics on homogeneous coordinates `Fin 3 → K`, cross-product covariance,
affine collinearity and concurrency bridges in $\mathbb{R}^2$, Carnot's theorem on reference and
general triangles, the Poncelet--Chasles dual triangle conic theorem (and Carnot tangency),
Veronese normalization in characteristic $\ne 2$, Pascal's theorem, and Brianchon's dual theorem.

## Main declarations
* Incidence, duality, covariance, and affine bridge: `IsOnConic`, `IsTangentToConic`,
  `affineToProj`, `isOnConic_mulVec`, `isOnConic_gl_iff`, `isTangentToConic_adjugate_iff`,
  `isTangentToConic_mulVec_transpose`, `isTangentToConic_gl_iff`, `crossProduct_mulVec`,
  `double_crossProduct_mulVec`, `affineToProj_det_eq_zero_iff_collinear`,
  `det_eq_zero_iff_concurrent_affine`.
* Carnot and Poncelet--Chasles: `carnotConicMatrix`, `exists_symm_isOnConic_carnot_iff`,
  `exists_symm_isOnConic_carnot_triangle_iff`, `ponceletDualMatrix`,
  `exists_symm_isTangentToConic_of_two_inscribed_triangles`,
  `exists_symm_isTangentToConic_carnot`, `exists_symm_isTangentToConic_carnot_triangle`.
* Veronese, Pascal, and Brianchon: `veronese`, `veroneseConicMatrix`, `pascal_veronese`,
  `exists_congruence_veroneseConic`, `pascal_theorem`, `brianchon_theorem` (all in
  `EuclideanGeometry`).

## References

* Maxim Arnold, Lael Costa, Serge Tabachnikov, *A family of maps and a vector field on plane
  polygons*, arXiv:2402.15848 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped Matrix

namespace EuclideanGeometry

section CommRing
variable {K : Type*} [CommRing K]

/-- A homogeneous point `p : Fin 3 → K` lies on the conic `M` if $p^\top M p = 0$. -/
def IsOnConic (M : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K) : Prop :=
  dotProduct p (M.mulVec p) = 0

theorem isOnConic_def (M : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K) :
    IsOnConic M p = (dotProduct p (M.mulVec p) = 0) := by rfl

@[simp, grind =] theorem isOnConic_iff {M : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K} :
    IsOnConic M p ↔ dotProduct p (M.mulVec p) = 0 := by rfl

/-- A homogeneous line `l : Fin 3 → K` is tangent to `M` if $l^\top \mathrm{adj}(M) l = 0$. -/
def IsTangentToConic (M : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : Prop :=
  dotProduct l (M.adjugate.mulVec l) = 0

theorem isTangentToConic_def (M : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    IsTangentToConic M l = (dotProduct l (M.adjugate.mulVec l) = 0) := by rfl

@[simp, grind =] theorem isTangentToConic_iff {M : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} :
    IsTangentToConic M l ↔ dotProduct l (M.adjugate.mulVec l) = 0 := by rfl

/-- Line tangency to `M` is equivalent to point incidence on the adjugate matrix `M.adjugate`. -/
theorem isTangentToConic_iff_isOnConic_adjugate (M : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    IsTangentToConic M l ↔ IsOnConic M.adjugate l := by rfl

/-- Point incidence on a conic is invariant under scaling the homogeneous point vector. -/
theorem isOnConic_smul {M : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K} (c : K)
    (hp : IsOnConic M p) : IsOnConic M (c • p) := by
  rw [isOnConic_iff, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    isOnConic_iff.mp hp, mul_zero, mul_zero]

/-- Point incidence on a conic is invariant under scaling the conic matrix. -/
theorem isOnConic_smul_matrix {M : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K} (c : K)
    (hp : IsOnConic M p) : IsOnConic (c • M) p := by
  rw [isOnConic_iff, smul_mulVec, dotProduct_smul, smul_eq_mul, isOnConic_iff.mp hp, mul_zero]

/-- Line tangency to a conic is invariant under scaling the homogeneous line covector. -/
theorem isTangentToConic_smul {M : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} (c : K)
    (hl : IsTangentToConic M l) : IsTangentToConic M (c • l) := isOnConic_smul c hl

/-- Point incidence transforms contravariantly: $A p$ lies on $M$ iff $p$ lies on $A^\top M A$. -/
theorem isOnConic_mulVec (M A : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K) :
    IsOnConic M (A.mulVec p) ↔ IsOnConic (Aᵀ * M * A) p := by
  simp only [isOnConic_iff, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Projective covariance of point incidence under $\mathrm{GL}_3(K)$. -/
theorem isOnConic_gl_iff (M : Matrix (Fin 3) (Fin 3) K) (g : Matrix.GeneralLinearGroup (Fin 3) K)
    (p : Fin 3 → K) :
    IsOnConic ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)ᵀ * M * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K))
      ((g : Matrix (Fin 3) (Fin 3) K).mulVec p) ↔ IsOnConic M p := by
  have hg : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * (g : Matrix (Fin 3) (Fin 3) K) = 1 := by
    exact_mod_cast g.inv_mul
  rw [isOnConic_mulVec, show (g : Matrix (Fin 3) (Fin 3) K)ᵀ *
      ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)ᵀ * M * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)) *
      (g : Matrix (Fin 3) (Fin 3) K) = M by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hg, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_assoc, hg, Matrix.mul_one]]

/-- Projective covariance of the cross product:
$(A u) \times_3 (A v) = \mathrm{adj}(A)^\top (u \times_3 v)$. -/
theorem crossProduct_mulVec (A : Matrix (Fin 3) (Fin 3) K) (u v : Fin 3 → K) :
    (A.mulVec u) ⨯₃ (A.mulVec v) = A.adjugateᵀ.mulVec (u ⨯₃ v) := by
  ext i; fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

/-- Double cross-product covariance under any $3 \times 3$ matrix. -/
theorem double_crossProduct_mulVec (A : Matrix (Fin 3) (Fin 3) K) (u v w x : Fin 3 → K) :
    ((A.mulVec u) ⨯₃ (A.mulVec v)) ⨯₃ ((A.mulVec w) ⨯₃ (A.mulVec x)) =
      A.det • A.mulVec ((u ⨯₃ v) ⨯₃ (w ⨯₃ x)) := by
  rw [crossProduct_mulVec, crossProduct_mulVec, crossProduct_mulVec,
    adjugate_transpose, transpose_transpose, adjugate_adjugate' A]
  simp [Fintype.card_fin, smul_mulVec]

/-- Row-wise application of `A.mulVec` scales the $3 \times 3$ determinant by `A.det`. -/
theorem det_mulVec_rows (A : Matrix (Fin 3) (Fin 3) K) (u v w : Fin 3 → K) :
    Matrix.det ![A.mulVec u, A.mulVec v, A.mulVec w] = A.det * Matrix.det ![u, v, w] := by
  have h : Matrix.of ![A.mulVec u, A.mulVec v, A.mulVec w] = Matrix.of ![u, v, w] * Aᵀ := by
    ext i j; fin_cases i <;>
      simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  change (Matrix.of ![A.mulVec u, A.mulVec v, A.mulVec w]).det = A.det * (Matrix.of ![u, v, w]).det
  rw [h, Matrix.det_mul, Matrix.det_transpose, mul_comm]

private lemma det_vec3 (u v w : Fin 3 → K) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

private lemma det_smul_rows (c₁ c₂ c₃ : K) (v₁ v₂ v₃ : Fin 3 → K) :
    Matrix.det ![c₁ • v₁, c₂ • v₂, c₃ • v₃] = c₁ * c₂ * c₃ * Matrix.det ![v₁, v₂, v₃] := by
  rw [det_vec3, det_vec3]; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma mulVec_transpose_of_cols (P₀ P₁ P₂ : Fin 3 → K) (c₀ c₁ c₂ : K) :
    (Matrix.of ![P₀, P₁, P₂])ᵀ.mulVec ![c₀, c₁, c₂] = c₀ • P₀ + c₁ • P₁ + c₂ • P₂ := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma isSymm_conj {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm) :
    (Aᵀ * M * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM.eq]
  simp only [Matrix.mul_assoc]

private lemma dot_symm_mulVec {M : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm) (x y : Fin 3 → K) :
    dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  calc dotProduct x (M.mulVec y) = dotProduct (vecMul x Mᵀ) y := by rw [dotProduct_mulVec, hM.eq]
    _ = dotProduct y (M.mulVec x) := by rw [vecMul_transpose, dotProduct_comm]

end CommRing

section IsDomain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem isOnConic_smul_iff {M : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K} {c : K} (hc : c ≠ 0) :
    IsOnConic M (c • p) ↔ IsOnConic M p := by
  rw [isOnConic_iff, isOnConic_iff, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero]; simp [hc]

theorem isOnConic_smul_matrix_iff {M : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K} {c : K}
    (hc : c ≠ 0) : IsOnConic (c • M) p ↔ IsOnConic M p := by
  rw [isOnConic_iff, isOnConic_iff, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero]
  simp [hc]

theorem isTangentToConic_smul_iff {M : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {c : K}
    (hc : c ≠ 0) : IsTangentToConic M (c • l) ↔ IsTangentToConic M l := isOnConic_smul_iff hc

theorem isTangentToConic_smul_matrix_iff {M : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {c : K}
    (hc : c ≠ 0) : IsTangentToConic (c • M) l ↔ IsTangentToConic M l := by
  rw [isTangentToConic_iff_isOnConic_adjugate, isTangentToConic_iff_isOnConic_adjugate,
    adjugate_smul]
  simp only [Fintype.card_fin, Nat.add_one_sub_one]
  exact isOnConic_smul_matrix_iff (pow_ne_zero 2 hc)

/-- Point--line duality for nonsingular conics. -/
theorem isTangentToConic_adjugate_iff {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (p : Fin 3 → K) : IsTangentToConic M.adjugate p ↔ IsOnConic M p := by
  rw [isTangentToConic_iff_isOnConic_adjugate, adjugate_adjugate' M]
  simp only [Fintype.card_fin, Nat.reduceSub, pow_one]; exact isOnConic_smul_matrix_iff hM

/-- Line tangency transforms covariantly under nonsingular congruence $M \mapsto A^\top M A$. -/
theorem isTangentToConic_mulVec_transpose {M A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0)
    (l : Fin 3 → K) : IsTangentToConic (Aᵀ * M * A) (Aᵀ.mulVec l) ↔ IsTangentToConic M l := by
  rw [isTangentToConic_iff_isOnConic_adjugate, isOnConic_mulVec,
    isTangentToConic_iff_isOnConic_adjugate]
  have h1 : (Aᵀ)ᵀ * (Aᵀ * M * A).adjugate * Aᵀ = (A.det * A.det) • M.adjugate := by
    rw [transpose_transpose, adjugate_mul_distrib, adjugate_mul_distrib, ← adjugate_transpose]
    calc A * (A.adjugate * (M.adjugate * A.adjugateᵀ)) * Aᵀ
        = (A * A.adjugate) * M.adjugate * (A * A.adjugate)ᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (A.det • (1 : Matrix (Fin 3) (Fin 3) K)) * M.adjugate *
          (A.det • (1 : Matrix (Fin 3) (Fin 3) K))ᵀ := by rw [mul_adjugate]
      _ = (A.det * A.det) • M.adjugate := by simp [smul_smul]
  rw [h1]; exact isOnConic_smul_matrix_iff (mul_ne_zero hA hA)

/-- Projective covariance of line tangency under $\mathrm{GL}_3(K)$. -/
theorem isTangentToConic_gl_iff (M : Matrix (Fin 3) (Fin 3) K)
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (l : Fin 3 → K) :
    IsTangentToConic ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)ᵀ * M * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K))
      ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) K)ᵀ.mulVec l) ↔ IsTangentToConic M l :=
  isTangentToConic_mulVec_transpose ((Matrix.isUnit_iff_isUnit_det _).mp (g⁻¹).isUnit).ne_zero l

private lemma det_conj_ne_zero {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) (hA : A.det ≠ 0) :
    (Aᵀ * M * A).det ≠ 0 := by
  simp only [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero (mul_ne_zero hA hM) hA

private lemma det_adjugate_ne_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) :
    M.adjugate.det ≠ 0 := by
  rw [det_adjugate]; simp only [Fintype.card_fin, Nat.add_one_sub_one]; exact pow_ne_zero 2 hM

end IsDomain

section FieldHelpers
variable {K : Type*} [Field K]

private lemma det_inv_ne_zero {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA

private lemma mulVec_eq_zero_of_det_ne_zero {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0)
    {v : Fin 3 → K} (hv : A.mulVec v = 0) : v = 0 := by
  have h := congrArg A⁻¹.mulVec hv
  rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec, mulVec_zero] at h
  exact h

private lemma isTangentToConic_push_cross {N₀ S : Matrix (Fin 3) (Fin 3) K} (hS : S.det ≠ 0)
    {u v : Fin 3 → K} (h : IsTangentToConic N₀ (u ⨯₃ v)) :
    IsTangentToConic ((S⁻¹)ᵀ * N₀ * S⁻¹) ((S.mulVec u) ⨯₃ (S.mulVec v)) := by
  rw [crossProduct_mulVec]
  have hadj : S.adjugateᵀ = S.det • (S⁻¹)ᵀ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul, smul_smul,
      mul_inv_cancel₀ hS, one_smul]
  rw [hadj, smul_mulVec, isTangentToConic_smul_iff hS,
    isTangentToConic_mulVec_transpose (det_inv_ne_zero hS)]
  exact h

end FieldHelpers

section AffineBridge

/-- Standard affine-to-projective embedding $(x, y) \mapsto (x, y, 1)$ into `Fin 3 → ℝ`. -/
def affineToProj (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := ![p 0, p 1, 1]

theorem affineToProj_def (p : EuclideanSpace ℝ (Fin 2)) :
    affineToProj p = ![p 0, p 1, 1] := by rfl

@[simp, grind =] theorem affineToProj_zero (p : EuclideanSpace ℝ (Fin 2)) :
    affineToProj p 0 = p 0 := by rfl

@[simp, grind =] theorem affineToProj_one (p : EuclideanSpace ℝ (Fin 2)) :
    affineToProj p 1 = p 1 := by rfl

@[simp, grind =] theorem affineToProj_two (p : EuclideanSpace ℝ (Fin 2)) :
    affineToProj p 2 = 1 := by rfl

/-- The affine-to-projective embedding `affineToProj : ℝ² → (Fin 3 → ℝ)` is injective. -/
theorem affineToProj_injective : Function.Injective affineToProj := fun _ _ h ↦ by
  ext i; fin_cases i; exacts [congrFun h 0, congrFun h 1]

/-- Every affine point embeds as a nonzero homogeneous vector in `Fin 3 → ℝ`. -/
theorem affineToProj_ne_zero (p : EuclideanSpace ℝ (Fin 2)) : affineToProj p ≠ 0 := fun h ↦ by
  have h2 := congrFun h 2; simp at h2

/-- Evaluates the homogeneous line-point pairing
`l ⬝ᵥ affineToProj p = l 0 * p 0 + l 1 * p 1 + l 2`. -/
theorem dotProduct_affineToProj (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    dotProduct l (affineToProj p) = l 0 * p 0 + l 1 * p 1 + l 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Explicit $2 \times 2$ area determinant formula for three affine points. -/
theorem det_affineToProj (p q r : EuclideanSpace ℝ (Fin 2)) :
    Matrix.det ![affineToProj p, affineToProj q, affineToProj r] =
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  rw [det_vec3]; simp only [affineToProj_zero, affineToProj_one, affineToProj_two]; ring

/-- Three points in $\mathbb{R}^2$ have vanishing homogeneous determinant iff they are collinear. -/
theorem affineToProj_det_eq_zero_iff_collinear (p q r : EuclideanSpace ℝ (Fin 2)) :
    Matrix.det ![affineToProj p, affineToProj q, affineToProj r] = 0 ↔
      Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [det_affineToProj, collinear_iff_of_mem (Set.mem_insert p {q, r})]
  constructor
  · intro hdet
    by_cases hpq : q = p
    · refine ⟨r - p, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, by simp⟩, ⟨0, by simp [hpq]⟩, ⟨1, by simp⟩]
    · refine ⟨q - p, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl | hx
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff.mp hx]
        by_cases hx0 : q 0 - p 0 ≠ 0
        · refine ⟨(r 0 - p 0) / (q 0 - p 0), by ext i; fin_cases i <;>
            simp [vadd_eq_add] <;> field_simp <;> linarith⟩
        · push Not at hx0
          have hx1 : q 1 - p 1 ≠ 0 := fun h1 ↦ hpq <| by
            ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> linarith
          have hr0 : r 0 - p 0 = 0 := (mul_eq_zero.mp (by
            rw [hx0, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet)).resolve_left hx1
          refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
          ext i; fin_cases i
          · simp [vadd_eq_add, hx0]; linarith
          · simp [vadd_eq_add]; field_simp; ring
  · rintro ⟨v, hv⟩
    obtain ⟨tq, htq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q {r}))
    obtain ⟨tr, htr⟩ := hv r (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q rfl))
    have hc : ∀ {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}, x = t • v +ᵥ p →
        ∀ i : Fin 2, x i - p i = t * v i := fun hx i ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) hx
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
    rw [hc htq 0, hc htq 1, hc htr 0, hc htr 1]; ring

/-- If three homogeneous lines concur at an affine point $p \in \mathbb{R}^2$, then
$\det[l_1, l_2, l_3] = 0$. -/
theorem det_eq_zero_of_concurrent_affine {l₁ l₂ l₃ : Fin 3 → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h₁ : dotProduct l₁ (affineToProj p) = 0) (h₂ : dotProduct l₂ (affineToProj p) = 0)
    (h₃ : dotProduct l₃ (affineToProj p) = 0) : Matrix.det ![l₁, l₂, l₃] = 0 := by
  by_contra hdet
  exact affineToProj_ne_zero p (mulVec_eq_zero_of_det_ne_zero (A := Matrix.of ![l₁, l₂, l₃]) hdet
    (by ext i; fin_cases i; exacts [h₁, h₂, h₃]))

/-- For two non-parallel affine lines $l_1, l_2$ (i.e., $(l_1 \times_3 l_2)_2 \ne 0$) and a third
line $l_3$, $\det[l_1, l_2, l_3] = 0$ iff they concur at an affine point $p \in \mathbb{R}^2$. -/
theorem det_eq_zero_iff_concurrent_affine {l₁ l₂ l₃ : Fin 3 → ℝ} (hnp : (l₁ ⨯₃ l₂) 2 ≠ 0) :
    Matrix.det ![l₁, l₂, l₃] = 0 ↔
      ∃ p : EuclideanSpace ℝ (Fin 2), dotProduct l₁ (affineToProj p) = 0 ∧
        dotProduct l₂ (affineToProj p) = 0 ∧ dotProduct l₃ (affineToProj p) = 0 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨_, h₁, h₂, h₃⟩ ↦ det_eq_zero_of_concurrent_affine h₁ h₂ h₃⟩
  let c := l₁ ⨯₃ l₂; let p : EuclideanSpace ℝ (Fin 2) := !₂[c 0 / c 2, c 1 / c 2]
  have hp : affineToProj p = (c 2)⁻¹ • c := by
    ext i; fin_cases i
    · simp [p, affineToProj, div_eq_inv_mul]
    · simp [p, affineToProj, div_eq_inv_mul]
    · simp only [Fin.reduceFinMk, affineToProj_two, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      exact (inv_mul_cancel₀ hnp).symm
  exact ⟨p, by rw [hp, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero],
    by rw [hp, dotProduct_smul, smul_eq_mul, dot_cross_self, mul_zero],
    by rw [hp, dotProduct_smul, smul_eq_mul,
        show dotProduct l₃ c = Matrix.det ![l₁, l₂, l₃] by
          rw [triple_product_permutation, triple_product_eq_det], hdet, mul_zero]⟩

/-- Three homogeneous lines satisfy $\det[l_1, l_2, l_3] = 0$ iff either they concur at an affine
point or $l_1$ and $l_2$ are parallel with $\det[l_1, l_2, l_3] = 0$. -/
theorem det_eq_zero_iff_concurrent_affine_or_parallel (l₁ l₂ l₃ : Fin 3 → ℝ) :
    Matrix.det ![l₁, l₂, l₃] = 0 ↔
      (∃ p : EuclideanSpace ℝ (Fin 2), dotProduct l₁ (affineToProj p) = 0 ∧
        dotProduct l₂ (affineToProj p) = 0 ∧ dotProduct l₃ (affineToProj p) = 0) ∨
      ((l₁ ⨯₃ l₂) 2 = 0 ∧ Matrix.det ![l₁, l₂, l₃] = 0) := by
  by_cases hnp : (l₁ ⨯₃ l₂) 2 = 0
  · exact ⟨fun h ↦ Or.inr ⟨hnp, h⟩,
      fun h ↦ h.elim (fun ⟨_, h₁, h₂, h₃⟩ ↦ det_eq_zero_of_concurrent_affine h₁ h₂ h₃) (·.2)⟩
  · rw [det_eq_zero_iff_concurrent_affine hnp]; simp [hnp]

end AffineBridge

section CarnotDefinitions
variable {K : Type*} [CommRing K]

/-- Explicit symmetric $3 \times 3$ matrix of the Carnot conic passing through the six side points
when $a_1 b_1 a_2 b_2 a_3 b_3 = 1$. -/
def carnotConicMatrix (a₁ b₁ a₂ b₂ a₃ b₃ : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of
    ![![2 * a₁ * b₁ * a₂ * b₂, -(a₂ * b₂ * (a₁ + b₁)), -(a₁ * b₁ * a₂ * b₂ * (a₃ + b₃))],
      ![-(a₂ * b₂ * (a₁ + b₁)), 2 * a₂ * b₂, -(a₂ + b₂)],
      ![-(a₁ * b₁ * a₂ * b₂ * (a₃ + b₃)), -(a₂ + b₂), 2]]

theorem carnotConicMatrix_def (a₁ b₁ a₂ b₂ a₃ b₃ : K) :
    carnotConicMatrix a₁ b₁ a₂ b₂ a₃ b₃ =
      Matrix.of
        ![![2 * a₁ * b₁ * a₂ * b₂, -(a₂ * b₂ * (a₁ + b₁)), -(a₁ * b₁ * a₂ * b₂ * (a₃ + b₃))],
          ![-(a₂ * b₂ * (a₁ + b₁)), 2 * a₂ * b₂, -(a₂ + b₂)],
          ![-(a₁ * b₁ * a₂ * b₂ * (a₃ + b₃)), -(a₂ + b₂), 2]] := by rfl

/-- The Carnot conic matrix `carnotConicMatrix` is symmetric. -/
theorem carnotConicMatrix_isSymm (a₁ b₁ a₂ b₂ a₃ b₃ : K) :
    (carnotConicMatrix a₁ b₁ a₂ b₂ a₃ b₃).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit zero-diagonal dual conic matrix tangent to the three standard sidelines $e_0, e_1, e_2$
and the three sidelines of $(p_0, p_1, p_2)$ inscribed in $a y z + b z x + c x y = 0$. -/
def ponceletDualMatrix (a b c : K) (p₀ p₁ p₂ : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  let α := a ^ 2 * (p₀ 1 * p₁ 1 * p₂ 1) * (p₀ 2 * p₁ 2 * p₂ 2)
  let β := b ^ 2 * (p₀ 2 * p₁ 2 * p₂ 2) * (p₀ 0 * p₁ 0 * p₂ 0)
  let γ := c ^ 2 * (p₀ 0 * p₁ 0 * p₂ 0) * (p₀ 1 * p₁ 1 * p₂ 1)
  Matrix.of ![![0, γ, β], ![γ, 0, α], ![β, α, 0]]

theorem ponceletDualMatrix_def (a b c : K) (p₀ p₁ p₂ : Fin 3 → K) :
    ponceletDualMatrix a b c p₀ p₁ p₂ =
      Matrix.of
        ![![0, c ^ 2 * (p₀ 0 * p₁ 0 * p₂ 0) * (p₀ 1 * p₁ 1 * p₂ 1),
            b ^ 2 * (p₀ 2 * p₁ 2 * p₂ 2) * (p₀ 0 * p₁ 0 * p₂ 0)],
          ![c ^ 2 * (p₀ 0 * p₁ 0 * p₂ 0) * (p₀ 1 * p₁ 1 * p₂ 1), 0,
            a ^ 2 * (p₀ 1 * p₁ 1 * p₂ 1) * (p₀ 2 * p₁ 2 * p₂ 2)],
          ![b ^ 2 * (p₀ 2 * p₁ 2 * p₂ 2) * (p₀ 0 * p₁ 0 * p₂ 0),
            a ^ 2 * (p₀ 1 * p₁ 1 * p₂ 1) * (p₀ 2 * p₁ 2 * p₂ 2), 0]] := by rfl

/-- The Poncelet dual conic matrix `ponceletDualMatrix` is symmetric. -/
theorem ponceletDualMatrix_isSymm (a b c : K) (p₀ p₁ p₂ : Fin 3 → K) :
    (ponceletDualMatrix a b c p₀ p₁ p₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Closed-form determinant of `ponceletDualMatrix`. -/
theorem ponceletDualMatrix_det (a b c : K) (p₀ p₁ p₂ : Fin 3 → K) :
    (ponceletDualMatrix a b c p₀ p₁ p₂).det =
      2 * (a * b * c) ^ 2 *
        (p₀ 0 * p₁ 0 * p₂ 0 * (p₀ 1 * p₁ 1 * p₂ 1) * (p₀ 2 * p₁ 2 * p₂ 2)) ^ 2 := by
  rw [ponceletDualMatrix_def, det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

private lemma isOnConic_ponceletDualMatrix_pair {a b c : K} {u v w : Fin 3 → K}
    (hu : a * u 1 * u 2 + b * u 2 * u 0 + c * u 0 * u 1 = 0)
    (hv : a * v 1 * v 2 + b * v 2 * v 0 + c * v 0 * v 1 = 0)
    (hw : a * w 1 * w 2 + b * w 2 * w 0 + c * w 0 * w 1 = 0) :
    IsOnConic (ponceletDualMatrix a b c u v w) (u ⨯₃ v) := by
  rw [isOnConic_iff, ponceletDualMatrix_def]
  simp only [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  set L0 := u 1 * v 2 - u 2 * v 1; set L1 := u 2 * v 0 - u 0 * v 2; set L2 := u 0 * v 1 - u 1 * v 0
  have h01 : a * u 1 * v 1 * L1 = b * u 0 * v 0 * L0 := by
    linear_combination v 0 * v 1 * hu - u 0 * u 1 * hv
  have h12 : b * u 2 * v 2 * L2 = c * u 1 * v 1 * L1 := by
    linear_combination v 1 * v 2 * hu - u 1 * u 2 * hv
  have hU : a * u 1 * v 1 * u 2 * v 2 * L1 * L2 = b * u 2 * v 2 * u 0 * v 0 * L2 * L0 := by
    linear_combination u 2 * v 2 * L2 * h01
  have hV : b * u 2 * v 2 * u 0 * v 0 * L2 * L0 = c * u 0 * v 0 * u 1 * v 1 * L0 * L1 := by
    linear_combination u 0 * v 0 * L0 * h12
  linear_combination 2 * w 1 * w 2 * a * (hU + hV) + 2 * w 2 * w 0 * b * hV +
    2 * (c * u 0 * v 0 * u 1 * v 1 * L0 * L1) * hw

/-- All six sidelines of $(e_0, e_1, e_2)$ and $(p_0, p_1, p_2)$ on $a y z + b z x + c x y = 0$
lie on `ponceletDualMatrix`. -/
theorem isOnConic_ponceletDualMatrix_sides {a b c : K} {p₀ p₁ p₂ : Fin 3 → K}
    (h₀ : a * p₀ 1 * p₀ 2 + b * p₀ 2 * p₀ 0 + c * p₀ 0 * p₀ 1 = 0)
    (h₁ : a * p₁ 1 * p₁ 2 + b * p₁ 2 * p₁ 0 + c * p₁ 0 * p₁ 1 = 0)
    (h₂ : a * p₂ 1 * p₂ 2 + b * p₂ 2 * p₂ 0 + c * p₂ 0 * p₂ 1 = 0) :
    IsOnConic (ponceletDualMatrix a b c p₀ p₁ p₂) ![1, 0, 0] ∧
    IsOnConic (ponceletDualMatrix a b c p₀ p₁ p₂) ![0, 1, 0] ∧
    IsOnConic (ponceletDualMatrix a b c p₀ p₁ p₂) ![0, 0, 1] ∧
    IsOnConic (ponceletDualMatrix a b c p₀ p₁ p₂) (p₀ ⨯₃ p₁) ∧
    IsOnConic (ponceletDualMatrix a b c p₀ p₁ p₂) (p₁ ⨯₃ p₂) ∧
    IsOnConic (ponceletDualMatrix a b c p₀ p₁ p₂) (p₂ ⨯₃ p₀) := by
  have h1 : ponceletDualMatrix a b c p₀ p₁ p₂ = ponceletDualMatrix a b c p₁ p₂ p₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ponceletDualMatrix_def] <;> ring
  have h2 : ponceletDualMatrix a b c p₀ p₁ p₂ = ponceletDualMatrix a b c p₂ p₀ p₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ponceletDualMatrix_def] <;> ring
  refine ⟨?_, ?_, ?_, isOnConic_ponceletDualMatrix_pair h₀ h₁ h₂,
    h1 ▸ isOnConic_ponceletDualMatrix_pair h₁ h₂ h₀,
    h2 ▸ isOnConic_ponceletDualMatrix_pair h₂ h₀ h₁⟩ <;>
    simp [isOnConic_iff, ponceletDualMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

end CarnotDefinitions

section FieldResults
variable {K : Type*} [Field K]

private lemma quad_vieta_product {A B D a b : K} (hab : a ≠ b)
    (ha : A + 2 * D * a + B * a ^ 2 = 0) (hb : A + 2 * D * b + B * b ^ 2 = 0) :
    A = B * a * b := by
  have hdiff : (a - b) * (2 * D + B * (a + b)) = 0 := by linear_combination ha - hb
  linear_combination ha - a * (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab)

/-- **Carnot's Theorem** on the reference triangle: for $a_1, b_1, a_2, b_2 \ne 0$ and $a_i \ne b_i$
in characteristic $\ne 2$, a vertex-avoiding symmetric conic passes through the six side points iff
$a_1 b_1 a_2 b_2 a_3 b_3 = 1$. -/
theorem exists_symm_isOnConic_carnot_iff (h2 : (2 : K) ≠ 0)
    {a₁ b₁ a₂ b₂ a₃ b₃ : K} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hab₃ : a₃ ≠ b₃) :
    (∃ M : Matrix (Fin 3) (Fin 3) K, M.IsSymm ∧
      ¬ IsOnConic M ![1, 0, 0] ∧ ¬ IsOnConic M ![0, 1, 0] ∧ ¬ IsOnConic M ![0, 0, 1] ∧
      IsOnConic M ![1, a₁, 0] ∧ IsOnConic M ![1, b₁, 0] ∧
      IsOnConic M ![0, 1, a₂] ∧ IsOnConic M ![0, 1, b₂] ∧
      IsOnConic M ![a₃, 0, 1] ∧ IsOnConic M ![b₃, 0, 1]) ↔
    a₁ * b₁ * a₂ * b₂ * a₃ * b₃ = 1 := by
  constructor
  · rintro ⟨M, hsym, h0, _, _, hq2, hr1, hq0, hr2, hq1, hr0⟩
    have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hsym i) j
    have hM0 : M 0 0 ≠ 0 := by
      simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
    simp only [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val] at hq2 hr1 hq0 hr2 hq1 hr0
    have hv1 : M 0 0 = M 1 1 * a₁ * b₁ := quad_vieta_product (D := M 0 1) hab₁
      (by linear_combination hq2 - a₁ * hs 0 1) (by linear_combination hr1 - b₁ * hs 0 1)
    have hv2 : M 1 1 = M 2 2 * a₂ * b₂ := quad_vieta_product (D := M 1 2) hab₂
      (by linear_combination hq0 - a₂ * hs 1 2) (by linear_combination hr2 - b₂ * hs 1 2)
    have hv3 : M 2 2 = M 0 0 * a₃ * b₃ := quad_vieta_product (D := M 0 2) hab₃
      (by linear_combination hq1 - a₃ * hs 0 2) (by linear_combination hr0 - b₃ * hs 0 2)
    have hprod : M 0 0 * (a₁ * b₁ * a₂ * b₂ * a₃ * b₃ - 1) = 0 := by
      linear_combination -hv1 - a₁ * b₁ * hv2 - a₁ * b₁ * a₂ * b₂ * hv3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hM0)
  · intro hprod
    refine ⟨carnotConicMatrix a₁ b₁ a₂ b₂ a₃ b₃, carnotConicMatrix_isSymm _ _ _ _ _ _,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [isOnConic_iff, carnotConicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val]
    · exact fun h ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ha₁) hb₁) ha₂) hb₂
        (by linear_combination h)
    · exact fun h ↦ mul_ne_zero (mul_ne_zero h2 ha₂) hb₂ (by linear_combination h)
    · exact fun h ↦ h2 (by linear_combination h)
    · ring
    · ring
    · ring
    · ring
    · linear_combination -2 * hprod
    · linear_combination -2 * hprod

/-- **Carnot's Theorem** on an arbitrary nondegenerate projective triangle $(P_0, P_1, P_2)$. -/
theorem exists_symm_isOnConic_carnot_triangle_iff (h2 : (2 : K) ≠ 0)
    {P₀ P₁ P₂ : Fin 3 → K} (hP : Matrix.det ![P₀, P₁, P₂] ≠ 0)
    {a₁ b₁ a₂ b₂ a₃ b₃ : K} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hab₃ : a₃ ≠ b₃) :
    (∃ M : Matrix (Fin 3) (Fin 3) K, M.IsSymm ∧
      ¬ IsOnConic M P₀ ∧ ¬ IsOnConic M P₁ ∧ ¬ IsOnConic M P₂ ∧
      IsOnConic M (P₀ + a₁ • P₁) ∧ IsOnConic M (P₀ + b₁ • P₁) ∧
      IsOnConic M (P₁ + a₂ • P₂) ∧ IsOnConic M (P₁ + b₂ • P₂) ∧
      IsOnConic M (a₃ • P₀ + P₂) ∧ IsOnConic M (b₃ • P₀ + P₂)) ↔
    a₁ * b₁ * a₂ * b₂ * a₃ * b₃ = 1 := by
  let S : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![P₀, P₁, P₂])ᵀ
  have hSdet : S.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
  have hS : ∀ c₀ c₁ c₂ : K, S.mulVec ![c₀, c₁, c₂] = c₀ • P₀ + c₁ • P₁ + c₂ • P₂ :=
    mulVec_transpose_of_cols P₀ P₁ P₂
  rw [← exists_symm_isOnConic_carnot_iff h2 ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ hab₃]
  constructor
  · rintro ⟨M, hsym, hp0, hp1, hp2, hq2, hr1, hq0, hr2, hq1, hr0⟩
    refine ⟨Sᵀ * M * S, isSymm_conj hsym, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [← isOnConic_mulVec, hS, one_smul, zero_smul, add_zero, zero_add] <;> assumption
  · rintro ⟨M₀, hsym, hp0, hp1, hp2, hq2, hr1, hq0, hr2, hq1, hr0⟩
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet)
    have hpt : ∀ c₀ c₁ c₂ : K, IsOnConic ((S⁻¹)ᵀ * M₀ * S⁻¹) (c₀ • P₀ + c₁ • P₁ + c₂ • P₂) ↔
        IsOnConic M₀ ![c₀, c₁, c₂] := fun c₀ c₁ c₂ ↦ by
      rw [← hS, isOnConic_mulVec, show Sᵀ * ((S⁻¹)ᵀ * M₀ * S⁻¹) * S = M₀ by
        calc _ = (S⁻¹ * S)ᵀ * M₀ * (S⁻¹ * S) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = M₀ := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]]
    exact ⟨(S⁻¹)ᵀ * M₀ * S⁻¹, isSymm_conj hsym,
      by simpa using (hpt 1 0 0).not.mpr hp0, by simpa using (hpt 0 1 0).not.mpr hp1,
      by simpa using (hpt 0 0 1).not.mpr hp2, by simpa using (hpt 1 a₁ 0).mpr hq2,
      by simpa using (hpt 1 b₁ 0).mpr hr1, by simpa using (hpt 0 1 a₂).mpr hq0,
      by simpa using (hpt 0 1 b₂).mpr hr2, by simpa using (hpt a₃ 0 1).mpr hq1,
      by simpa using (hpt b₃ 0 1).mpr hr0⟩

/-- **Poncelet--Chasles Dual Triangle Conic Theorem**: if two triangles $(q_0, q_1, q_2)$ and
$(r_0, r_1, r_2)$ are inscribed in a nonsingular symmetric conic $M$ with
$\det[q_0, q_1, q_2] \ne 0$ and no $r_i$ on a sideline of $(q_0, q_1, q_2)$, then there exists a
nonsingular symmetric conic $N$ tangent to all six sidelines of both triangles. -/
theorem exists_symm_isTangentToConic_of_two_inscribed_triangles (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {q₀ q₁ q₂ r₀ r₁ r₂ : Fin 3 → K} (hqdet : Matrix.det ![q₀, q₁, q₂] ≠ 0)
    (hq₀ : IsOnConic M q₀) (hq₁ : IsOnConic M q₁) (hq₂ : IsOnConic M q₂)
    (hr₀ : IsOnConic M r₀) (hr₁ : IsOnConic M r₁) (hr₂ : IsOnConic M r₂)
    (h00 : dotProduct r₀ (q₁ ⨯₃ q₂) ≠ 0) (h01 : dotProduct r₀ (q₂ ⨯₃ q₀) ≠ 0)
    (h02 : dotProduct r₀ (q₀ ⨯₃ q₁) ≠ 0) (h10 : dotProduct r₁ (q₁ ⨯₃ q₂) ≠ 0)
    (h11 : dotProduct r₁ (q₂ ⨯₃ q₀) ≠ 0) (h12 : dotProduct r₁ (q₀ ⨯₃ q₁) ≠ 0)
    (h20 : dotProduct r₂ (q₁ ⨯₃ q₂) ≠ 0) (h21 : dotProduct r₂ (q₂ ⨯₃ q₀) ≠ 0)
    (h22 : dotProduct r₂ (q₀ ⨯₃ q₁) ≠ 0) :
    ∃ N : Matrix (Fin 3) (Fin 3) K, N.IsSymm ∧ N.det ≠ 0 ∧
      IsTangentToConic N (q₀ ⨯₃ q₁) ∧ IsTangentToConic N (q₁ ⨯₃ q₂) ∧
      IsTangentToConic N (q₂ ⨯₃ q₀) ∧ IsTangentToConic N (r₀ ⨯₃ r₁) ∧
      IsTangentToConic N (r₁ ⨯₃ r₂) ∧ IsTangentToConic N (r₂ ⨯₃ r₀) := by
  let S : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![q₀, q₁, q₂])ᵀ
  have hSdet : S.det ≠ 0 := by rw [Matrix.det_transpose]; exact hqdet
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  have hS : ∀ c₀ c₁ c₂ : K, S.mulVec ![c₀, c₁, c₂] = c₀ • q₀ + c₁ • q₁ + c₂ • q₂ :=
    mulVec_transpose_of_cols q₀ q₁ q₂
  let M' : Matrix (Fin 3) (Fin 3) K := Sᵀ * M * S
  have hs : ∀ i j, M' j i = M' i j := fun i j ↦ congrFun (congrFun (isSymm_conj hMsym) i) j
  have hM'00 : M' 0 0 = 0 := by
    simpa [M', isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using
      (isOnConic_mulVec M S ![1, 0, 0]).mp (by simpa [hS] using hq₀)
  have hM'11 : M' 1 1 = 0 := by
    simpa [M', isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using
      (isOnConic_mulVec M S ![0, 1, 0]).mp (by simpa [hS] using hq₁)
  have hM'22 : M' 2 2 = 0 := by
    simpa [M', isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using
      (isOnConic_mulVec M S ![0, 0, 1]).mp (by simpa [hS] using hq₂)
  let a := M' 1 2; let b := M' 0 2; let c := M' 0 1
  have habc : a * b * c ≠ 0 := right_ne_zero_of_mul <|
    (show M'.det = 2 * (a * b * c) by
      rw [det_fin_three, hM'00, hM'11, hM'22, hs 0 1, hs 0 2, hs 1 2]; ring) ▸
    det_conj_ne_zero hMdet hSdet
  have hSp : ∀ r : Fin 3 → K, S.mulVec (S⁻¹.mulVec r) = r := fun r ↦ by
    rw [mulVec_mulVec, hSSinv, one_mulVec]
  have hp_on : ∀ r : Fin 3 → K, IsOnConic M r →
      let p := S⁻¹.mulVec r; a * p 1 * p 2 + b * p 2 * p 0 + c * p 0 * p 1 = 0 := by
    intro r hr p
    have h : IsOnConic M' p := (isOnConic_mulVec M S p).mp (by rwa [hSp r])
    rw [isOnConic_iff] at h; simp only [mulVec, dotProduct, Fin.sum_univ_three] at h
    rw [hM'00, hM'11, hM'22, hs 0 1, hs 0 2, hs 1 2] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * (a * p 1 * p 2 + b * p 2 * p 0 +
      c * p 0 * p 1) = 0)).resolve_left h2
  have hcoord : ∀ r : Fin 3 → K,
      (S⁻¹.mulVec r) 0 * S.det = dotProduct r (q₁ ⨯₃ q₂) ∧
      (S⁻¹.mulVec r) 1 * S.det = dotProduct r (q₂ ⨯₃ q₀) ∧
      (S⁻¹.mulVec r) 2 * S.det = dotProduct r (q₀ ⨯₃ q₁) := fun r ↦ by
    have hadj : ∀ i : Fin 3, (S⁻¹.mulVec r) i * S.det = (S.adjugate.mulVec r) i := fun i ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, smul_eq_mul,
        mul_comm (S.det⁻¹), mul_assoc, inv_mul_cancel₀ hSdet, mul_one]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hadj]; simp [S, adjugate_fin_three, mulVec, dotProduct, cross_apply,
        Fin.sum_univ_three]; ring
  have hne : ∀ {x y : K}, x * S.det = y → y ≠ 0 → x ≠ 0 := fun hxy hy hx ↦
    hy (by rw [hx, zero_mul] at hxy; exact hxy.symm)
  let D := ponceletDualMatrix a b c (S⁻¹.mulVec r₀) (S⁻¹.mulVec r₁) (S⁻¹.mulVec r₂)
  have hDdet : D.det ≠ 0 := by
    rw [ponceletDualMatrix_det]
    have h3 : ∀ {x y z : K}, x ≠ 0 → y ≠ 0 → z ≠ 0 → x * y * z ≠ 0 := fun hx hy hz ↦
      mul_ne_zero (mul_ne_zero hx hy) hz
    exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 habc)) <| pow_ne_zero 2 <| h3
      (h3 (hne (hcoord r₀).1 h00) (hne (hcoord r₁).1 h10) (hne (hcoord r₂).1 h20))
      (h3 (hne (hcoord r₀).2.1 h01) (hne (hcoord r₁).2.1 h11) (hne (hcoord r₂).2.1 h21))
      (h3 (hne (hcoord r₀).2.2 h02) (hne (hcoord r₁).2.2 h12) (hne (hcoord r₂).2.2 h22))
  have hsides := isOnConic_ponceletDualMatrix_sides (hp_on r₀ hr₀) (hp_on r₁ hr₁) (hp_on r₂ hr₂)
  have htan : ∀ u v : Fin 3 → K, IsOnConic D (u ⨯₃ v) →
      IsTangentToConic ((S⁻¹)ᵀ * D.adjugate * S⁻¹) ((S.mulVec u) ⨯₃ (S.mulVec v)) := fun u v h ↦
    isTangentToConic_push_cross hSdet ((isTangentToConic_adjugate_iff hDdet _).mpr h)
  refine ⟨(S⁻¹)ᵀ * D.adjugate * S⁻¹, isSymm_conj (ponceletDualMatrix_isSymm _ _ _ _ _ _).adjugate,
    det_conj_ne_zero (det_adjugate_ne_zero hDdet) (det_inv_ne_zero hSdet), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hS] using htan ![1, 0, 0] ![0, 1, 0]
      (by convert hsides.2.2.1 using 1; ext i; fin_cases i <;> simp [cross_apply])
  · simpa [hS] using htan ![0, 1, 0] ![0, 0, 1]
      (by convert hsides.1 using 1; ext i; fin_cases i <;> simp [cross_apply])
  · simpa [hS] using htan ![0, 0, 1] ![1, 0, 0]
      (by convert hsides.2.1 using 1; ext i; fin_cases i <;> simp [cross_apply])
  · rw [← hSp r₀, ← hSp r₁]; exact htan _ _ hsides.2.2.2.1
  · rw [← hSp r₁, ← hSp r₂]; exact htan _ _ hsides.2.2.2.2.1
  · rw [← hSp r₂, ← hSp r₀]; exact htan _ _ hsides.2.2.2.2.2

/-- **Carnot Dual Triangle Conic Theorem** on the reference triangle. -/
theorem exists_symm_isTangentToConic_carnot (h2 : (2 : K) ≠ 0)
    {a₁ b₁ a₂ b₂ a₃ b₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hab₃ : a₃ ≠ b₃)
    (hprod : a₁ * b₁ * a₂ * b₂ * a₃ * b₃ = 1)
    (hMdet : (carnotConicMatrix a₁ b₁ a₂ b₂ a₃ b₃).det ≠ 0) (hqdet : 1 + a₁ * a₂ * a₃ ≠ 0)
    (hf₀ : 1 + a₁ * a₂ * b₃ ≠ 0) (hf₁ : 1 + a₂ * a₃ * b₁ ≠ 0) (hf₂ : 1 + a₃ * a₁ * b₂ ≠ 0) :
    let q₀ : Fin 3 → K := ![0, 1, a₂]; let q₁ : Fin 3 → K := ![a₃, 0, 1]
    let q₂ : Fin 3 → K := ![1, a₁, 0]; let r₀ : Fin 3 → K := ![b₃, 0, 1]
    let r₁ : Fin 3 → K := ![1, b₁, 0]; let r₂ : Fin 3 → K := ![0, 1, b₂]
    ∃ N : Matrix (Fin 3) (Fin 3) K, N.IsSymm ∧ N.det ≠ 0 ∧
      IsTangentToConic N (q₀ ⨯₃ q₁) ∧ IsTangentToConic N (q₁ ⨯₃ q₂) ∧
      IsTangentToConic N (q₂ ⨯₃ q₀) ∧ IsTangentToConic N (r₀ ⨯₃ r₁) ∧
      IsTangentToConic N (r₁ ⨯₃ r₂) ∧ IsTangentToConic N (r₂ ⨯₃ r₀) := by
  intro q₀ q₁ q₂ r₀ r₁ r₂
  refine exists_symm_isTangentToConic_of_two_inscribed_triangles h2
    (carnotConicMatrix_isSymm a₁ b₁ a₂ b₂ a₃ b₃) hMdet
    (by rw [det_vec3]; simp only [q₀, q₁, q₂, Matrix.cons_val]; exact fun h ↦ hqdet
          (by linear_combination h))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [q₀, q₁, q₂, r₀, r₁, r₂, isOnConic_iff, carnotConicMatrix_def, cross_apply, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  · ring
  · linear_combination -2 * hprod
  · ring
  · linear_combination -2 * hprod
  · ring
  · ring
  · exact fun h ↦ mul_ne_zero ha₁ (sub_ne_zero.mpr hab₃) (by linear_combination h)
  · exact fun h ↦ hf₀ (by linear_combination h)
  · exact fun h ↦ sub_ne_zero.mpr hab₃.symm (by linear_combination h)
  · exact fun h ↦ sub_ne_zero.mpr hab₁.symm (by linear_combination h)
  · exact fun h ↦ mul_ne_zero ha₂ (sub_ne_zero.mpr hab₁) (by linear_combination h)
  · exact fun h ↦ hf₁ (by linear_combination h)
  · exact fun h ↦ hf₂ (by linear_combination h)
  · exact fun h ↦ sub_ne_zero.mpr hab₂.symm (by linear_combination h)
  · exact fun h ↦ mul_ne_zero ha₃ (sub_ne_zero.mpr hab₂) (by linear_combination h)

/-- **Carnot Dual Triangle Conic Theorem** on an arbitrary nondegenerate triangle
$(P_0, P_1, P_2)$. -/
theorem exists_symm_isTangentToConic_carnot_triangle (h2 : (2 : K) ≠ 0)
    {P₀ P₁ P₂ : Fin 3 → K} (hP : Matrix.det ![P₀, P₁, P₂] ≠ 0)
    {a₁ b₁ a₂ b₂ a₃ b₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hab₃ : a₃ ≠ b₃)
    (hprod : a₁ * b₁ * a₂ * b₂ * a₃ * b₃ = 1)
    (hMdet : (carnotConicMatrix a₁ b₁ a₂ b₂ a₃ b₃).det ≠ 0) (hqdet : 1 + a₁ * a₂ * a₃ ≠ 0)
    (hf₀ : 1 + a₁ * a₂ * b₃ ≠ 0) (hf₁ : 1 + a₂ * a₃ * b₁ ≠ 0) (hf₂ : 1 + a₃ * a₁ * b₂ ≠ 0) :
    let q₀ := P₁ + a₂ • P₂; let q₁ := a₃ • P₀ + P₂; let q₂ := P₀ + a₁ • P₁
    let r₀ := b₃ • P₀ + P₂; let r₁ := P₀ + b₁ • P₁; let r₂ := P₁ + b₂ • P₂
    ∃ N : Matrix (Fin 3) (Fin 3) K, N.IsSymm ∧ N.det ≠ 0 ∧
      IsTangentToConic N (q₀ ⨯₃ q₁) ∧ IsTangentToConic N (q₁ ⨯₃ q₂) ∧
      IsTangentToConic N (q₂ ⨯₃ q₀) ∧ IsTangentToConic N (r₀ ⨯₃ r₁) ∧
      IsTangentToConic N (r₁ ⨯₃ r₂) ∧ IsTangentToConic N (r₂ ⨯₃ r₀) := by
  intro q₀ q₁ q₂ r₀ r₁ r₂
  obtain ⟨N₀, hN₀sym, hN₀det, ht1, ht2, ht3, ht4, ht5, ht6⟩ :=
    exists_symm_isTangentToConic_carnot h2 ha₁ ha₂ ha₃ hab₁ hab₂ hab₃ hprod hMdet hqdet hf₀ hf₁ hf₂
  let S : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![P₀, P₁, P₂])ᵀ
  have hSdet : S.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
  have hS : ∀ c₀ c₁ c₂ : K, S.mulVec ![c₀, c₁, c₂] = c₀ • P₀ + c₁ • P₁ + c₂ • P₂ :=
    mulVec_transpose_of_cols P₀ P₁ P₂
  exact ⟨(S⁻¹)ᵀ * N₀ * S⁻¹, isSymm_conj hN₀sym, det_conj_ne_zero hN₀det (det_inv_ne_zero hSdet),
    by simpa [q₀, q₁, hS] using isTangentToConic_push_cross hSdet ht1,
    by simpa [q₁, q₂, hS] using isTangentToConic_push_cross hSdet ht2,
    by simpa [q₂, q₀, hS] using isTangentToConic_push_cross hSdet ht3,
    by simpa [r₀, r₁, hS] using isTangentToConic_push_cross hSdet ht4,
    by simpa [r₁, r₂, hS] using isTangentToConic_push_cross hSdet ht5,
    by simpa [r₂, r₀, hS] using isTangentToConic_push_cross hSdet ht6⟩

end FieldResults

section VeroneseCommRing
variable {K : Type*} [CommRing K]

/-- The planar Veronese embedding $(s, t) \mapsto (s^2, s t, t^2)$ parametrizing $x z = y^2$. -/
def veronese (s t : K) : Fin 3 → K := ![s ^ 2, s * t, t ^ 2]

theorem veronese_def (s t : K) : veronese s t = ![s ^ 2, s * t, t ^ 2] := by rfl

@[simp, grind =] theorem veronese_zero (s t : K) : veronese s t 0 = s ^ 2 := by rfl

@[simp, grind =] theorem veronese_one (s t : K) : veronese s t 1 = s * t := by rfl

@[simp, grind =] theorem veronese_two (s t : K) : veronese s t 2 = t ^ 2 := by rfl

/-- Symmetric matrix defining the standard Veronese conic $2(x z - y^2) = 0$. -/
def veroneseConicMatrix : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![0, 0, 1], ![0, -2, 0], ![1, 0, 0]]

theorem veroneseConicMatrix_def :
    (veroneseConicMatrix : Matrix (Fin 3) (Fin 3) K) =
      Matrix.of ![![0, 0, 1], ![0, -2, 0], ![1, 0, 0]] := by rfl

/-- The standard Veronese conic matrix `veroneseConicMatrix` is symmetric. -/
theorem veroneseConicMatrix_isSymm : (veroneseConicMatrix : Matrix (Fin 3) (Fin 3) K).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The standard Veronese conic matrix has determinant `2`. -/
theorem veroneseConicMatrix_det : (veroneseConicMatrix : Matrix (Fin 3) (Fin 3) K).det = 2 := by
  rw [veroneseConicMatrix_def, det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Every Veronese image point `(s^2, s*t, t^2)` lies on `veroneseConicMatrix`. -/
theorem isOnConic_veroneseConicMatrix_veronese (s t : K) :
    IsOnConic (veroneseConicMatrix : Matrix (Fin 3) (Fin 3) K) (veronese s t) := by
  simp only [isOnConic_iff, veroneseConicMatrix_def, veronese_def, mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; ring

private lemma crossProduct_veronese (s₁ t₁ s₂ t₂ : K) :
    veronese s₁ t₁ ⨯₃ veronese s₂ t₂ =
      (s₁ * t₂ - t₁ * s₂) • ![t₁ * t₂, -(s₁ * t₂ + t₁ * s₂), s₁ * s₂] := by
  ext i; fin_cases i <;> simp [veronese_def, cross_apply] <;> ring

/-- **Veronese Pascal Identity**: for any six points $A_i = (s_i^2, s_i t_i, t_i^2)$ on the
Veronese conic over a commutative ring $K$, opposite-side intersections are collinear. -/
theorem pascal_veronese (s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ : K) :
    let A₁ := veronese s₁ t₁; let A₂ := veronese s₂ t₂; let A₃ := veronese s₃ t₃
    let A₄ := veronese s₄ t₄; let A₅ := veronese s₅ t₅; let A₆ := veronese s₆ t₆
    Matrix.det ![(A₁ ⨯₃ A₂) ⨯₃ (A₄ ⨯₃ A₅),
      (A₂ ⨯₃ A₃) ⨯₃ (A₅ ⨯₃ A₆), (A₃ ⨯₃ A₄) ⨯₃ (A₆ ⨯₃ A₁)] = 0 := by
  dsimp only; simp only [crossProduct_veronese, map_smul, LinearMap.smul_apply, smul_smul]
  rw [det_smul_rows]
  suffices h : Matrix.det
      ![![t₁ * t₂, -(s₁ * t₂ + t₁ * s₂), s₁ * s₂] ⨯₃ ![t₄ * t₅, -(s₄ * t₅ + t₄ * s₅), s₄ * s₅],
        ![t₂ * t₃, -(s₂ * t₃ + t₂ * s₃), s₂ * s₃] ⨯₃ ![t₅ * t₆, -(s₅ * t₆ + t₅ * s₆), s₅ * s₆],
        ![t₃ * t₄, -(s₃ * t₄ + t₃ * s₄), s₃ * s₄] ⨯₃ ![t₆ * t₁, -(s₆ * t₁ + t₆ * s₁), s₆ * s₁]] =
      0 by rw [h, mul_zero]
  rw [det_vec3]; simp only [cross_apply, Matrix.cons_val]; ring

end VeroneseCommRing

section FieldPascalBrianchon
variable {K : Type*} [Field K]

/-- Every point on `veroneseConicMatrix` over a field with $(2 : K) \ne 0$ is a scalar multiple of
`veronese s t`. -/
theorem exists_smul_veronese_of_isOnConic (h2 : (2 : K) ≠ 0) {p : Fin 3 → K}
    (hp : IsOnConic (veroneseConicMatrix : Matrix (Fin 3) (Fin 3) K) p) :
    ∃ c s t : K, p = c • veronese s t := by
  have hq : p 0 * p 2 - p 1 ^ 2 = 0 := by
    simp only [isOnConic_iff, veroneseConicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val] at hp
    exact (mul_eq_zero.mp (by linear_combination hp :
      2 * (p 0 * p 2 - p 1 ^ 2) = 0)).resolve_left h2
  by_cases h0 : p 0 = 0
  · have h1 : p 1 = 0 :=
      sq_eq_zero_iff.mp (by rw [h0, zero_mul, zero_sub, neg_eq_zero] at hq; exact hq)
    exact ⟨p 2, 0, 1, by ext i; fin_cases i <;> simp [veronese_def, h0, h1]⟩
  · refine ⟨(p 0)⁻¹, p 0, p 1, by ext i; fin_cases i <;>
      simp [veronese_def, sq, inv_mul_cancel_left₀ h0, ← sub_eq_zero.mp hq]⟩

/-- Projective normalization of any nonsingular symmetric conic $M$ carrying a nonzero isotropic
vector $e$ over a field with $(2 : K) \ne 0$. -/
theorem exists_congruence_veroneseConic (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {e : Fin 3 → K} (he0 : e ≠ 0) (he : IsOnConic M e) :
    ∃ (P : Matrix (Fin 3) (Fin 3) K) (μ : K),
      P.det ≠ 0 ∧ μ ≠ 0 ∧ Pᵀ * M * P = μ • veroneseConicMatrix := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → K, dotProduct v (M.mulVec e) ≠ 0 := by
    have ⟨i, hi⟩ : ∃ i : Fin 3, (M.mulVec e) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact he0 (mulVec_eq_zero_of_det_ne_zero hMdet (funext hall))
    exact ⟨Pi.single i 1, by simpa [dotProduct, Pi.single_apply] using hi⟩
  let α := dotProduct v (M.mulVec e); let β := 2 * α ^ 2
  let f : Fin 3 → K := (2 * α) • v - (dotProduct v (M.mulVec v)) • e
  have hβ : β ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hv)
  have hef : dotProduct e (M.mulVec f) = β := by
    simp only [f, β, α, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      isOnConic_iff.mp he, mul_zero, sub_zero]; rw [dot_symm_mulVec hMsym e v]; ring
  have hff : dotProduct f (M.mulVec f) = 0 := by
    simp only [f, α, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, isOnConic_iff.mp he, mul_zero, sub_zero]
    rw [dot_symm_mulVec hMsym e v]; ring
  let w : Fin 3 → K := (M.mulVec e) ⨯₃ (M.mulVec f)
  have hew : dotProduct e (M.mulVec w) = 0 := by
    rw [dot_symm_mulVec hMsym e w, dotProduct_comm]; exact dot_self_cross _ _
  have hfw : dotProduct f (M.mulVec w) = 0 := by
    rw [dot_symm_mulVec hMsym f w, dotProduct_comm]; exact dot_cross_self _ _
  have hcomb : ∀ c₀ c₁ c₂ : K, c₀ • e + c₁ • w + c₂ • f = 0 → c₀ = 0 ∧ c₂ = 0 := fun c₀ c₁ c₂ h ↦
    ⟨by have hd := congrArg (fun x ↦ dotProduct x (M.mulVec f)) h
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hff,
          dot_symm_mulVec hMsym w f, hfw, hef, mul_zero, add_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_right hβ,
     by have hd := congrArg (fun x ↦ dotProduct x (M.mulVec e)) h
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
          isOnConic_iff.mp he, dot_symm_mulVec hMsym w e, hew, dot_symm_mulVec hMsym f e,
          hef, mul_zero, zero_add] at hd
        exact (mul_eq_zero.mp hd).resolve_right hβ⟩
  have hw0 : w ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    exact fun c₁ c₂ hlin ↦ hcomb c₁ 0 c₂ (by
      rw [zero_smul, add_zero]
      exact mulVec_eq_zero_of_det_ne_zero hMdet (by simpa [mulVec_add, mulVec_smul] using hlin))
  let Q : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![e, w, f])ᵀ
  have hQdet : Q.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨c, hc0, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlin : c 0 • e + c 1 • w + c 2 • f = 0 := by
      rw [← mulVec_transpose_of_cols e w f (c 0) (c 1) (c 2),
        show ![c 0, c 1, c 2] = c by ext i; fin_cases i <;> rfl]; exact hQc
    obtain ⟨hc0', hc2'⟩ := hcomb (c 0) (c 1) (c 2) hlin
    have hc1' : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0', hc2'] using hlin)).resolve_right hw0
    exact hc0 (by ext i; fin_cases i <;> assumption)
  let γ := dotProduct w (M.mulVec w)
  have hQMQ : Qᵀ * M * Q = Matrix.of ![![0, 0, β], ![0, γ, 0], ![β, 0, 0]] := by
    have hentry : ∀ i j : Fin 3, (Qᵀ * M * Q) i j =
        dotProduct (![e, w, f] i) (M.mulVec (![e, w, f] j)) := fun i j ↦ by
      change ((Matrix.of ![e, w, f] * M) * (Matrix.of ![e, w, f])ᵀ) i j = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mulVec, dotProduct,
        Fin.sum_univ_three]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hentry, isOnConic_iff.mp he, hew, hef, dot_symm_mulVec hMsym w e,
        dot_symm_mulVec hMsym w f, dot_symm_mulVec hMsym f e, hfw, hff, γ]
  have hγ : γ ≠ 0 := right_ne_zero_of_mul <| neg_ne_zero.mp <|
    (show (Qᵀ * M * Q).det = -(β ^ 2 * γ) by
      rw [hQMQ, det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring) ▸
    det_conj_ne_zero hMdet hQdet
  let D : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, 1, -(γ / (2 * β))]
  refine ⟨Q * D, -(γ / 2), ?_, neg_ne_zero.mpr (div_ne_zero hγ h2), ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    simp only [Fin.prod_univ_three, Matrix.cons_val, one_mul]
    exact mul_ne_zero hQdet (neg_ne_zero.mpr (div_ne_zero hγ (mul_ne_zero h2 hβ)))
  · calc (Q * D)ᵀ * M * (Q * D) = Dᵀ * (Qᵀ * M * Q) * D := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(γ / 2) • veroneseConicMatrix := by
          rw [hQMQ]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, veroneseConicMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

/-- **Pascal's Theorem**: for any nonsingular symmetric conic $M$ over a field $K$ with
$(2 : K) \ne 0$ and any six points $A_1, \dots, A_6 \in K^3$ on $M$, the three intersections of
opposite sides of $(A_1, \dots, A_6)$ are collinear. -/
theorem pascal_theorem (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {A₁ A₂ A₃ A₄ A₅ A₆ : Fin 3 → K}
    (h₁ : IsOnConic M A₁) (h₂ : IsOnConic M A₂) (h₃ : IsOnConic M A₃)
    (h₄ : IsOnConic M A₄) (h₅ : IsOnConic M A₅) (h₆ : IsOnConic M A₆) :
    Matrix.det ![(A₁ ⨯₃ A₂) ⨯₃ (A₄ ⨯₃ A₅),
      (A₂ ⨯₃ A₃) ⨯₃ (A₅ ⨯₃ A₆), (A₃ ⨯₃ A₄) ⨯₃ (A₆ ⨯₃ A₁)] = 0 := by
  by_cases hA₁ : A₁ = 0
  · subst hA₁; rw [det_vec3]; simp
  · obtain ⟨P, μ, hPdet, hμ, hPeq⟩ := exists_congruence_veroneseConic h2 hMsym hMdet hA₁ h₁
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
    have hpar : ∀ A : Fin 3 → K, IsOnConic M A → ∃ c s t : K, A = c • P.mulVec (veronese s t) :=
      fun A hA ↦ by
        have hPB : P.mulVec (P⁻¹.mulVec A) = A := by rw [mulVec_mulVec, hPPinv, one_mulVec]
        have h' := (isOnConic_mulVec M P (P⁻¹.mulVec A)).mp (by rwa [hPB])
        rw [hPeq] at h'
        obtain ⟨c, s, t, hB⟩ := exists_smul_veronese_of_isOnConic h2
          ((isOnConic_smul_matrix_iff hμ).mp h')
        exact ⟨c, s, t, by rw [← hPB, hB, mulVec_smul]⟩
    obtain ⟨c₁, s₁, t₁, rfl⟩ := hpar A₁ h₁; obtain ⟨c₂, s₂, t₂, rfl⟩ := hpar A₂ h₂
    obtain ⟨c₃, s₃, t₃, rfl⟩ := hpar A₃ h₃; obtain ⟨c₄, s₄, t₄, rfl⟩ := hpar A₄ h₄
    obtain ⟨c₅, s₅, t₅, rfl⟩ := hpar A₅ h₅; obtain ⟨c₆, s₆, t₆, rfl⟩ := hpar A₆ h₆
    simp only [map_smul, LinearMap.smul_apply, smul_smul, double_crossProduct_mulVec]
    rw [det_smul_rows, det_mulVec_rows, pascal_veronese, mul_zero, mul_zero]

/-- **Brianchon's Theorem**: for any nonsingular symmetric conic $M$ over a field $K$ with
$(2 : K) \ne 0$ and any six tangent lines $L_1, \dots, L_6 \in K^3$ to $M$, the three main
diagonals joining opposite vertices of the circumscribed hexagon are concurrent. -/
theorem brianchon_theorem (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {L₁ L₂ L₃ L₄ L₅ L₆ : Fin 3 → K}
    (h₁ : IsTangentToConic M L₁) (h₂ : IsTangentToConic M L₂) (h₃ : IsTangentToConic M L₃)
    (h₄ : IsTangentToConic M L₄) (h₅ : IsTangentToConic M L₅) (h₆ : IsTangentToConic M L₆) :
    Matrix.det ![(L₁ ⨯₃ L₂) ⨯₃ (L₄ ⨯₃ L₅),
      (L₂ ⨯₃ L₃) ⨯₃ (L₅ ⨯₃ L₆), (L₃ ⨯₃ L₄) ⨯₃ (L₆ ⨯₃ L₁)] = 0 :=
  pascal_theorem h2 hMsym.adjugate (det_adjugate_ne_zero hMdet) h₁ h₂ h₃ h₄ h₅ h₆

end FieldPascalBrianchon

section Witnesses

private def unitCircleRat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

private lemma unitCircleRat_isSymm : unitCircleRat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma unitCircleRat_det : unitCircleRat.det ≠ 0 := by
  rw [unitCircleRat, det_fin_three]; norm_num

private lemma unitCircleRat_adjugate :
    unitCircleRat.adjugate = Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitCircleRat, adjugate_fin_three]

/-- Non-vacuity and non-tautology witness for `IsOnConic` over $\mathbb{Q}$. -/
theorem exists_isOnConic_and_not_rat :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℚ) (p q : Fin 3 → ℚ),
      M.IsSymm ∧ M.det ≠ 0 ∧ IsOnConic M p ∧ ¬ IsOnConic M q := by
  refine ⟨unitCircleRat, ![1, 0, 1], ![0, 0, 1], unitCircleRat_isSymm, unitCircleRat_det,
    ?_, ?_⟩ <;> simp [unitCircleRat, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]

/-- Non-vacuity and non-tautology witness for `IsTangentToConic` over $\mathbb{Q}$. -/
theorem exists_isTangentToConic_and_not_rat :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℚ) (l₁ l₂ : Fin 3 → ℚ),
      M.IsSymm ∧ M.det ≠ 0 ∧ IsTangentToConic M l₁ ∧ ¬ IsTangentToConic M l₂ := by
  refine ⟨unitCircleRat, ![1, 0, -1], ![0, 0, 1], unitCircleRat_isSymm, unitCircleRat_det,
    ?_, ?_⟩ <;>
    (rw [isTangentToConic_iff, unitCircleRat_adjugate]
     simp [mulVec, dotProduct, Fin.sum_univ_three])

/-- Concrete positive Carnot and Poncelet dual-conic witness over $\mathbb{Q}$ for
$(a_1, b_1, a_2, b_2, a_3, b_3) = (1, 2, 1, 3, 1, 1/6)$. -/
theorem carnot_witness_rat :
    (∃ M : Matrix (Fin 3) (Fin 3) ℚ, M.IsSymm ∧
      ¬ IsOnConic M ![1, 0, 0] ∧ ¬ IsOnConic M ![0, 1, 0] ∧ ¬ IsOnConic M ![0, 0, 1] ∧
      IsOnConic M ![1, 1, 0] ∧ IsOnConic M ![1, 2, 0] ∧ IsOnConic M ![0, 1, 1] ∧
      IsOnConic M ![0, 1, 3] ∧ IsOnConic M ![1, 0, 1] ∧ IsOnConic M ![(1 : ℚ) / 6, 0, 1]) ∧
    (∃ N : Matrix (Fin 3) (Fin 3) ℚ, N.IsSymm ∧ N.det ≠ 0 ∧
      IsTangentToConic N ((![0, 1, 1] : Fin 3 → ℚ) ⨯₃ ![1, 0, 1]) ∧
      IsTangentToConic N ((![1, 0, 1] : Fin 3 → ℚ) ⨯₃ ![1, 1, 0]) ∧
      IsTangentToConic N ((![1, 1, 0] : Fin 3 → ℚ) ⨯₃ ![0, 1, 1]) ∧
      IsTangentToConic N ((![(1 : ℚ) / 6, 0, 1] : Fin 3 → ℚ) ⨯₃ ![1, 2, 0]) ∧
      IsTangentToConic N ((![1, 2, 0] : Fin 3 → ℚ) ⨯₃ ![0, 1, 3]) ∧
      IsTangentToConic N ((![0, 1, 3] : Fin 3 → ℚ) ⨯₃ ![(1 : ℚ) / 6, 0, 1])) := by
  refine ⟨(exists_symm_isOnConic_carnot_iff (K := ℚ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mpr ?_,
    exists_symm_isTangentToConic_carnot (K := ℚ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [carnotConicMatrix_def, det_fin_three]; norm_num) ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- Concrete negative Carnot witness over $\mathbb{Q}$ with product $2 \ne 1$. -/
theorem not_exists_symm_isOnConic_carnot_counterexample_rat :
    ¬ ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M.IsSymm ∧
      ¬ IsOnConic M ![1, 0, 0] ∧ ¬ IsOnConic M ![0, 1, 0] ∧ ¬ IsOnConic M ![0, 0, 1] ∧
      IsOnConic M ![1, 1, 0] ∧ IsOnConic M ![1, 2, 0] ∧ IsOnConic M ![0, 1, 1] ∧
      IsOnConic M ![0, 1, 3] ∧ IsOnConic M ![1, 0, 1] ∧ IsOnConic M ![(1 : ℚ) / 3, 0, 1] := by
  rw [exists_symm_isOnConic_carnot_iff (K := ℚ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Concrete Pascal hexagon witness over $\mathbb{Q}$ on $x^2 + y^2 - z^2 = 0$. -/
theorem pascal_unitCircle_witness_rat :
    let A₁ : Fin 3 → ℚ := ![1, 0, 1]; let A₂ : Fin 3 → ℚ := ![4, 3, 5]
    let A₃ : Fin 3 → ℚ := ![0, 1, 1]; let A₄ : Fin 3 → ℚ := ![-1, 0, 1]
    let A₅ : Fin 3 → ℚ := ![0, -1, 1]; let A₆ : Fin 3 → ℚ := ![3, -4, 5]
    Matrix.det ![(A₁ ⨯₃ A₂) ⨯₃ (A₄ ⨯₃ A₅),
      (A₂ ⨯₃ A₃) ⨯₃ (A₅ ⨯₃ A₆), (A₃ ⨯₃ A₄) ⨯₃ (A₆ ⨯₃ A₁)] = 0 := by
  refine pascal_theorem (M := unitCircleRat) (by norm_num) unitCircleRat_isSymm
    unitCircleRat_det ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [unitCircleRat, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val]; norm_num)

/-- Concrete Brianchon hexagon witness over $\mathbb{Q}$ on $x^2 + y^2 - z^2 = 0$. -/
theorem brianchon_unitCircle_witness_rat :
    let L₁ : Fin 3 → ℚ := ![1, 0, -1]; let L₂ : Fin 3 → ℚ := ![4, 3, -5]
    let L₃ : Fin 3 → ℚ := ![0, 1, -1]; let L₄ : Fin 3 → ℚ := ![-1, 0, -1]
    let L₅ : Fin 3 → ℚ := ![0, -1, -1]; let L₆ : Fin 3 → ℚ := ![3, -4, -5]
    Matrix.det ![(L₁ ⨯₃ L₂) ⨯₃ (L₄ ⨯₃ L₅),
      (L₂ ⨯₃ L₃) ⨯₃ (L₅ ⨯₃ L₆), (L₃ ⨯₃ L₄) ⨯₃ (L₆ ⨯₃ L₁)] = 0 := by
  refine brianchon_theorem (M := unitCircleRat) (by norm_num) unitCircleRat_isSymm
    unitCircleRat_det ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [isTangentToConic_iff, unitCircleRat_adjugate]
     simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
     norm_num)

end Witnesses

end EuclideanGeometry
