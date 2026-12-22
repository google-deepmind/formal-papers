module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Oblique Orthogonal Projections, Restricted Riesz Inverses, and GenEO Thresholds

Finite-dimensional subspace-projection and generalized matrix-pencil spectral truncation theory for
local symmetric positive-definite matrices `B : Matrix m m ℝ` and symmetric matrices
`M : Matrix m m ℝ`:

1. **`B`-orthogonal subspace complements, oblique projections, and restricted Riesz inverses**:
   right `B`-orthogonal complement `bilinOrthogonal B G = {u | ∀ v ∈ G, u ⬝ᵥ (B *ᵥ v) = 0}`,
   direct-sum complementarity `IsCompl G (bilinOrthogonal B G)`, oblique projection matrix
   `bilinOrthProj hB G` (`ξ₀² = ξ₀`, `B * ξ₀ = ξ₀ᵀ * B`, `B`-Pythagorean identity, `B`-energy
   contractions, and full-column-rank basis representation `Z * (Zᵀ * B * Z)⁻¹ * Zᵀ * B`),
   restricted Euclidean Riesz isomorphism `restrictedBilinEquiv hB G : G^{\perp_B} ≃ₗ[ℝ]
   G^{\perp_B}`, and explicit projected inverse `restrictedBilinPinv hB G = (1 - ξ₀) * B⁻¹`.
2. **Guarded pencil Rayleigh maximum (`Matrix.pencilMaxRayleigh`)**: guarded supremum over `v ≠ 0`
   handling both empty and nonempty index sets, nonnegativity and universal quadratic upper bound
   for `M.PosSemidef`, exact `sSup (Set.range d)` identification and unit-`B`-norm eigenpair
   attainment on `[Nonempty m]` for `M.IsSymm`.
3. **Basis-free spectral threshold subspaces and GenEO projector**: canonical subspaces
   `pencilUpperSubspace M B τ` and `pencilLowerSubspace M B τ`, independence of the choice of
   `B`-orthonormal pencil eigenbasis `(V, d)`, `B`-orthogonality identity `W_τ = V_τ^{\perp_B}`,
   direct-sum complementarity, oblique spectral projector `pencilThresholdProj hB hM τ` with
   outer-product expansion `∑_{τ < d_k} v_k (B v_k)ᵀ`, Dolean–Jolivet–Nataf spectral truncation
   bound `((1 - π_τ) u)ᵀ M ((1 - π_τ) u) ≤ τ (uᵀ B u)` for `τ ≥ 0`, and non-diagonal `Fin 2`
   witnesses plus negative-threshold (`τ < 0`) sharpness counterexamples.

## Main declarations

- **`B`-orthogonal complements, oblique projections, & restricted Riesz inverses**:
  `Matrix.bilinOrthogonal`, `Matrix.disjoint_bilinOrthogonal`, `Matrix.isCompl_bilinOrthogonal`,
  `Matrix.bilinOrthProj`, `Matrix.bilinOrthProj_mulVec_mem`,
  `Matrix.one_sub_bilinOrthProj_mulVec_mem`, `Matrix.bilinOrthProj_mulVec_of_mem`,
  `Matrix.bilinOrthProj_mulVec_eq_zero_iff`, `Matrix.bilinOrthProj_mul_self`,
  `Matrix.mul_bilinOrthProj_eq_transpose_mul`,
  `Matrix.one_sub_bilinOrthProj_transpose_mul`, `Matrix.bilinOrthProj_pythagorean`,
  `Matrix.bilinOrthProj_energy_le`, `Matrix.one_sub_bilinOrthProj_energy_le`,
  `Matrix.bilinOrthProj_eq_basis_formula`, `Matrix.restrictedBilinEquiv`,
  `Matrix.restrictedBilinEquiv_dotProduct`, `Matrix.eq_restrictedBilinEquiv_of_dotProduct`,
  `Matrix.restrictedBilinPinv`, `Matrix.restrictedBilinPinv_mulVec_mem`,
  `Matrix.restrictedBilinEquiv_restrictedBilinPinv`,
  `Matrix.restrictedBilinEquiv_symm_apply`.
- **Guarded pencil Rayleigh maximum & basis-free threshold projector**:
  `Matrix.pencilMaxRayleigh`, `Matrix.pencilMaxRayleigh_nonneg_of_posSemidef`,
  `Matrix.dotProduct_mulVec_le_pencilMaxRayleigh_of_posSemidef`,
  `Matrix.IsPencilEigenbasis.pencilMaxRayleigh_eq_sSup_range`,
  `Matrix.dotProduct_mulVec_le_pencilMaxRayleigh`,
  `Matrix.exists_isPencilEigenpair_pencilMaxRayleigh`,
  `Matrix.pencilUpperSubspace`, `Matrix.pencilLowerSubspace`,
  `Matrix.IsPencilEigenbasis.pencilUpperSubspace_eq_span`,
  `Matrix.IsPencilEigenbasis.pencilLowerSubspace_eq_span`,
  `Matrix.pencilLowerSubspace_eq_bilinOrthogonal`,
  `Matrix.isCompl_pencilUpperSubspace_pencilLowerSubspace`,
  `Matrix.pencilThresholdProj`, `Matrix.pencilThresholdProj_eq_bilinOrthProj`,
  `Matrix.IsPencilEigenbasis.pencilThresholdProj_eq_sum_vecMulVec`,
  `Matrix.dotProduct_one_sub_pencilThresholdProj_mulVec_le`,
  `Matrix.exists_bilinOrthProj_and_pencilThreshold_nondiag_fin_two`,
  `Matrix.exists_not_pencilThreshold_bound_of_neg`.

## References

* Niall Bootland, Victorita Dolean, Frédéric Nataf, Pierre-Henri Tournier, *A robust and
  adaptive GenEO-type domain decomposition preconditioner for $\mathbf{H}(\mathbf{curl})$
  problems in three-dimensional general topologies*, arXiv:2311.18783 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis IsPencilEigenpair isPencilEigenbasis_iff
  isPencilEigenpair_iff)

/-! ### 1. `B`-Orthogonal Complements, Oblique Projections, and Restricted Riesz Inverses -/

section BilinOrthogonalGeneral

private lemma dotProduct_mulVec_transpose {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) : (M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose,
    transpose_transpose, dotProduct_comm]

private lemma matrix_eq_of_forall_mulVec {p q : Type*} [Fintype q] {X Y : Matrix p q ℝ}
    (h : ∀ u : q → ℝ, X *ᵥ u = Y *ᵥ u) : X = Y := by
  classical
  ext i j
  simpa [mulVec_single_one] using congr_fun (h (Pi.single j 1)) i

private lemma matrix_eq_of_forall_dotProduct_mulVec {p q : Type*} [Fintype p] [Fintype q]
    {X Y : Matrix p q ℝ} (h : ∀ (u : p → ℝ) (v : q → ℝ), u ⬝ᵥ (X *ᵥ v) = u ⬝ᵥ (Y *ᵥ v)) :
    X = Y := by
  classical
  ext i j
  simpa [mulVec_single_one] using h (Pi.single i 1) (Pi.single j 1)

/-- The **right `B`-orthogonal complement** `{u | ∀ v ∈ G, u ⬝ᵥ (B *ᵥ v) = 0}` of a submodule
`G : Submodule R (m → R)` with respect to `B : Matrix m m R`. -/
def bilinOrthogonal {m R : Type*} [Fintype m] [Semiring R]
    (B : Matrix m m R) (G : Submodule R (m → R)) : Submodule R (m → R) where
  carrier := { u | ∀ v ∈ G, u ⬝ᵥ (B *ᵥ v) = 0 }
  add_mem' hu₁ hu₂ v hv := by rw [add_dotProduct, hu₁ v hv, hu₂ v hv, add_zero]
  zero_mem' v _ := zero_dotProduct _
  smul_mem' c u hu v hv := by rw [smul_dotProduct, hu v hv, smul_zero]

/-- Definitional carrier identity for `Matrix.bilinOrthogonal`. -/
theorem bilinOrthogonal_def {m R : Type*} [Fintype m] [Semiring R]
    (B : Matrix m m R) (G : Submodule R (m → R)) :
    (bilinOrthogonal B G : Set (m → R)) = { u | ∀ v ∈ G, u ⬝ᵥ (B *ᵥ v) = 0 } := by rfl

@[simp, grind =]
theorem mem_bilinOrthogonal_iff {m R : Type*} [Fintype m] [Semiring R]
    {B : Matrix m m R} {G : Submodule R (m → R)} {u : m → R} :
    u ∈ bilinOrthogonal B G ↔ ∀ v ∈ G, u ⬝ᵥ (B *ᵥ v) = 0 := by rfl

@[simp, grind =]
theorem bilinOrthogonal_bot {m R : Type*} [Fintype m] [Semiring R] (B : Matrix m m R) :
    bilinOrthogonal B ⊥ = ⊤ := by
  ext u; simp

@[simp, grind =]
theorem bilinOrthogonal_zero_left {m R : Type*} [Fintype m] [Semiring R]
    (G : Submodule R (m → R)) : bilinOrthogonal (0 : Matrix m m R) G = ⊤ := by
  ext u; simp

/-- Antitonicity of `Matrix.bilinOrthogonal` in the subspace argument. -/
theorem bilinOrthogonal_antitone {m R : Type*} [Fintype m] [Semiring R] (B : Matrix m m R)
    {G₁ G₂ : Submodule R (m → R)} (h : G₁ ≤ G₂) :
    bilinOrthogonal B G₂ ≤ bilinOrthogonal B G₁ :=
  fun _ hu v hv ↦ hu v (h hv)

end BilinOrthogonalGeneral

section BilinOrthProjAndRiesz

variable {m : Type*} [Fintype m]

/-- Disjointness `Disjoint G (bilinOrthogonal B G)` when `B : Matrix m m ℝ` is positive definite. -/
theorem disjoint_bilinOrthogonal {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) : Disjoint G (bilinOrthogonal B G) := by
  rw [Submodule.disjoint_def]
  intro u huG huO
  by_contra hne
  have hpos : 0 < u ⬝ᵥ (B *ᵥ u) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hne
  rw [huO u huG] at hpos
  exact lt_irrefl 0 hpos

/-- **Direct-sum complementarity `IsCompl G (bilinOrthogonal B G)`** for positive-definite
`B : Matrix m m ℝ`. -/
theorem isCompl_bilinOrthogonal {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) : IsCompl G (bilinOrthogonal B G) := by
  refine ⟨disjoint_bilinOrthogonal hB G, ?_⟩
  classical
  rw [codisjoint_iff, Submodule.eq_top_iff']
  intro u
  let S : Matrix m m ℝ := CFC.sqrt B
  have hsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have htr : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  let e : (m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
  let K : Submodule ℝ (EuclideanSpace ℝ m) := G.map (e.toLinearMap.comp S.mulVecLin)
  let y : EuclideanSpace ℝ m := e (S *ᵥ u)
  have hy₁ : K.starProjection y ∈ K := K.starProjection_apply_mem y
  rcases hy₁ with ⟨g, hgG, hgy⟩
  have hSg : S *ᵥ g = (K.starProjection y).ofLp := congrArg WithLp.ofLp hgy
  have hwO : u - g ∈ bilinOrthogonal B G := by
    rw [mem_bilinOrthogonal_iff]
    intro v hvG
    have hvK : e (S *ᵥ v) ∈ K := ⟨v, hvG, rfl⟩
    have horth : ⟪y - K.starProjection y, e (S *ᵥ v)⟫_ℝ = 0 :=
      K.starProjection_inner_eq_zero y (e (S *ᵥ v)) hvK
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    change (S *ᵥ v) ⬝ᵥ (S *ᵥ u - (K.starProjection y).ofLp) = 0 at horth
    rw [← hSg, ← mulVec_sub, dotProduct_comm, dotProduct_mulVec_transpose, htr, mulVec_mulVec,
      hsq] at horth
    exact horth
  rw [show u = g + (u - g) by abel]
  exact Submodule.add_mem_sup hgG hwO

section DecidableM

variable [DecidableEq m]

/-- The **oblique `B`-orthogonal projection matrix** `ξ₀` onto `G` parallel to
`bilinOrthogonal B G` in the standard basis. -/
noncomputable def bilinOrthProj {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) : Matrix m m ℝ :=
  LinearMap.toMatrix' (G.projection (bilinOrthogonal B G) (isCompl_bilinOrthogonal hB G))

/-- Definitional expansion of `Matrix.bilinOrthProj`. -/
theorem bilinOrthProj_def {B : Matrix m m ℝ} (hB : B.PosDef) (G : Submodule ℝ (m → ℝ)) :
    bilinOrthProj hB G =
      LinearMap.toMatrix' (G.projection (bilinOrthogonal B G)
        (isCompl_bilinOrthogonal hB G)) := by rfl

@[simp]
theorem mulVecLin_bilinOrthProj {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) :
    (bilinOrthProj hB G).mulVecLin =
      G.projection (bilinOrthogonal B G) (isCompl_bilinOrthogonal hB G) := by
  rw [bilinOrthProj_def]
  exact LinearMap.toMatrix'.symm_apply_apply _

/-- Matrix-vector action of `Matrix.bilinOrthProj` as `Submodule.projection`. -/
theorem bilinOrthProj_mulVec {B : Matrix m m ℝ} (hB : B.PosDef) (G : Submodule ℝ (m → ℝ))
    (u : m → ℝ) :
    bilinOrthProj hB G *ᵥ u =
      G.projection (bilinOrthogonal B G) (isCompl_bilinOrthogonal hB G) u :=
  LinearMap.congr_fun (mulVecLin_bilinOrthProj hB G) u

/-- `bilinOrthProj hB G *ᵥ u` always belongs to `G`. -/
@[simp]
theorem bilinOrthProj_mulVec_mem {B : Matrix m m ℝ} (hB : B.PosDef) (G : Submodule ℝ (m → ℝ))
    (u : m → ℝ) : bilinOrthProj hB G *ᵥ u ∈ G := by
  rw [bilinOrthProj_mulVec]
  exact Submodule.projection_apply_mem _ u

/-- `bilinOrthProj hB G` acts as the identity on `G`. -/
theorem bilinOrthProj_mulVec_of_mem {B : Matrix m m ℝ} (hB : B.PosDef)
    {G : Submodule ℝ (m → ℝ)} {u : m → ℝ} (hu : u ∈ G) :
    bilinOrthProj hB G *ᵥ u = u := by
  rw [bilinOrthProj_mulVec]
  exact Submodule.projection_apply_of_mem_left _ hu

/-- `bilinOrthProj hB G *ᵥ u = 0` if and only if `u ∈ bilinOrthogonal B G`. -/
@[simp, grind =]
theorem bilinOrthProj_mulVec_eq_zero_iff {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u : m → ℝ) :
    bilinOrthProj hB G *ᵥ u = 0 ↔ u ∈ bilinOrthogonal B G := by
  rw [bilinOrthProj_mulVec, Submodule.projection_apply_eq_zero_iff]

/-- `(1 - bilinOrthProj hB G) *ᵥ u` always belongs to `bilinOrthogonal B G`. -/
theorem one_sub_bilinOrthProj_mulVec_mem {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u : m → ℝ) :
    (1 - bilinOrthProj hB G) *ᵥ u ∈ bilinOrthogonal B G := by
  rw [sub_mulVec, one_mulVec, ← bilinOrthProj_mulVec_eq_zero_iff hB G, mulVec_sub,
    bilinOrthProj_mulVec_of_mem hB (bilinOrthProj_mulVec_mem hB G u), sub_self]

/-- `(1 - bilinOrthProj hB G)` acts as the identity on `bilinOrthogonal B G`. -/
theorem one_sub_bilinOrthProj_mulVec_of_mem {B : Matrix m m ℝ} (hB : B.PosDef)
    {G : Submodule ℝ (m → ℝ)} {u : m → ℝ} (hu : u ∈ bilinOrthogonal B G) :
    (1 - bilinOrthProj hB G) *ᵥ u = u := by
  rw [sub_mulVec, one_mulVec, (bilinOrthProj_mulVec_eq_zero_iff hB G u).mpr hu, sub_zero]

/-- **Idempotence** of `Matrix.bilinOrthProj`: `ξ₀ * ξ₀ = ξ₀`. -/
@[simp, grind =]
theorem bilinOrthProj_mul_self {B : Matrix m m ℝ} (hB : B.PosDef) (G : Submodule ℝ (m → ℝ)) :
    bilinOrthProj hB G * bilinOrthProj hB G = bilinOrthProj hB G :=
  matrix_eq_of_forall_mulVec fun u ↦ by
    rw [← mulVec_mulVec]
    exact bilinOrthProj_mulVec_of_mem hB (bilinOrthProj_mulVec_mem hB G u)

/-- **`B`-symmetry of `bilinOrthProj`**: `B * ξ₀ = ξ₀ᵀ * B`. -/
theorem mul_bilinOrthProj_eq_transpose_mul {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) :
    B * bilinOrthProj hB G = (bilinOrthProj hB G)ᵀ * B := by
  refine matrix_eq_of_forall_dotProduct_mulVec fun u v ↦ ?_
  set ξ := bilinOrthProj hB G
  have hBsym : B.IsSymm := hB.isHermitian.isSymm
  have hu : u = ξ *ᵥ u + (1 - ξ) *ᵥ u := by rw [sub_mulVec, one_mulVec]; abel
  have hv : v = ξ *ᵥ v + (1 - ξ) *ᵥ v := by rw [sub_mulVec, one_mulVec]; abel
  have horth_u : ((1 - ξ) *ᵥ u) ⬝ᵥ (B *ᵥ (ξ *ᵥ v)) = 0 :=
    (one_sub_bilinOrthProj_mulVec_mem hB G u) _ (bilinOrthProj_mulVec_mem hB G v)
  have horth_v : (ξ *ᵥ u) ⬝ᵥ (B *ᵥ ((1 - ξ) *ᵥ v)) = 0 := by
    rw [hBsym.dotProduct_mulVec_comm]
    exact (one_sub_bilinOrthProj_mulVec_mem hB G v) _ (bilinOrthProj_mulVec_mem hB G u)
  have hL : u ⬝ᵥ ((B * ξ) *ᵥ v) = (ξ *ᵥ u) ⬝ᵥ (B *ᵥ (ξ *ᵥ v)) := by
    rw [← mulVec_mulVec]
    conv_lhs => arg 1; rw [hu]
    rw [add_dotProduct, horth_u, add_zero]
  have hR : u ⬝ᵥ ((ξᵀ * B) *ᵥ v) = (ξ *ᵥ u) ⬝ᵥ (B *ᵥ (ξ *ᵥ v)) := by
    rw [← mulVec_mulVec, ← dotProduct_mulVec_transpose]
    conv_lhs => arg 2; arg 2; rw [hv]
    rw [mulVec_add, dotProduct_add, horth_v, add_zero]
  rw [hL, hR]

/-- **`B`-symmetry of the complementary oblique projection**: `(1 - ξ₀)ᵀ * B = B * (1 - ξ₀)`. -/
theorem one_sub_bilinOrthProj_transpose_mul {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) :
    (1 - bilinOrthProj hB G)ᵀ * B = B * (1 - bilinOrthProj hB G) := by
  rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    mul_bilinOrthProj_eq_transpose_mul hB G]

/-- **`B`-Pythagorean decomposition** for `Matrix.bilinOrthProj`. -/
theorem bilinOrthProj_pythagorean {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u : m → ℝ) :
    u ⬝ᵥ (B *ᵥ u) =
      (bilinOrthProj hB G *ᵥ u) ⬝ᵥ (B *ᵥ (bilinOrthProj hB G *ᵥ u)) +
        ((1 - bilinOrthProj hB G) *ᵥ u) ⬝ᵥ (B *ᵥ ((1 - bilinOrthProj hB G) *ᵥ u)) := by
  set ξ := bilinOrthProj hB G
  have hu : u = ξ *ᵥ u + (1 - ξ) *ᵥ u := by rw [sub_mulVec, one_mulVec]; abel
  have horth1 : ((1 - ξ) *ᵥ u) ⬝ᵥ (B *ᵥ (ξ *ᵥ u)) = 0 :=
    (one_sub_bilinOrthProj_mulVec_mem hB G u) _ (bilinOrthProj_mulVec_mem hB G u)
  have horth2 : (ξ *ᵥ u) ⬝ᵥ (B *ᵥ ((1 - ξ) *ᵥ u)) = 0 := by
    rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm, horth1]
  conv_lhs => rw [hu]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2, add_zero,
    zero_add]

/-- **`B`-energy contraction** of `Matrix.bilinOrthProj`. -/
theorem bilinOrthProj_energy_le {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u : m → ℝ) :
    (bilinOrthProj hB G *ᵥ u) ⬝ᵥ (B *ᵥ (bilinOrthProj hB G *ᵥ u)) ≤ u ⬝ᵥ (B *ᵥ u) := by
  rw [bilinOrthProj_pythagorean hB G u]
  have hnonneg : 0 ≤ ((1 - bilinOrthProj hB G) *ᵥ u) ⬝ᵥ (B *ᵥ ((1 - bilinOrthProj hB G) *ᵥ u)) := by
    simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- **`B`-energy contraction** of `1 - Matrix.bilinOrthProj`. -/
theorem one_sub_bilinOrthProj_energy_le {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u : m → ℝ) :
    ((1 - bilinOrthProj hB G) *ᵥ u) ⬝ᵥ (B *ᵥ ((1 - bilinOrthProj hB G) *ᵥ u)) ≤
      u ⬝ᵥ (B *ᵥ u) := by
  rw [bilinOrthProj_pythagorean hB G u]
  have hnonneg : 0 ≤ (bilinOrthProj hB G *ᵥ u) ⬝ᵥ (B *ᵥ (bilinOrthProj hB G *ᵥ u)) := by
    simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- **Full-column-rank basis representation of `bilinOrthProj`**: when `Z : Matrix m k ℝ` has
injective `Z.mulVecLin` and `LinearMap.range Z.mulVecLin = G`, `(Zᵀ * B * Z).PosDef` and
`bilinOrthProj hB G = Z * (Zᵀ * B * Z)⁻¹ * Zᵀ * B`. -/
theorem bilinOrthProj_eq_basis_formula {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix m m ℝ} (hB : B.PosDef) {G : Submodule ℝ (m → ℝ)} {Z : Matrix m k ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = G) :
    (Zᵀ * B * Z).PosDef ∧ bilinOrthProj hB G = Z * (Zᵀ * B * Z)⁻¹ * Zᵀ * B := by
  have hZBZ : (Zᵀ * B * Z).PosDef := by
    rw [show Zᵀ * B * Z = Zᴴ * B * Z by rw [conjTranspose_eq_transpose_of_trivial]]
    exact hB.conjTranspose_mul_mul_same hZ_inj
  refine ⟨hZBZ, matrix_eq_of_forall_mulVec fun u ↦ ?_⟩
  set P := Z * (Zᵀ * B * Z)⁻¹ * Zᵀ * B
  have hPu_mem : P *ᵥ u ∈ G := by
    rw [← hZ_range]
    exact ⟨((Zᵀ * B * Z)⁻¹ * Zᵀ * B) *ᵥ u, by simp [P, mulVec_mulVec, Matrix.mul_assoc]⟩
  have hrem_mem : u - P *ᵥ u ∈ bilinOrthogonal B G := by
    rw [mem_bilinOrthogonal_iff, ← hZ_range]
    rintro _ ⟨c, rfl⟩
    change (u - P *ᵥ u) ⬝ᵥ (B *ᵥ (Z *ᵥ c)) = 0
    rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm, dotProduct_mulVec_transpose Z c,
      mulVec_sub B, mulVec_sub Zᵀ, mulVec_mulVec u Zᵀ B, mulVec_mulVec (P *ᵥ u) Zᵀ B]
    have hdet := (isUnit_iff_isUnit_det _).mp hZBZ.isUnit
    have hcancel : (Zᵀ * B) *ᵥ (P *ᵥ u) = (Zᵀ * B) *ᵥ u := by
      simp only [P, mulVec_mulVec]
      rw [show Zᵀ * B * (Z * (Zᵀ * B * Z)⁻¹ * Zᵀ * B) =
        ((Zᵀ * B * Z) * (Zᵀ * B * Z)⁻¹) * (Zᵀ * B) by simp only [Matrix.mul_assoc],
        mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hcancel, sub_self, dotProduct_zero]
  conv_lhs => rw [show u = P *ᵥ u + (u - P *ᵥ u) by abel]
  rw [mulVec_add, bilinOrthProj_mulVec_of_mem hB hPu_mem,
    (bilinOrthProj_mulVec_eq_zero_iff hB G _).mpr hrem_mem, add_zero]

/-- The **projected inverse matrix** `(1 - bilinOrthProj hB G) * B⁻¹` of the restricted Euclidean
Riesz operator on `bilinOrthogonal B G`. -/
noncomputable def restrictedBilinPinv {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) : Matrix m m ℝ :=
  (1 - bilinOrthProj hB G) * B⁻¹

/-- Definitional expansion of `Matrix.restrictedBilinPinv`. -/
theorem restrictedBilinPinv_def {B : Matrix m m ℝ} (hB : B.PosDef) (G : Submodule ℝ (m → ℝ)) :
    restrictedBilinPinv hB G = (1 - bilinOrthProj hB G) * B⁻¹ := by rfl

/-- `restrictedBilinPinv hB G *ᵥ y` lies in `bilinOrthogonal B G` for every `y : m → ℝ`. -/
theorem restrictedBilinPinv_mulVec_mem {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (y : m → ℝ) :
    restrictedBilinPinv hB G *ᵥ y ∈ bilinOrthogonal B G := by
  rw [restrictedBilinPinv_def, ← mulVec_mulVec]
  exact one_sub_bilinOrthProj_mulVec_mem hB G (B⁻¹ *ᵥ y)

end DecidableM

private noncomputable def restrictedBilinForward (B : Matrix m m ℝ)
    (G : Submodule ℝ (m → ℝ)) : bilinOrthogonal B G →ₗ[ℝ] bilinOrthogonal B G := by
  classical
  let e : (m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ m) := (bilinOrthogonal B G).map e.toLinearMap
  exact
    { toFun := fun u ↦
        ⟨(WE.starProjection (e (B *ᵥ (u : m → ℝ)))).ofLp, by
          obtain ⟨w, hw, hwEq⟩ := WE.starProjection_apply_mem (e (B *ᵥ (u : m → ℝ)))
          simpa [e] using (congrArg WithLp.ofLp hwEq ▸ hw)⟩
      map_add' := fun u v ↦ by ext i; simp [mulVec_add]
      map_smul' := fun r u ↦ by ext i; simp [mulVec_smul] }

private lemma restrictedBilinForward_dotProduct {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u v : bilinOrthogonal B G) :
    (restrictedBilinForward B G u : m → ℝ) ⬝ᵥ (v : m → ℝ) =
      (u : m → ℝ) ⬝ᵥ (B *ᵥ (v : m → ℝ)) := by
  classical
  let e : (m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ m) := (bilinOrthogonal B G).map e.toLinearMap
  have hvWE : e (v : m → ℝ) ∈ WE := ⟨v, v.property, rfl⟩
  have horth : ⟪e (B *ᵥ (u : m → ℝ)) - WE.starProjection (e (B *ᵥ (u : m → ℝ))),
      e (v : m → ℝ)⟫_ℝ = 0 :=
    WE.starProjection_inner_eq_zero _ _ hvWE
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
  have horth' : (v : m → ℝ) ⬝ᵥ (B *ᵥ (u : m → ℝ)) -
      (v : m → ℝ) ⬝ᵥ (restrictedBilinForward B G u : m → ℝ) = 0 := by
    rw [← dotProduct_sub]
    exact horth
  have h1 : (restrictedBilinForward B G u : m → ℝ) ⬝ᵥ (v : m → ℝ) =
      (v : m → ℝ) ⬝ᵥ (B *ᵥ (u : m → ℝ)) := by
    rw [dotProduct_comm]
    exact (sub_eq_zero.mp horth').symm
  rw [h1, hB.isHermitian.isSymm.dotProduct_mulVec_comm]

private lemma restrictedBilinForward_injective {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) : Function.Injective (restrictedBilinForward B G) := by
  intro u v huv
  have h0 : restrictedBilinForward B G (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hdot := restrictedBilinForward_dotProduct hB G (u - v) (u - v)
  rw [h0, ZeroMemClass.coe_zero, zero_dotProduct] at hdot
  have hzero : ((u - v : bilinOrthogonal B G) : m → ℝ) = 0 := by
    by_contra hne
    have hpos : 0 < ((u - v : bilinOrthogonal B G) : m → ℝ) ⬝ᵥ
        (B *ᵥ ((u - v : bilinOrthogonal B G) : m → ℝ)) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hne
    linarith
  exact sub_eq_zero.mp (Subtype.ext hzero)

private lemma restrictedBilinForward_pinv_apply [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.PosDef) (G : Submodule ℝ (m → ℝ)) (y : bilinOrthogonal B G) :
    restrictedBilinForward B G
        ⟨restrictedBilinPinv hB G *ᵥ (y : m → ℝ),
          restrictedBilinPinv_mulVec_mem hB G (y : m → ℝ)⟩ = y := by
  set lhs := restrictedBilinForward B G
    ⟨restrictedBilinPinv hB G *ᵥ (y : m → ℝ), restrictedBilinPinv_mulVec_mem hB G (y : m → ℝ)⟩
  have hdet := (isUnit_iff_isUnit_det B).mp hB.isUnit
  have hinv_sym : (B⁻¹)ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, hB.isHermitian.isSymm.eq]
  have hall : ∀ z : bilinOrthogonal B G, (lhs - y : m → ℝ) ⬝ᵥ (z : m → ℝ) = 0 := fun z ↦ by
    rw [sub_dotProduct, restrictedBilinForward_dotProduct hB]
    change (restrictedBilinPinv hB G *ᵥ (y : m → ℝ)) ⬝ᵥ (B *ᵥ (z : m → ℝ)) -
      (y : m → ℝ) ⬝ᵥ (z : m → ℝ) = 0
    rw [restrictedBilinPinv_def, ← mulVec_mulVec, dotProduct_mulVec_transpose,
      mulVec_mulVec _ (1 - bilinOrthProj hB G)ᵀ B, one_sub_bilinOrthProj_transpose_mul hB G,
      ← mulVec_mulVec, one_sub_bilinOrthProj_mulVec_of_mem hB z.property,
      dotProduct_mulVec_transpose B⁻¹, hinv_sym, mulVec_mulVec, nonsing_inv_mul B hdet,
      one_mulVec, sub_self]
  have hself := hall (lhs - y)
  exact sub_eq_zero.mp (Subtype.ext (dotProduct_self_eq_zero.mp hself))

/-- The **restricted Euclidean Riesz isomorphism** `B_{G^{\perp_B}} : bilinOrthogonal B G ≃ₗ[ℝ]
bilinOrthogonal B G` uniquely characterized by `(B_{G^{\perp_B}} u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v)`. -/
noncomputable def restrictedBilinEquiv [DecidableEq m] {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) : bilinOrthogonal B G ≃ₗ[ℝ] bilinOrthogonal B G :=
  LinearEquiv.ofBijective (restrictedBilinForward B G)
    ⟨restrictedBilinForward_injective hB G, fun y ↦
      ⟨⟨restrictedBilinPinv hB G *ᵥ (y : m → ℝ),
        restrictedBilinPinv_mulVec_mem hB G (y : m → ℝ)⟩,
        restrictedBilinForward_pinv_apply hB G y⟩⟩

/-- Defining dot-product identity `(restrictedBilinEquiv hB G u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v)` on
`bilinOrthogonal B G`. -/
@[simp, grind =]
theorem restrictedBilinEquiv_dotProduct [DecidableEq m] {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (u v : bilinOrthogonal B G) :
    (restrictedBilinEquiv hB G u : m → ℝ) ⬝ᵥ (v : m → ℝ) =
      (u : m → ℝ) ⬝ᵥ (B *ᵥ (v : m → ℝ)) :=
  restrictedBilinForward_dotProduct hB G u v

/-- **Uniqueness of `restrictedBilinEquiv`**: any map `f : bilinOrthogonal B G →
bilinOrthogonal B G` satisfying `(f u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v)` equals `restrictedBilinEquiv hB G`. -/
theorem eq_restrictedBilinEquiv_of_dotProduct [DecidableEq m] {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) {f : bilinOrthogonal B G → bilinOrthogonal B G}
    (hf : ∀ u v : bilinOrthogonal B G, (f u : m → ℝ) ⬝ᵥ (v : m → ℝ) =
      (u : m → ℝ) ⬝ᵥ (B *ᵥ (v : m → ℝ))) :
    f = restrictedBilinEquiv hB G := by
  funext u
  have hall : ∀ v : bilinOrthogonal B G,
      ((f u - restrictedBilinEquiv hB G u : bilinOrthogonal B G) : m → ℝ) ⬝ᵥ (v : m → ℝ) = 0 :=
    fun v ↦ by rw [AddSubgroupClass.coe_sub, sub_dotProduct, hf, restrictedBilinEquiv_dotProduct,
      sub_self]
  exact sub_eq_zero.mp (Subtype.ext (dotProduct_self_eq_zero.mp (hall _)))

/-- **Explicit projected-inverse theorem**: for every `y ∈ bilinOrthogonal B G`,
`restrictedBilinEquiv hB G ⟨(1 - ξ₀) * B⁻¹ *ᵥ y, _⟩ = ⟨y, hy⟩`. -/
@[simp]
theorem restrictedBilinEquiv_restrictedBilinPinv [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.PosDef) (G : Submodule ℝ (m → ℝ)) {y : m → ℝ} (hy : y ∈ bilinOrthogonal B G) :
    restrictedBilinEquiv hB G
        ⟨restrictedBilinPinv hB G *ᵥ y, restrictedBilinPinv_mulVec_mem hB G y⟩ = ⟨y, hy⟩ :=
  restrictedBilinForward_pinv_apply hB G ⟨y, hy⟩

/-- Closed-form inverse action `(restrictedBilinEquiv hB G).symm y = ⟨(1 - ξ₀) * B⁻¹ *ᵥ y, _⟩`. -/
@[simp, grind =]
theorem restrictedBilinEquiv_symm_apply [DecidableEq m] {B : Matrix m m ℝ} (hB : B.PosDef)
    (G : Submodule ℝ (m → ℝ)) (y : bilinOrthogonal B G) :
    (restrictedBilinEquiv hB G).symm y =
      ⟨restrictedBilinPinv hB G *ᵥ (y : m → ℝ),
        restrictedBilinPinv_mulVec_mem hB G (y : m → ℝ)⟩ :=
  (LinearEquiv.symm_apply_eq _).mpr (restrictedBilinEquiv_restrictedBilinPinv hB G y.property).symm

end BilinOrthProjAndRiesz

/-! ### 2. Guarded Pencil Rayleigh Maximum -/

section PencilMaxRayleigh

/-- The **guarded maximum generalized Rayleigh quotient**
`sSup { q : ℝ | ∃ v : m → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (B *ᵥ v)) }` of `(M, B)`
(evaluating to `0` when `m` is empty). -/
noncomputable def pencilMaxRayleigh {m : Type*} [Fintype m] (M B : Matrix m m ℝ) : ℝ :=
  sSup { q : ℝ | ∃ v : m → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (B *ᵥ v)) }

/-- Definitional expansion of `Matrix.pencilMaxRayleigh`. -/
theorem pencilMaxRayleigh_def {m : Type*} [Fintype m] (M B : Matrix m m ℝ) :
    pencilMaxRayleigh M B =
      sSup { q : ℝ | ∃ v : m → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (B *ᵥ v)) } := by rfl

@[simp, grind =]
theorem pencilMaxRayleigh_isEmpty {m : Type*} [Fintype m] [IsEmpty m] (M B : Matrix m m ℝ) :
    pencilMaxRayleigh M B = 0 := by
  have hempty : { q : ℝ | ∃ v : m → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (B *ᵥ v)) } = ∅ := by
    ext q; simp [Subsingleton.elim _ (0 : m → ℝ)]
  rw [pencilMaxRayleigh_def, hempty, Real.sSup_empty]

@[simp, grind =]
theorem pencilMaxRayleigh_zero_left {m : Type*} [Fintype m] (B : Matrix m m ℝ) :
    pencilMaxRayleigh (0 : Matrix m m ℝ) B = 0 := by
  rcases isEmpty_or_nonempty m with _ | ⟨⟨i₀⟩⟩
  · exact pencilMaxRayleigh_isEmpty 0 B
  · classical
    have hset : { q : ℝ | ∃ v : m → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ ((0 : Matrix m m ℝ) *ᵥ v)) /
        (v ⬝ᵥ (B *ᵥ v)) } = {0} := by
      ext q
      simp only [Set.mem_ofPred_eq, zero_mulVec, dotProduct_zero, zero_div, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hq⟩ ↦ hq,
        fun hq ↦ ⟨Pi.single i₀ 1,
          fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa using congr_fun h0 i₀), hq⟩⟩
    rw [pencilMaxRayleigh_def, hset, csSup_singleton]

private lemma pencilEigenbasis_quad_forms {m : Type*} [Fintype m] [DecidableEq m]
    {M B V : Matrix m m ℝ} {d : m → ℝ} (hVd : IsPencilEigenbasis M B V d) (c : m → ℝ) :
    (V *ᵥ c) ⬝ᵥ (B *ᵥ (V *ᵥ c)) = ∑ k : m, c k ^ 2 ∧
      (V *ᵥ c) ⬝ᵥ (M *ᵥ (V *ᵥ c)) = ∑ k : m, d k * c k ^ 2 := by
  obtain ⟨hB1, hMd⟩ := isPencilEigenbasis_iff.mp hVd
  refine ⟨?_, ?_⟩
  · rw [dotProduct_mulVec_transpose V c, mulVec_mulVec, mulVec_mulVec, hB1, one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ (sq (c k)).symm
  · rw [dotProduct_mulVec_transpose V c, mulVec_mulVec, mulVec_mulVec, hMd, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mulVec_diagonal]; ring

/-- On a nonempty finite index type `m`, `pencilMaxRayleigh M B` equals `sSup (Set.range d)` for
every `B`-orthonormal pencil eigenbasis `(V, d)` of `(M, B)` with `B.PosDef`. -/
theorem IsPencilEigenbasis.pencilMaxRayleigh_eq_sSup_range {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {M B V : Matrix m m ℝ} {d : m → ℝ}
    (hB : B.PosDef) (hVd : IsPencilEigenbasis M B V d) :
    pencilMaxRayleigh M B = sSup (Set.range d) := by
  let S := { q : ℝ | ∃ v : m → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (B *ᵥ v)) }
  let μ := sSup (Set.range d)
  have hfin : (Set.range d).Finite := Set.finite_range d
  have hd_le : ∀ k : m, d k ≤ μ := fun k ↦ le_csSup hfin.bddAbove ⟨k, rfl⟩
  have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
  have hub : ∀ q ∈ S, q ≤ μ := by
    rintro _ ⟨v, hv, rfl⟩
    let c := V⁻¹ *ᵥ v
    have hvc : V *ᵥ c = v := by rw [mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
    obtain ⟨hqB, hqM⟩ := pencilEigenbasis_quad_forms hVd c
    rw [hvc] at hqB hqM
    have hpos : 0 < v ⬝ᵥ (B *ᵥ v) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
    rw [div_le_iff₀ hpos, hqM, hqB, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hd_le k) (sq_nonneg (c k))
  have hrange_sub : ∀ k : m, d k ∈ S := fun k ↦ by
    have heig := hVd.isPencilEigenpair k
    exact ⟨fun i ↦ V i k, heig.ne_zero, heig.eq_rayleigh_div_of_posDef hB⟩
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hSne : S.Nonempty := ⟨d k₀, hrange_sub k₀⟩
  have hSbdd : BddAbove S := ⟨μ, hub⟩
  exact le_antisymm (csSup_le hSne hub)
    (csSup_le (Set.range_nonempty d) fun _ ⟨k, hk⟩ ↦ hk ▸ le_csSup hSbdd (hrange_sub k))

/-- On a nonempty finite index type `m`, `v ⬝ᵥ (M *ᵥ v) ≤ pencilMaxRayleigh M B * (v ⬝ᵥ (B *ᵥ v))`
for `B.PosDef` and symmetric `M`. -/
theorem dotProduct_mulVec_le_pencilMaxRayleigh {m : Type*} [Fintype m] [Nonempty m]
    {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm) (v : m → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ pencilMaxRayleigh M B * (v ⬝ᵥ (B *ᵥ v)) := by
  classical
  obtain ⟨V, d, hVd, _⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hB hM
  rw [IsPencilEigenbasis.pencilMaxRayleigh_eq_sSup_range hB hVd]
  let c := V⁻¹ *ᵥ v
  have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
  have hvc : V *ᵥ c = v := by rw [mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
  obtain ⟨hqB, hqM⟩ := pencilEigenbasis_quad_forms hVd c
  rw [← hvc, hqM, hqB, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (le_csSup (Set.finite_range d).bddAbove ⟨k, rfl⟩) (sq_nonneg (c k))

/-- **Attainment of `pencilMaxRayleigh`** on `[Nonempty m]` by a `B`-unit generalized eigenvector.
-/
theorem exists_isPencilEigenpair_pencilMaxRayleigh {m : Type*} [Fintype m] [Nonempty m]
    {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm) :
    ∃ v : m → ℝ, IsPencilEigenpair M B (pencilMaxRayleigh M B) v ∧ v ⬝ᵥ (B *ᵥ v) = 1 := by
  classical
  obtain ⟨V, d, hVd, _⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hB hM
  rw [IsPencilEigenbasis.pencilMaxRayleigh_eq_sSup_range hB hVd]
  have hmem : sSup (Set.range d) ∈ Set.range d :=
    (Set.finite_range d).isCompact.sSup_mem (Set.range_nonempty d)
  rcases hmem with ⟨k, hk⟩
  exact ⟨fun i ↦ V i k, hk ▸ hVd.isPencilEigenpair k,
    by simpa using hVd.col_dotProduct_mulVec_col k k⟩

/-- **Nonnegativity of `pencilMaxRayleigh M B`** for `B.PosDef` and `M.PosSemidef` (without any
nonemptiness assumption on `m`). -/
theorem pencilMaxRayleigh_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.PosSemidef) :
    0 ≤ pencilMaxRayleigh M B := by
  rcases isEmpty_or_nonempty m with _ | _
  · rw [pencilMaxRayleigh_isEmpty]
  · obtain ⟨v, heig, hBv⟩ := exists_isPencilEigenpair_pencilMaxRayleigh hB hM.isHermitian.isSymm
    have hMv : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
    rw [heig.eq_rayleigh_div_of_posDef hB, hBv, div_one]
    exact hMv

/-- **Universal quadratic bound `v ⬝ᵥ (M *ᵥ v) ≤ pencilMaxRayleigh M B * (v ⬝ᵥ (B *ᵥ v))`** for
`B.PosDef` and `M.PosSemidef` (valid on both empty and nonempty index sets `m`). -/
theorem dotProduct_mulVec_le_pencilMaxRayleigh_of_posSemidef {m : Type*} [Fintype m]
    {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.PosSemidef) (v : m → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ pencilMaxRayleigh M B * (v ⬝ᵥ (B *ᵥ v)) := by
  rcases isEmpty_or_nonempty m with _ | _
  · rw [Subsingleton.elim v 0]; simp
  · exact dotProduct_mulVec_le_pencilMaxRayleigh hB hM.isHermitian.isSymm v

end PencilMaxRayleigh

/-! ### 3. Basis-Free Spectral Threshold Subspaces and GenEO Projector -/

section PencilThreshold

/-- The **basis-free upper spectral threshold subspace** `V_τ(M, B)` spanned by all generalized
eigenvectors of `(M, B)` with eigenvalue strictly greater than `τ`. -/
def pencilUpperSubspace {m : Type*} [Fintype m] (M B : Matrix m m ℝ) (τ : ℝ) :
    Submodule ℝ (m → ℝ) :=
  Submodule.span ℝ { v : m → ℝ | ∃ lam > τ, IsPencilEigenpair M B lam v }

/-- Definitional expansion of `Matrix.pencilUpperSubspace`. -/
theorem pencilUpperSubspace_def {m : Type*} [Fintype m] (M B : Matrix m m ℝ) (τ : ℝ) :
    pencilUpperSubspace M B τ =
      Submodule.span ℝ { v : m → ℝ | ∃ lam > τ, IsPencilEigenpair M B lam v } := by rfl

/-- The **basis-free lower spectral threshold subspace** `W_τ(M, B)` spanned by all generalized
eigenvectors of `(M, B)` with eigenvalue at most `τ`. -/
def pencilLowerSubspace {m : Type*} [Fintype m] (M B : Matrix m m ℝ) (τ : ℝ) :
    Submodule ℝ (m → ℝ) :=
  Submodule.span ℝ { v : m → ℝ | ∃ lam ≤ τ, IsPencilEigenpair M B lam v }

/-- Definitional expansion of `Matrix.pencilLowerSubspace`. -/
theorem pencilLowerSubspace_def {m : Type*} [Fintype m] (M B : Matrix m m ℝ) (τ : ℝ) :
    pencilLowerSubspace M B τ =
      Submodule.span ℝ { v : m → ℝ | ∃ lam ≤ τ, IsPencilEigenpair M B lam v } := by rfl

section EigenbasisSpan

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma mulVec_eq_sum_cols {n k : Type*} [Fintype k] (W : Matrix n k ℝ) (c : k → ℝ) :
    W *ᵥ c = ∑ j : k, c j • fun i ↦ W i j := by
  ext i
  simp [mulVec, dotProduct, mul_comm]

private lemma coeff_eq_and_eigenvalue_of_isPencilEigenpair {M B V : Matrix m m ℝ} {d : m → ℝ}
    (hVd : IsPencilEigenbasis M B V d) {lam : ℝ} {v : m → ℝ} (hv : IsPencilEigenpair M B lam v)
    (k : m) :
    let c := V⁻¹ *ᵥ v
    (fun i ↦ V i k) ⬝ᵥ (B *ᵥ v) = c k ∧ (c k ≠ 0 → d k = lam) := by
  have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
  intro c
  have hvc : v = ∑ j : m, c j • fun i ↦ V i j := by
    rw [← mulVec_eq_sum_cols, mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
  have hcol_B : (fun i ↦ V i k) ⬝ᵥ (B *ᵥ v) = c k := by
    conv_lhs => arg 2; arg 2; rw [hvc]
    rw [mulVec_sum, dotProduct_sum]
    have hterm : ∀ j : m, (fun i ↦ V i k) ⬝ᵥ (B *ᵥ (c j • fun i ↦ V i j)) =
        if k = j then c j else 0 := fun j ↦ by
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, hVd.col_dotProduct_mulVec_col k j]
      split_ifs <;> ring
    simp [hterm]
  refine ⟨hcol_B, fun hck ↦ ?_⟩
  have h1 : (fun i ↦ V i k) ⬝ᵥ (M *ᵥ v) = lam * c k := by
    rw [(isPencilEigenpair_iff.mp hv).2, dotProduct_smul, smul_eq_mul, hcol_B]
  have h2 : (fun i ↦ V i k) ⬝ᵥ (M *ᵥ v) = d k * c k := by
    rw [hVd.isSymm_left.dotProduct_mulVec_comm, hVd.mulVec_col k, dotProduct_smul, smul_eq_mul,
      hVd.isSymm_right.dotProduct_mulVec_comm, hcol_B]
  have hsub : (d k - lam) * c k = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hck)

/-- **Eigenbasis independence of `pencilUpperSubspace`**: for any `B`-orthonormal pencil eigenbasis
`(V, d)` of `(M, B)`, `pencilUpperSubspace M B τ` equals the span of the columns of `V` with
`τ < d k`. -/
theorem IsPencilEigenbasis.pencilUpperSubspace_eq_span {M B V : Matrix m m ℝ} {d : m → ℝ}
    (hVd : IsPencilEigenbasis M B V d) (τ : ℝ) :
    pencilUpperSubspace M B τ =
      Submodule.span ℝ { v : m → ℝ | ∃ k : m, τ < d k ∧ v = fun i ↦ V i k } := by
  refine le_antisymm ?_ ?_
  · rw [pencilUpperSubspace_def, Submodule.span_le]
    rintro v ⟨lam, hlam, hv⟩
    let c := V⁻¹ *ᵥ v
    have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
    have hvc : v = ∑ k : m, c k • fun i ↦ V i k := by
      rw [← mulVec_eq_sum_cols, mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
    rw [hvc]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hck : c k = 0
    · simp [hck]
    · have hdk := (coeff_eq_and_eigenvalue_of_isPencilEigenpair hVd hv k).2 hck
      exact Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, hdk.symm ▸ hlam, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.subset_span ⟨d k, hk, hVd.isPencilEigenpair k⟩

/-- **Eigenbasis independence of `pencilLowerSubspace`**: for any `B`-orthonormal pencil eigenbasis
`(V, d)` of `(M, B)`, `pencilLowerSubspace M B τ` equals the span of the columns of `V` with
`d k ≤ τ`. -/
theorem IsPencilEigenbasis.pencilLowerSubspace_eq_span {M B V : Matrix m m ℝ} {d : m → ℝ}
    (hVd : IsPencilEigenbasis M B V d) (τ : ℝ) :
    pencilLowerSubspace M B τ =
      Submodule.span ℝ { v : m → ℝ | ∃ k : m, d k ≤ τ ∧ v = fun i ↦ V i k } := by
  refine le_antisymm ?_ ?_
  · rw [pencilLowerSubspace_def, Submodule.span_le]
    rintro v ⟨lam, hlam, hv⟩
    let c := V⁻¹ *ᵥ v
    have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
    have hvc : v = ∑ k : m, c k • fun i ↦ V i k := by
      rw [← mulVec_eq_sum_cols, mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
    rw [hvc]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hck : c k = 0
    · simp [hck]
    · have hdk := (coeff_eq_and_eigenvalue_of_isPencilEigenpair hVd hv k).2 hck
      exact Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, hdk.symm ▸ hlam, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.subset_span ⟨d k, hk, hVd.isPencilEigenpair k⟩

end EigenbasisSpan

/-- **`B`-orthogonality identity `pencilLowerSubspace M B τ = bilinOrthogonal B
(pencilUpperSubspace M B τ)`** for `B.PosDef` and symmetric `M`. -/
theorem pencilLowerSubspace_eq_bilinOrthogonal {m : Type*} [Fintype m]
    {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm) (τ : ℝ) :
    pencilLowerSubspace M B τ = bilinOrthogonal B (pencilUpperSubspace M B τ) := by
  classical
  obtain ⟨V, d, hVd, _⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hB hM
  rw [IsPencilEigenbasis.pencilLowerSubspace_eq_span hVd τ,
    IsPencilEigenbasis.pencilUpperSubspace_eq_span hVd τ]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, mem_bilinOrthogonal_iff]
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mulVec_add, dotProduct_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [mulVec_smul, dotProduct_smul, hx, smul_zero]) hw
    rintro _ ⟨j, hj, rfl⟩
    have hkj : k ≠ j := fun h ↦ not_lt_of_ge hk (h ▸ hj)
    rw [hVd.col_dotProduct_mulVec_col k j]
    simp [hkj]
  · intro u hu
    rw [mem_bilinOrthogonal_iff] at hu
    let c := V⁻¹ *ᵥ u
    have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
    have huc : u = ∑ j : m, c j • fun i ↦ V i j := by
      rw [← mulVec_eq_sum_cols, mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
    have hck_zero : ∀ k : m, τ < d k → c k = 0 := fun k hk ↦ by
      have h0 := hu (fun i ↦ V i k) (Submodule.subset_span ⟨k, hk, rfl⟩)
      conv_lhs at h0 => arg 1; rw [huc]
      rw [sum_dotProduct] at h0
      have hterm : ∀ j : m, (c j • fun i ↦ V i j) ⬝ᵥ (B *ᵥ fun i ↦ V i k) =
          if j = k then c j else 0 := fun j ↦ by
        rw [smul_dotProduct, smul_eq_mul, hVd.col_dotProduct_mulVec_col j k]
        split_ifs <;> ring
      simpa [hterm] using h0
    rw [huc]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases le_or_gt (d k) τ with hk | hk
    · exact Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, hk, rfl⟩)
    · simp [hck_zero k hk]

/-- **Direct-sum complementarity `IsCompl (pencilUpperSubspace M B τ)
(pencilLowerSubspace M B τ)`** for `B.PosDef` and symmetric `M`. -/
theorem isCompl_pencilUpperSubspace_pencilLowerSubspace {m : Type*} [Fintype m]
    {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm) (τ : ℝ) :
    IsCompl (pencilUpperSubspace M B τ) (pencilLowerSubspace M B τ) := by
  rw [pencilLowerSubspace_eq_bilinOrthogonal hB hM τ]
  exact isCompl_bilinOrthogonal hB (pencilUpperSubspace M B τ)

section DecidableThresholdProj

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The **canonical GenEO spectral threshold projector** `π_τ` onto `pencilUpperSubspace M B τ`
parallel to `pencilLowerSubspace M B τ`. -/
noncomputable def pencilThresholdProj {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm)
    (τ : ℝ) : Matrix m m ℝ :=
  LinearMap.toMatrix' ((pencilUpperSubspace M B τ).projection (pencilLowerSubspace M B τ)
    (isCompl_pencilUpperSubspace_pencilLowerSubspace hB hM τ))

/-- Definitional expansion of `Matrix.pencilThresholdProj`. -/
theorem pencilThresholdProj_def {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm) (τ : ℝ) :
    pencilThresholdProj hB hM τ =
      LinearMap.toMatrix' ((pencilUpperSubspace M B τ).projection (pencilLowerSubspace M B τ)
        (isCompl_pencilUpperSubspace_pencilLowerSubspace hB hM τ)) := by rfl

/-- Identification `pencilThresholdProj hB hM τ = bilinOrthProj hB (pencilUpperSubspace M B τ)`. -/
theorem pencilThresholdProj_eq_bilinOrthProj {M B : Matrix m m ℝ} (hB : B.PosDef)
    (hM : M.IsSymm) (τ : ℝ) :
    pencilThresholdProj hB hM τ = bilinOrthProj hB (pencilUpperSubspace M B τ) := by
  refine matrix_eq_of_forall_mulVec fun u ↦ ?_
  have hmul : pencilThresholdProj hB hM τ *ᵥ u =
      (pencilUpperSubspace M B τ).projection (pencilLowerSubspace M B τ)
        (isCompl_pencilUpperSubspace_pencilLowerSubspace hB hM τ) u := by
    rw [pencilThresholdProj_def]
    exact LinearMap.congr_fun (LinearMap.toMatrix'.symm_apply_apply _) u
  rw [hmul]
  set ξ := bilinOrthProj hB (pencilUpperSubspace M B τ)
  have hu : u = ξ *ᵥ u + (1 - ξ) *ᵥ u := by rw [sub_mulVec, one_mulVec]; abel
  have hg : ξ *ᵥ u ∈ pencilUpperSubspace M B τ := bilinOrthProj_mulVec_mem hB _ u
  have hw : (1 - ξ) *ᵥ u ∈ pencilLowerSubspace M B τ := by
    rw [pencilLowerSubspace_eq_bilinOrthogonal hB hM τ]
    exact one_sub_bilinOrthProj_mulVec_mem hB _ u
  conv_lhs => rw [hu]
  rw [map_add, Submodule.projection_apply_of_mem_left _ hg,
    (Submodule.projection_apply_eq_zero_iff _).mpr hw, add_zero]

@[simp]
theorem pencilThresholdProj_mulVec_mem {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm)
    (τ : ℝ) (u : m → ℝ) :
    pencilThresholdProj hB hM τ *ᵥ u ∈ pencilUpperSubspace M B τ := by
  rw [pencilThresholdProj_eq_bilinOrthProj]
  exact bilinOrthProj_mulVec_mem hB _ u

@[simp]
theorem one_sub_pencilThresholdProj_mulVec_mem {M B : Matrix m m ℝ} (hB : B.PosDef)
    (hM : M.IsSymm) (τ : ℝ) (u : m → ℝ) :
    (1 - pencilThresholdProj hB hM τ) *ᵥ u ∈ pencilLowerSubspace M B τ := by
  rw [pencilThresholdProj_eq_bilinOrthProj, pencilLowerSubspace_eq_bilinOrthogonal hB hM τ]
  exact one_sub_bilinOrthProj_mulVec_mem hB _ u

theorem pencilThresholdProj_mulVec_of_mem_upper {M B : Matrix m m ℝ} (hB : B.PosDef)
    (hM : M.IsSymm) {τ : ℝ} {u : m → ℝ} (hu : u ∈ pencilUpperSubspace M B τ) :
    pencilThresholdProj hB hM τ *ᵥ u = u := by
  rw [pencilThresholdProj_eq_bilinOrthProj]
  exact bilinOrthProj_mulVec_of_mem hB hu

theorem pencilThresholdProj_mulVec_of_mem_lower {M B : Matrix m m ℝ} (hB : B.PosDef)
    (hM : M.IsSymm) {τ : ℝ} {u : m → ℝ} (hu : u ∈ pencilLowerSubspace M B τ) :
    pencilThresholdProj hB hM τ *ᵥ u = 0 := by
  rw [pencilThresholdProj_eq_bilinOrthProj, bilinOrthProj_mulVec_eq_zero_iff,
    ← pencilLowerSubspace_eq_bilinOrthogonal hB hM τ]
  exact hu

@[simp, grind =]
theorem pencilThresholdProj_mul_self {M B : Matrix m m ℝ} (hB : B.PosDef) (hM : M.IsSymm)
    (τ : ℝ) :
    pencilThresholdProj hB hM τ * pencilThresholdProj hB hM τ = pencilThresholdProj hB hM τ := by
  rw [pencilThresholdProj_eq_bilinOrthProj, bilinOrthProj_mul_self]

/-- **Explicit outer-product expansion of `pencilThresholdProj`** in any `B`-orthonormal pencil
eigenbasis `(V, d)` of `(M, B)`. -/
theorem IsPencilEigenbasis.pencilThresholdProj_eq_sum_vecMulVec {M B V : Matrix m m ℝ}
    {d : m → ℝ} (hB : B.PosDef) (hM : M.IsSymm) (hVd : IsPencilEigenbasis M B V d) (τ : ℝ)
    [DecidablePred fun k : m ↦ τ < d k] :
    pencilThresholdProj hB hM τ =
      ∑ k ∈ Finset.univ.filter (fun k ↦ τ < d k),
        vecMulVec (fun i ↦ V i k) (B *ᵥ fun i ↦ V i k) := by
  let P := ∑ k ∈ Finset.univ.filter (fun k ↦ τ < d k),
    vecMulVec (fun i ↦ V i k) (B *ᵥ fun i ↦ V i k)
  have hcol : ∀ j : m, pencilThresholdProj hB hM τ *ᵥ (fun i ↦ V i j) =
      P *ᵥ (fun i ↦ V i j) := fun j ↦ by
    have hP_col : P *ᵥ (fun i ↦ V i j) = if τ < d j then (fun i ↦ V i j) else 0 := by
      simp only [P, sum_mulVec, vecMulVec_mulVec]
      have hterm : ∀ k : m, ((B *ᵥ fun i ↦ V i k) ⬝ᵥ fun i ↦ V i j) • (fun i ↦ V i k) =
          if k = j then (fun i ↦ V i k) else 0 := fun k ↦ by
        rw [dotProduct_comm, hVd.isSymm_right.dotProduct_mulVec_comm,
          hVd.col_dotProduct_mulVec_col k j]
        split_ifs <;> simp
      simp [hterm]
    rw [hP_col]
    split_ifs with hj
    · refine pencilThresholdProj_mulVec_of_mem_upper hB hM ?_
      rw [IsPencilEigenbasis.pencilUpperSubspace_eq_span hVd τ]
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    · refine pencilThresholdProj_mulVec_of_mem_lower hB hM ?_
      rw [IsPencilEigenbasis.pencilLowerSubspace_eq_span hVd τ]
      exact Submodule.subset_span ⟨j, le_of_not_gt hj, rfl⟩
  refine matrix_eq_of_forall_mulVec fun u ↦ ?_
  change pencilThresholdProj hB hM τ *ᵥ u = P *ᵥ u
  let c := V⁻¹ *ᵥ u
  have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
  have huc : u = ∑ j : m, c j • fun r ↦ V r j := by
    rw [← mulVec_eq_sum_cols, mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
  rw [huc, mulVec_sum, mulVec_sum]
  simp_rw [mulVec_smul, hcol]

/-- **Dolean–Jolivet–Nataf spectral threshold bound**: for `B.PosDef`, symmetric `M`, and
nonnegative threshold `0 ≤ τ`, every `u : m → ℝ` satisfies
`((1 - pencilThresholdProj hB hM τ) *ᵥ u) ⬝ᵥ (M *ᵥ ((1 - pencilThresholdProj hB hM τ) *ᵥ u)) ≤
τ * (u ⬝ᵥ (B *ᵥ u))`. -/
theorem dotProduct_one_sub_pencilThresholdProj_mulVec_le {M B : Matrix m m ℝ}
    (hB : B.PosDef) (hM : M.IsSymm) {τ : ℝ} (hτ : 0 ≤ τ) (u : m → ℝ) :
    ((1 - pencilThresholdProj hB hM τ) *ᵥ u) ⬝ᵥ
        (M *ᵥ ((1 - pencilThresholdProj hB hM τ) *ᵥ u)) ≤
      τ * (u ⬝ᵥ (B *ᵥ u)) := by
  classical
  obtain ⟨V, d, hVd, _⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hB hM
  let c := V⁻¹ *ᵥ u
  let c_lo : m → ℝ := fun k ↦ if d k ≤ τ then c k else 0
  have hdet := (isUnit_iff_isUnit_det V).mp hVd.isUnit
  have hvc : V *ᵥ c = u := by rw [mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
  have hlo_vec : (1 - pencilThresholdProj hB hM τ) *ᵥ u = V *ᵥ c_lo := by
    rw [← hvc, mulVec_eq_sum_cols V c, mulVec_eq_sum_cols V c_lo, mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_smul, sub_mulVec, one_mulVec]
    by_cases hk : d k ≤ τ
    · have h0 : pencilThresholdProj hB hM τ *ᵥ (fun i ↦ V i k) = 0 := by
        refine pencilThresholdProj_mulVec_of_mem_lower hB hM ?_
        rw [IsPencilEigenbasis.pencilLowerSubspace_eq_span hVd τ]
        exact Submodule.subset_span ⟨k, hk, rfl⟩
      simp [c_lo, hk, h0]
    · have h1 : pencilThresholdProj hB hM τ *ᵥ (fun i ↦ V i k) = fun i ↦ V i k := by
        refine pencilThresholdProj_mulVec_of_mem_upper hB hM ?_
        rw [IsPencilEigenbasis.pencilUpperSubspace_eq_span hVd τ]
        exact Submodule.subset_span ⟨k, lt_of_not_ge hk, rfl⟩
      simp [c_lo, hk, h1]
  obtain ⟨hqB, _⟩ := pencilEigenbasis_quad_forms hVd c
  obtain ⟨_, hqM_lo⟩ := pencilEigenbasis_quad_forms hVd c_lo
  rw [hvc] at hqB
  rw [hlo_vec, hqM_lo, hqB, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : d k ≤ τ
  · simp only [c_lo, hk, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg (c k))
  · simp only [c_lo, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact mul_nonneg hτ (sq_nonneg (c k))

end DecidableThresholdProj

end PencilThreshold

/-! ### 4. Non-Diagonal `Fin 2` Witness and Negative-Threshold Sharpness Counterexample -/

section Witnesses

private def witnessNondiagB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma dotProduct_witnessNondiagB (v : Fin 2 → ℝ) :
    v ⬝ᵥ (witnessNondiagB *ᵥ v) = 2 * v 0 ^ 2 + 2 * v 0 * v 1 + 2 * v 1 ^ 2 := by
  have hmv : witnessNondiagB *ᵥ v = ![2 * v 0 + v 1, v 0 + 2 * v 1] := by
    ext i; fin_cases i <;>
      simp [witnessNondiagB, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmv, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma witnessNondiagB_posDef : witnessNondiagB.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessNondiagB]
  · simp only [star_trivial, dotProduct_witnessNondiagB]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (by ext i; fin_cases i <;> simp [hall.1, hall.2])
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- **Non-diagonal `Fin 2` witness** with `B = [[2, 1], [1, 2]]` and `M = 3 • 1`: certifies
non-symmetric oblique projection `bilinOrthProj`, `restrictedBilinEquiv` inverse formula,
`pencilMaxRayleigh M B = 3`, and nontrivial spectral threshold splitting at `τ = 2`. -/
theorem exists_bilinOrthProj_and_pencilThreshold_nondiag_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let G : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 0]}
    ∃ (hB : B.PosDef) (hM : M.IsSymm) (hwO : (![1, -2] : Fin 2 → ℝ) ∈ bilinOrthogonal B G),
      B 0 1 = 1 ∧
      ¬ (bilinOrthProj hB G).IsSymm ∧
      restrictedBilinEquiv hB G ⟨restrictedBilinPinv hB G *ᵥ ![1, -2],
        restrictedBilinPinv_mulVec_mem hB G ![1, -2]⟩ = ⟨![1, -2], hwO⟩ ∧
      IsPencilEigenpair M B 1 ![1, 1] ∧
      IsPencilEigenpair M B 3 ![1, -1] ∧
      pencilMaxRayleigh M B = 3 ∧
      pencilUpperSubspace M B 2 ≠ ⊥ ∧
      pencilLowerSubspace M B 2 ≠ ⊥ ∧
      (∀ u : Fin 2 → ℝ,
        ((1 - pencilThresholdProj hB hM 2) *ᵥ u) ⬝ᵥ
            (M *ᵥ ((1 - pencilThresholdProj hB hM 2) *ᵥ u)) ≤
          2 * (u ⬝ᵥ (B *ᵥ u))) := by
  dsimp only
  have hB : witnessNondiagB.PosDef := witnessNondiagB_posDef
  let M : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
  have hM : M.IsSymm := isSymm_one.smul 3
  let G : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 0]}
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hZ_inj : Function.Injective Z.mulVecLin := fun u v huv ↦ by
    ext j; fin_cases j
    simpa [Z, mulVec, dotProduct] using congr_fun huv 0
  have hZ_range : LinearMap.range Z.mulVecLin = G := by
    ext x
    simp only [LinearMap.mem_range, mulVecLin_apply, G, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, ?_⟩⟩
    · rw [← hc]; ext k; fin_cases k <;> simp [Z, mulVec, dotProduct]
    · rw [← hr]; ext k; fin_cases k <;> simp [Z, mulVec, dotProduct]
  have hZBZ_inv : (Zᵀ * witnessNondiagB * Z)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j
      simp [Z, witnessNondiagB, Function.swap, Matrix.mul_apply, Fin.sum_univ_two])
  have hproj_eq : bilinOrthProj hB G =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else (1 / 2 : ℝ)) else 0 := by
    rw [(bilinOrthProj_eq_basis_formula hB hZ_inj hZ_range).2, hZBZ_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, witnessNondiagB, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]
  have hnsym : ¬ (bilinOrthProj hB G).IsSymm := fun hsym ↦ by
    have h01 := congr_fun (congr_fun hsym.eq 0) 1
    rw [hproj_eq] at h01
    simp at h01
  have hwO : (![1, -2] : Fin 2 → ℝ) ∈ bilinOrthogonal witnessNondiagB G := by
    rw [mem_bilinOrthogonal_iff]
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mulVec_add, dotProduct_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [mulVec_smul, dotProduct_smul, hx, smul_zero]) hv
    rintro _ rfl
    have hmv : witnessNondiagB *ᵥ (![1, 0] : Fin 2 → ℝ) = ![2, 1] := by
      ext i; fin_cases i <;> simp [witnessNondiagB, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmv, dotProduct, Fin.sum_univ_two]
    norm_num
  have heig1 : IsPencilEigenpair M witnessNondiagB 1 ![1, 1] := by
    rw [isPencilEigenpair_iff]
    refine ⟨fun h ↦ by have := congr_fun h 0; norm_num at this, ?_⟩
    have hM1 : M *ᵥ (![1, 1] : Fin 2 → ℝ) = ![3, 3] := by
      ext i; fin_cases i <;> simp [M, smul_mulVec, one_mulVec]
    have hB1 : witnessNondiagB *ᵥ (![1, 1] : Fin 2 → ℝ) = ![3, 3] := by
      ext i; fin_cases i <;>
        simp [witnessNondiagB, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hM1, hB1, one_smul]
  have heig3 : IsPencilEigenpair M witnessNondiagB 3 ![1, -1] := by
    rw [isPencilEigenpair_iff]
    refine ⟨fun h ↦ by have := congr_fun h 0; norm_num at this, ?_⟩
    have hM3 : M *ᵥ (![1, -1] : Fin 2 → ℝ) = ![3, -3] := by
      ext i; fin_cases i <;> simp [M, smul_mulVec, one_mulVec]
    have hB3 : witnessNondiagB *ᵥ (![1, -1] : Fin 2 → ℝ) = ![1, -1] := by
      ext i; fin_cases i <;>
        simp [witnessNondiagB, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hM3, hB3]
    ext i; fin_cases i <;> norm_num
  have hM_quad : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (M *ᵥ v) = 3 * v 0 ^ 2 + 3 * v 1 ^ 2 := fun v ↦ by
    simp only [M, smul_mulVec, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hray_le : pencilMaxRayleigh M witnessNondiagB ≤ 3 := by
    rw [pencilMaxRayleigh_def]
    refine csSup_le ⟨3, ![1, -1], heig3.ne_zero, heig3.eq_rayleigh_div_of_posDef hB⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hpos : 0 < v ⬝ᵥ (witnessNondiagB *ᵥ v) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
    rw [div_le_iff₀ hpos, hM_quad, dotProduct_witnessNondiagB]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hray_ge : 3 ≤ pencilMaxRayleigh M witnessNondiagB := by
    have hle3 := dotProduct_mulVec_le_pencilMaxRayleigh hB hM (![1, -1])
    rw [hM_quad, dotProduct_witnessNondiagB] at hle3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle3
    linarith
  have hup_ne : pencilUpperSubspace M witnessNondiagB 2 ≠ ⊥ := by
    intro hbot
    have hmem : (![1, -1] : Fin 2 → ℝ) ∈ pencilUpperSubspace M witnessNondiagB 2 :=
      Submodule.subset_span ⟨3, by norm_num, heig3⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact heig3.ne_zero hmem
  have hlo_ne : pencilLowerSubspace M witnessNondiagB 2 ≠ ⊥ := by
    intro hbot
    have hmem : (![1, 1] : Fin 2 → ℝ) ∈ pencilLowerSubspace M witnessNondiagB 2 :=
      Submodule.subset_span ⟨1, by norm_num, heig1⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact heig1.ne_zero hmem
  exact ⟨hB, hM, hwO, rfl, hnsym, restrictedBilinEquiv_restrictedBilinPinv hB G hwO,
    heig1, heig3, le_antisymm hray_le hray_ge, hup_ne, hlo_ne,
    dotProduct_one_sub_pencilThresholdProj_mulVec_le hB hM (by norm_num)⟩

/-- **Sharpness counterexample for negative thresholds `τ < 0`**: for every `τ < 0`, on `Fin 2`
with `M = B = 1`, there exists `u : Fin 2 → ℝ` violating the spectral threshold inequality
`((1 - π_τ) u)ᵀ M ((1 - π_τ) u) ≤ τ (uᵀ B u)`. -/
theorem exists_not_pencilThreshold_bound_of_neg {τ : ℝ} (hτ : τ < 0) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (hB : B.PosDef) (hM : M.IsSymm) (u : Fin 2 → ℝ),
      ¬ (((1 - pencilThresholdProj hB hM τ) *ᵥ u) ⬝ᵥ
          (M *ᵥ ((1 - pencilThresholdProj hB hM τ) *ᵥ u)) ≤
        τ * (u ⬝ᵥ (B *ᵥ u))) := by
  classical
  dsimp only
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hB : I₂.PosDef := PosDef.one
  have hM : I₂.IsSymm := isSymm_one
  have hVd : IsPencilEigenbasis I₂ I₂ I₂ (fun _ ↦ 1) :=
    isPencilEigenbasis_iff.mpr ⟨by simp [I₂],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [I₂]⟩
  refine ⟨hB, hM, ![1, 0], ?_⟩
  have hproj_one : pencilThresholdProj hB hM τ = 1 := by
    rw [IsPencilEigenbasis.pencilThresholdProj_eq_sum_vecMulVec hB hM hVd τ]
    have hflt : Finset.univ.filter (fun _ : Fin 2 ↦ τ < (1 : ℝ)) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ by linarith
    rw [hflt, Fin.sum_univ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I₂, one_mulVec, vecMulVec_apply]
  rw [hproj_one, sub_self, zero_mulVec, zero_dotProduct]
  simp only [one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

end Witnesses

end Matrix
