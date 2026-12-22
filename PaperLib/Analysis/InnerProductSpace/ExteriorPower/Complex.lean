module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Hermitian inner product structure on complex exterior powers

Given a finite-dimensional complex inner product space `E`, we equip the `n`-th complex exterior
power `⋀[ℂ]^n E` with the canonical Hermitian inner product satisfying

`⟪v₁ ∧ ⋯ ∧ vₙ, w₁ ∧ ⋯ ∧ wₙ⟫_ℂ = det (⟪vⱼ, wᵢ⟫_ℂ)ᵢⱼ`,

together with the induced orthonormal basis `OrthonormalBasis.exteriorPowerComplex` indexed by
`n`-element subsets, Parseval identities, isometric invariance, Hadamard's inequality,
extensionality on decomposable elements, and orthogonal coordinate-subspace exterior projections.

## Main declarations

* `exteriorPower.instInnerProductSpaceComplex`: canonical `InnerProductSpace ℂ (⋀[ℂ]^n E)` for
  finite-dimensional `E`.
* `exteriorPower.inner_ιMulti_ιMulti_complex`, `exteriorPower.inner_ιMulti_self_complex`,
  `exteriorPower.norm_ιMulti_sq_complex`: Hermitian inner products and squared norms of complex
  blades as Gram determinants.
* `OrthonormalBasis.exteriorPowerComplex`: orthonormal basis of `⋀[ℂ]^n E` induced by an
  orthonormal basis of `E`.
* `exteriorPower.inner_map_map_complex`, `exteriorPower.norm_map_linearIsometry_complex`:
  complex linear isometries induce isometries on exterior powers.
* `exteriorPower.norm_ιMulti_le_prod_norm_complex`: Hadamard's inequality for complex blades.
* `exteriorPower.ext_inner_ιMulti_complex`, `exteriorPower.linearMap_ext_inner_ιMulti_complex`:
  extensionality on decomposable elements.
* `exteriorPower.map_starProjection_span_basis_eq`,
  `exteriorPower.map_starProjection_span_basis_complex_eq`: orthogonal projection onto a coordinate
  subspace `[e_I]` extracts the `I`-th exterior coordinate component.
* `exteriorPower.norm_sq_eq_sum_norm_map_starProjection_span`,
  `exteriorPower.norm_sq_eq_sum_norm_map_starProjection_span_complex`: Parseval identity over
  coordinate-subspace projections.

## References

* André L. G. Mandolesi, *Hermitian Geometry of Complex Multivectors, Determinants and
  Orientations*, arXiv:2403.17022 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Module Matrix Set.powersetCard
open scoped InnerProductSpace ComplexConjugate

namespace exteriorPower

section ComplexInner

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def complexInnerForm [FiniteDimensional ℂ E] (x y : ⋀[ℂ]^n E) : ℂ :=
  ∑ s, star (((stdOrthonormalBasis ℂ E).toBasis.exteriorPower n).repr x s) *
    ((stdOrthonormalBasis ℂ E).toBasis.exteriorPower n).repr y s

private lemma repr_ιMulti_eq_plucker {I : Type*} [Fintype I] [LinearOrder I]
    (b : OrthonormalBasis I ℂ E) (u : Fin n → E) (s : Set.powersetCard I n) :
    ((b.toBasis.exteriorPower n).repr (ιMulti ℂ n u)) s =
      TauCeti.plucker (fun i k ↦ b.repr (u i) k) s := by
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti, TauCeti.plucker_apply]
  refine congrArg Matrix.det (Matrix.ext fun a c ↦ ?_)
  simp [b.repr_apply_apply]

private lemma complexInnerForm_ιMulti_ιMulti [FiniteDimensional ℂ E] (u v : Fin n → E) :
    complexInnerForm (n := n) (ιMulti ℂ n u) (ιMulti ℂ n v) =
      (Matrix.of fun i j ↦ ⟪u j, v i⟫_ℂ).det := by
  classical
  let b := stdOrthonormalBasis ℂ E
  simp only [complexInnerForm, repr_ιMulti_eq_plucker]
  let xu : Fin n → Fin (finrank ℂ E) → ℂ := fun i k ↦ conj (b.repr (u i) k)
  let xv : Fin n → Fin (finrank ℂ E) → ℂ := fun i k ↦ b.repr (v i) k
  have h1 : (fun s ↦ star (TauCeti.plucker (fun i k ↦ b.repr (u i) k) s) *
      TauCeti.plucker (fun i k ↦ b.repr (v i) k) s) =
      fun s ↦ TauCeti.plucker xu s * TauCeti.plucker xv s := by
    ext s
    have hmap := TauCeti.plucker_map (starRingEnd ℂ) (fun i k ↦ b.repr (u i) k) s
    exact congrArg (· * TauCeti.plucker xv s) hmap.symm
  rw [h1, ← TauCeti.det_mul_transpose_eq_sum_plucker_mul, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply]
  dsimp only [xu, xv]
  rw [← b.repr.inner_map_map (u j) (v i), PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

/-- Canonical `InnerProductSpace.Core` structure on `⋀[ℂ]^n E` for finite-dimensional `E`. -/
@[no_expose] instance instInnerProductSpaceCoreComplex [FiniteDimensional ℂ E] :
    InnerProductSpace.Core ℂ (⋀[ℂ]^n E) where
  inner := complexInnerForm
  conj_inner_symm x y := by
    simp only [complexInnerForm, map_sum, map_mul, starRingEnd_apply, star_star]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  add_left x y z := by
    simp only [complexInnerForm, map_add, FunLike.coe_add, Pi.add_apply, star_add, add_mul,
      Finset.sum_add_distrib]
  smul_left x y c := by
    simp only [complexInnerForm, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      star_mul', mul_assoc, Finset.mul_sum, starRingEnd_apply]
  re_inner_nonneg x := by
    rw [complexInnerForm, map_sum]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    rw [Complex.star_def, RCLike.conj_mul]
    norm_cast
    exact sq_nonneg _
  definite x hx := by
    apply Module.Basis.ext_elem ((stdOrthonormalBasis ℂ E).toBasis.exteriorPower n)
    intro s
    have hre : ∑ t, ‖((stdOrthonormalBasis ℂ E).toBasis.exteriorPower n).repr x t‖ ^ 2 = 0 := by
      have h0 := congrArg RCLike.re hx
      simpa [complexInnerForm, Complex.star_def, RCLike.conj_mul, ← Complex.ofReal_pow] using h0
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg _).mp hre s
      (Finset.mem_univ s)
    simpa using hmem

/-- Canonical normed group on complex exterior powers of a finite-dimensional complex inner product
space. -/
instance instNormedAddCommGroupComplex [FiniteDimensional ℂ E] :
    NormedAddCommGroup (⋀[ℂ]^n E) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Canonical Hermitian inner product space structure on `⋀[ℂ]^n E` for finite-dimensional `E`. -/
instance instInnerProductSpaceComplex [FiniteDimensional ℂ E] :
    InnerProductSpace ℂ (⋀[ℂ]^n E) :=
  InnerProductSpace.ofCore _

/-- The Hermitian inner product of two complex decomposable blades equals the determinant of the
pairwise inner products `⟪u j, v i⟫_ℂ`. -/
theorem inner_ιMulti_ιMulti_complex [FiniteDimensional ℂ E] (u v : Fin n → E) :
    ⟪ιMulti ℂ n u, ιMulti ℂ n v⟫_ℂ = (Matrix.of fun i j ↦ ⟪u j, v i⟫_ℂ).det :=
  complexInnerForm_ιMulti_ιMulti u v

/-- The Hermitian self-pairing of a complex decomposable blade equals its Hermitian Gram
determinant. -/
theorem inner_ιMulti_self_complex [FiniteDimensional ℂ E] (v : Fin n → E) :
    ⟪ιMulti ℂ n v, ιMulti ℂ n v⟫_ℂ = (Matrix.gram ℂ v).det := by
  rw [inner_ιMulti_ιMulti_complex, ← Matrix.det_transpose]
  congr 1

/-- The squared norm of a complex decomposable blade is the real part of its Hermitian Gram
determinant. -/
theorem norm_ιMulti_sq_complex [FiniteDimensional ℂ E] (v : Fin n → E) :
    ‖ιMulti ℂ n v‖ ^ 2 = (Matrix.gram ℂ v).det.re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_ιMulti_self_complex]
  rfl

/-- As a complex scalar, the squared norm of a complex decomposable blade equals its Hermitian Gram
determinant. -/
theorem ofReal_norm_ιMulti_sq_complex [FiniteDimensional ℂ E] (v : Fin n → E) :
    ((‖ιMulti ℂ n v‖ ^ 2 : ℝ) : ℂ) = (Matrix.gram ℂ v).det := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ιMulti ℂ n v)
  rw [inner_ιMulti_self_complex] at h
  exact_mod_cast h.symm

/-- Hadamard's inequality for complex blades: `‖v₀ ∧ ⋯ ∧ vₙ₋₁‖ ≤ ∏ i, ‖v i‖`. -/
theorem norm_ιMulti_le_prod_norm_complex [FiniteDimensional ℂ E] (v : Fin n → E) :
    ‖ιMulti ℂ n v‖ ≤ ∏ i, ‖v i‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_ιMulti_sq_complex, ← Finset.prod_pow]
  exact Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) v

private lemma inner_ιMulti_family_of_orthonormal_complex [FiniteDimensional ℂ E]
    {I : Type*} [LinearOrder I] {v : I → E} (hv : Orthonormal ℂ v)
    (s t : Set.powersetCard I n) :
    ⟪ιMulti_family ℂ n v s, ιMulti_family ℂ n v t⟫_ℂ = if s = t then 1 else 0 := by
  classical
  simp only [ιMulti_family]
  split_ifs with h
  · subst h
    rw [inner_ιMulti_self_complex]
    simp [Matrix.gram_eq_one_iff_orthonormal.mpr (hv.comp _ (RelEmbedding.injective _))]
  · rw [inner_ιMulti_ιMulti_complex]
    obtain ⟨x, hxt, hxs⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp (.symm h)
    simp only [Set.mem_range, not_exists,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hxs hxt
    obtain ⟨i, rfl⟩ := hxt
    exact det_eq_zero_of_row_eq_zero i fun j ↦ hv.inner_eq_zero (hxs j)

end ComplexInner

end exteriorPower

section OrthonormalBasisComplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- An orthonormal basis of a finite-dimensional complex inner product space `E` induces an
orthonormal basis of `⋀[ℂ]^n E`, indexed by `n`-element subsets of the index type. -/
def OrthonormalBasis.exteriorPowerComplex (b : OrthonormalBasis I ℂ E) (n : ℕ) :
    OrthonormalBasis (Set.powersetCard I n) ℂ (⋀[ℂ]^n E) :=
  (b.toBasis.exteriorPower n).toOrthonormalBasis <| by
    rw [orthonormal_iff_ite]
    intro s t
    rw [exteriorPower.coe_basis, OrthonormalBasis.coe_toBasis]
    exact exteriorPower.inner_ιMulti_family_of_orthonormal_complex b.orthonormal s t

/-- The underlying algebraic basis of `b.exteriorPowerComplex n` is `b.toBasis.exteriorPower n`. -/
@[simp]
theorem OrthonormalBasis.toBasis_exteriorPowerComplex (b : OrthonormalBasis I ℂ E) (n : ℕ) :
    (b.exteriorPowerComplex n).toBasis = b.toBasis.exteriorPower n :=
  (b.toBasis.exteriorPower n).toBasis_toOrthonormalBasis _

/-- Each basis element of `b.exteriorPowerComplex n` is the exterior product of `b` along the
increasing enumeration of `s`. -/
theorem OrthonormalBasis.exteriorPowerComplex_apply (b : OrthonormalBasis I ℂ E) (n : ℕ)
    (s : Set.powersetCard I n) :
    b.exteriorPowerComplex n s =
      exteriorPower.ιMulti ℂ n (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [← OrthonormalBasis.coe_toBasis, b.toBasis_exteriorPowerComplex, exteriorPower.coe_basis,
    exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]

end OrthonormalBasisComplex

namespace exteriorPower

section ComplexLinearMaps

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {n : ℕ}

/-- The exterior power map induced by a complex linear isometry preserves the Hermitian inner
product. -/
theorem inner_map_map_complex (f : E →ₗᵢ[ℂ] F) (x y : ⋀[ℂ]^n E) :
    ⟪map n f.toLinearMap x, map n f.toLinearMap y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have key (u v : Fin n → E) :
      ⟪map n f.toLinearMap (ιMulti ℂ n u), map n f.toLinearMap (ιMulti ℂ n v)⟫_ℂ =
        ⟪ιMulti ℂ n u, ιMulti ℂ n v⟫_ℂ := by
    simp [map_apply_ιMulti, inner_ιMulti_ιMulti_complex, Function.comp_def]
  have hx : x ∈ Submodule.span ℂ (Set.range (ιMulti ℂ n)) := by rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    have hy : y ∈ Submodule.span ℂ (Set.range (ιMulti ℂ n)) := by rw [ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨v, rfl⟩ := hy; exact key u v
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, inner_add_right, hy, hz]
    | smul c y _ hy => simp only [map_smul, inner_smul_right, hy]
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, inner_add_left, hx, hz]
  | smul c x _ hx => simp only [map_smul, inner_smul_left, hx]

/-- The exterior power map induced by a complex linear isometry preserves norms. -/
theorem norm_map_linearIsometry_complex (f : E →ₗᵢ[ℂ] F) (x : ⋀[ℂ]^n E) :
    ‖map n f.toLinearMap x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_map_map_complex]

/-- Elements of `⋀[ℂ]^n E` are determined by their Hermitian inner products with complex blades. -/
theorem ext_inner_ιMulti_complex {x y : ⋀[ℂ]^n E}
    (h : ∀ v, ⟪x, ιMulti ℂ n v⟫_ℂ = ⟪y, ιMulti ℂ n v⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  intro z
  have hz : z ∈ Submodule.span ℂ (Set.range (ιMulti ℂ n)) := by rw [ιMulti_span]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨v, rfl⟩ := hz; exact h v
  | zero => simp
  | add a b _ _ ha hb => simp only [inner_add_right, ha, hb]
  | smul c a _ ha => simp only [inner_smul_right, ha]

omit [FiniteDimensional ℂ E] in
/-- Complex linear maps `⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^m F` agree when their values on blades have the same
Hermitian inner products with all blades. -/
theorem linearMap_ext_inner_ιMulti_complex {m : ℕ} {f g : ⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^m F}
    (h : ∀ v w, ⟪f (ιMulti ℂ n v), ιMulti ℂ m w⟫_ℂ = ⟪g (ιMulti ℂ n v), ιMulti ℂ m w⟫_ℂ) :
    f = g :=
  linearMap_ext (AlternatingMap.ext fun v ↦ ext_inner_ιMulti_complex (h v))

end ComplexLinearMaps

section CoordinateProjections

private lemma map_starProjection_span_basis_eq_aux {𝕜 E I : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Fintype I] [LinearOrder I]
    (b : OrthonormalBasis I 𝕜 E) (p : ℕ) (s : Set.powersetCard I p) (B : ⋀[𝕜]^p E) :
    map p (Submodule.span 𝕜
        (Set.range (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))).starProjection.toLinearMap B =
      ((b.toBasis.exteriorPower p).repr B s) • (b.toBasis.exteriorPower p s) := by
  classical
  set e_s : Fin p → E := b ∘ Set.powersetCard.ofFinEmbEquiv.symm s
  set P := (Submodule.span 𝕜 (Set.range e_s)).starProjection.toLinearMap
  have hB : B ∈ Submodule.span 𝕜 (Set.range (ιMulti 𝕜 p)) := by rw [ιMulti_span]; trivial
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    apply (b.toBasis.exteriorPower p).repr.injective
    ext t
    rw [basis_repr_apply, map_apply_ιMulti, ιMultiDual_apply_ιMulti, map_smul, Basis.repr_self,
      Finsupp.smul_single, Finsupp.single_apply]
    by_cases hts : t = s
    · subst t
      simp only [ite_true, smul_eq_mul, mul_one, basis_repr_apply, ιMultiDual_apply_ιMulti]
      refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      simp only [Matrix.of_apply, Function.comp_apply]
      set idx : I := Set.powersetCard.ofFinEmbEquiv.symm s j
      have hmem : b idx ∈ Submodule.span 𝕜 (Set.range e_s) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hcoord : b.toBasis.coord idx (P (v i)) = ⟪b idx, P (v i)⟫_𝕜 := by
        simp [b.repr_apply_apply]
      have hcoordv : b.toBasis.coord idx (v i) = ⟪b idx, v i⟫_𝕜 := by
        simp [b.repr_apply_apply]
      rw [hcoord, hcoordv]
      dsimp only [P]
      have hproj :
          ⟪b idx, (Submodule.span 𝕜 (Set.range e_s)).starProjection (v i)⟫_𝕜 = ⟪b idx, v i⟫_𝕜 := by
        rw [← Submodule.inner_starProjection_left_eq_right
          (Submodule.span 𝕜 (Set.range e_s)),
          Submodule.starProjection_eq_self_iff.mpr hmem]
      exact hproj
    · simp only [hts, ite_false]
      obtain ⟨idx, hidx_t, hidx_s⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp hts
      obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t idx).mpr hidx_t
      refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
      simp only [Matrix.of_apply, Function.comp_apply, hj]
      have hcoord : b.toBasis.coord idx (P (v i)) = ⟪b idx, P (v i)⟫_𝕜 := by
        simp [b.repr_apply_apply]
      rw [hcoord]
      have horth : b idx ∈ (Submodule.span 𝕜 (Set.range e_s))ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨k, rfl⟩ := hz
          have hk_s : Set.powersetCard.ofFinEmbEquiv.symm s k ∈ s.val :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k, rfl⟩
          have hne : Set.powersetCard.ofFinEmbEquiv.symm s k ≠ idx := fun heq ↦
            hidx_s (heq ▸ hk_s)
          exact b.orthonormal.inner_eq_zero hne
        | zero => simp
        | add a c _ _ ha hc => simp [inner_add_left, ha, hc]
        | smul c a _ ha => simp [inner_smul_left, ha]
      exact Submodule.inner_left_of_mem_orthogonal
        ((Submodule.span 𝕜 (Set.range e_s)).starProjection_apply_mem (v i)) horth
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_apply, add_smul, hx, hy]
  | smul c x _ hx => simp only [map_smul, smul_apply, smul_eq_mul, smul_smul, hx]

/-- Orthogonally projecting a real `p`-vector onto a coordinate subspace `[e_s]` extracts the `s`-th
component of its expansion in `b.exteriorPower p`. -/
theorem map_starProjection_span_basis_eq {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [LinearOrder I]
    (b : OrthonormalBasis I ℝ E) (p : ℕ) (s : Set.powersetCard I p) (B : ⋀[ℝ]^p E) :
    map p (Submodule.span ℝ
        (Set.range (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))).starProjection.toLinearMap B =
      ((b.exteriorPower p).repr B s) • (b.exteriorPower p s) := by
  rw [map_starProjection_span_basis_eq_aux, ← b.toBasis_exteriorPower p,
    (b.exteriorPower p).coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]

/-- Orthogonally projecting a complex `p`-vector onto a coordinate subspace `[e_s]` extracts the
`s`-th component of its expansion in `b.exteriorPowerComplex p`. -/
theorem map_starProjection_span_basis_complex_eq {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [LinearOrder I]
    (b : OrthonormalBasis I ℂ E) (p : ℕ) (s : Set.powersetCard I p) (B : ⋀[ℂ]^p E) :
    map p (Submodule.span ℂ
        (Set.range (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))).starProjection.toLinearMap B =
      ((b.exteriorPowerComplex p).repr B s) • (b.exteriorPowerComplex p s) := by
  rw [map_starProjection_span_basis_eq_aux, ← b.toBasis_exteriorPowerComplex p,
    (b.exteriorPowerComplex p).coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]

/-- Parseval identity for real exterior powers: `‖B‖^2` is the sum of squared norms of the
orthogonal projections of `B` onto the coordinate `p`-planes. -/
theorem norm_sq_eq_sum_norm_map_starProjection_span {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [LinearOrder I]
    (b : OrthonormalBasis I ℝ E) (p : ℕ) (B : ⋀[ℝ]^p E) :
    ‖B‖ ^ 2 = ∑ s : Set.powersetCard I p,
      ‖map p (Submodule.span ℝ
        (Set.range (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))).starProjection.toLinearMap B‖ ^
        2 := by
  have hparse := ((b.exteriorPower p).sum_sq_norm_inner_right B).symm
  refine hparse.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [map_starProjection_span_basis_eq, norm_smul, (b.exteriorPower p).norm_eq_one s, mul_one,
    OrthonormalBasis.repr_apply_apply]

/-- Parseval identity for complex exterior powers: `‖B‖^2` is the sum of squared norms of the
orthogonal projections of `B` onto the coordinate `p`-planes. -/
theorem norm_sq_eq_sum_norm_map_starProjection_span_complex {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [LinearOrder I]
    (b : OrthonormalBasis I ℂ E) (p : ℕ) (B : ⋀[ℂ]^p E) :
    ‖B‖ ^ 2 = ∑ s : Set.powersetCard I p,
      ‖map p (Submodule.span ℂ
        (Set.range (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))).starProjection.toLinearMap B‖ ^
        2 := by
  have hparse := ((b.exteriorPowerComplex p).sum_sq_norm_inner_right B).symm
  refine hparse.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [map_starProjection_span_basis_complex_eq, norm_smul,
    (b.exteriorPowerComplex p).norm_eq_one s, mul_one, OrthonormalBasis.repr_apply_apply]

end CoordinateProjections

end exteriorPower
