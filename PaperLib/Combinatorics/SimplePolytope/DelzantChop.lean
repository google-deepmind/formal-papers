module

public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import TauCeti.Geometry.Toric.Delzant.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Unimodular Integer Bases, Delzant $H$-Polytopes, Smooth Face Chops, and Hyperplane Polytopes

This module develops unimodular integer bases, Delzant $H$-polytopes (`GeomHPolytope`), their
exact bridge to `TauCeti.Toric.IsDelzant`, smooth geometric face chops preserving simplicity and
Delzantness while realizing combinatorial shaving, and an affine-hyperplane adapter
(`HyperplaneHPolytope`) for polytopes in $\{x : V \to \mathbb{R} \mid \sum_v x_v = c\}$.

## Main declarations

- `IsUnimodularBasis`, `IsZBasis`, `isUnimodularBasis_iff_abs_det_eq_one`,
  `isUnimodularBasis_iff_det_eq_one_or_neg_one`, `isUnimodularBasis_pi_single_one`,
  `isUnimodularBasis_neg_single`, `IsUnimodularBasis.comp_equiv`,
  `IsUnimodularBasis.update_add_sum`, `IsUnimodularBasis.update_add`,
  `isZBasis_iff_isUnimodularBasis`, `isUnimodularBasis_iff_exists_basis`.
- `GeomHPolytope.IsDelzantInStdBasis`, `GeomHPolytope.IsDelzantPolytope`,
  `GeomHPolytope.isDelzantInStdBasis_iff_tauCeti_isDelzant`.
- `GeomHPolytope.chop`, `GeomHPolytope.mem_chop_carrier_iff`,
  `GeomHPolytope.IsCompactSimpleHPolytope.exists_chop_good`,
  `GeomHPolytope.IsDelzantInStdBasis.exists_chop_good`.
- `HyperplaneHPolytope`, `HyperplaneHPolytope.toGeomHPolytope`,
  `HyperplaneHPolytope.nonempty_faceSet_toGeomHPolytope_iff`,
  `HyperplaneHPolytope.nonempty_faceSet_iff_of_hasCompleteNormalFan`.
- `GeomHPolytope.stdCube`, `GeomHPolytope.isCompactSimpleHPolytope_stdCube`,
  `GeomHPolytope.isDelzantInStdBasis_stdCube`, and `[Nontrivial]` separation witnesses.
-/

public section
open scoped Pointwise

open scoped Matrix

/-! ### 1. Integer unimodular bases and $\mathbb{Z}$-bases -/

section UnimodularBasis

section DecEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family `v : ι → ι → ℤ` is a *unimodular basis* if the matrix with rows `v i` has unit
determinant in `ℤ` (equivalently `det = ±1`). -/
def IsUnimodularBasis (v : ι → ι → ℤ) : Prop := IsUnit (Matrix.of v).det

lemma isUnimodularBasis_def (v : ι → ι → ℤ) :
    IsUnimodularBasis v = IsUnit (Matrix.of v).det := by rfl

@[simp, grind =]
lemma isUnimodularBasis_iff {v : ι → ι → ℤ} :
    IsUnimodularBasis v ↔ IsUnit (Matrix.of v).det := Iff.rfl

lemma isUnimodularBasis_iff_abs_det_eq_one {v : ι → ι → ℤ} :
    IsUnimodularBasis v ↔ |(Matrix.of v).det| = 1 := Int.isUnit_iff_abs_eq

lemma isUnimodularBasis_iff_det_eq_one_or_neg_one {v : ι → ι → ℤ} :
    IsUnimodularBasis v ↔ (Matrix.of v).det = 1 ∨ (Matrix.of v).det = -1 := Int.isUnit_iff

lemma isUnimodularBasis_neg_single (s : ι → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsUnimodularBasis (fun i : ι ↦ (Pi.single i (s i) : ι → ℤ)) := by
  rw [isUnimodularBasis_iff, show Matrix.of (fun i : ι ↦ (Pi.single i (s i) : ι → ℤ)) =
    Matrix.diagonal s by ext i j; simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm],
    Matrix.det_diagonal]
  exact Finset.prod_induction s (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun i _ ↦ Int.isUnit_iff.mpr (hs i)

lemma isUnimodularBasis_pi_single_one :
    IsUnimodularBasis (fun i : ι ↦ (Pi.single i (1 : ℤ) : ι → ℤ)) :=
  isUnimodularBasis_neg_single (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)

/-- Reindexing the vector family by a bijection `e : ι ≃ ι` preserves unimodularity. -/
lemma IsUnimodularBasis.comp_equiv {v : ι → ι → ℤ} (hv : IsUnimodularBasis v) (e : ι ≃ ι) :
    IsUnimodularBasis (v ∘ e) := by
  rw [isUnimodularBasis_iff_abs_det_eq_one] at hv ⊢
  rwa [show Matrix.of (v ∘ e) = (Matrix.of v).submatrix e (Equiv.refl ι) from rfl,
    Matrix.abs_det_submatrix_equiv_equiv]

/-- Replacing row `i` by `v i + ∑ j ∈ S, v j` when `i ∉ S` preserves unimodularity. -/
theorem IsUnimodularBasis.update_add_sum {v : ι → ι → ℤ} (hv : IsUnimodularBasis v)
    {i : ι} {S : Finset ι} (hi : i ∉ S) :
    IsUnimodularBasis (Function.update v i (v i + ∑ j ∈ S, v j)) := by
  rw [isUnimodularBasis_iff] at hv ⊢
  have hrow : (1 : ℤ) • Matrix.of v i + ∑ j ∈ S, (1 : ℤ) • Matrix.of v j = v i + ∑ j ∈ S, v j := by
    simp only [one_smul]; rfl
  have hmat : Matrix.of (Function.update v i (v i + ∑ j ∈ S, v j)) =
      (Matrix.of v).updateRow i ((1 : ℤ) • Matrix.of v i + ∑ j ∈ S, (1 : ℤ) • Matrix.of v j) := by
    rw [hrow]; ext k l; by_cases hki : k = i; · subst hki; simp
    · simp [hki]
  rw [hmat, Matrix.det_updateRow_sum_aux (Matrix.of v) S hi (fun _ ↦ 1) 1, one_smul]; exact hv

/-- Replacing row `i` by `v i + v j` when `i ≠ j` preserves unimodularity. -/
theorem IsUnimodularBasis.update_add {v : ι → ι → ℤ} (hv : IsUnimodularBasis v)
    {i j : ι} (hij : i ≠ j) : IsUnimodularBasis (Function.update v i (v i + v j)) := by
  simpa using hv.update_add_sum (S := {j}) (Finset.notMem_singleton.mpr hij)

/-- Replacing row `i` by `-v i` preserves unimodularity. -/
lemma IsUnimodularBasis.update_neg {v : ι → ι → ℤ} (hv : IsUnimodularBasis v) (i : ι) :
    IsUnimodularBasis (Function.update v i (-v i)) := by
  rw [isUnimodularBasis_iff] at hv ⊢
  have hmat : Matrix.of (Function.update v i (-v i)) =
      (Matrix.of v).updateRow i ((-1 : ℤ) • Matrix.of v i) := by
    ext k l; by_cases hki : k = i; · subst hki; simp
    · simp [hki]
  rw [hmat, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]; exact isUnit_neg_one.mul hv

end DecEq

section ZBasis

variable {ι : Type*} [Fintype ι]

/-- A family `v : ι → ι → ℤ` is a *$\mathbb{Z}$-basis* if every `w : ι → ℤ` expands uniquely as
an integer linear combination `∑ i, c i • v i = w`. -/
def IsZBasis (v : ι → ι → ℤ) : Prop := ∀ w : ι → ℤ, ∃! c : ι → ℤ, ∑ i, c i • v i = w

lemma isZBasis_def (v : ι → ι → ℤ) :
    IsZBasis v = ∀ w : ι → ℤ, ∃! c : ι → ℤ, ∑ i, c i • v i = w := by rfl

@[simp, grind =]
lemma isZBasis_iff {v : ι → ι → ℤ} :
    IsZBasis v ↔ ∀ w : ι → ℤ, ∃! c : ι → ℤ, ∑ i, c i • v i = w := Iff.rfl

private lemma sum_smul_eq_vecMul (v : ι → ι → ℤ) (c : ι → ℤ) :
    ∑ i, c i • v i = c ᵥ* Matrix.of v := by ext j; simp [Matrix.vecMul, dotProduct]

/-- A square integer family is a $\mathbb{Z}$-basis of $\mathbb{Z}^\iota$ if and only if its row
matrix is unimodular. -/
theorem isZBasis_iff_isUnimodularBasis [DecidableEq ι] {v : ι → ι → ℤ} :
    IsZBasis v ↔ IsUnimodularBasis v := by
  rw [isZBasis_iff, isUnimodularBasis_iff]
  constructor
  · intro h
    have hbij : Function.Bijective (Matrix.of v)ᵀ.mulVecLin :=
      ⟨fun c₁ c₂ heq ↦ by
        obtain ⟨_, _, huniq⟩ := h (∑ i, c₁ i • v i)
        refine (huniq c₁ rfl).trans (huniq c₂ ?_).symm
        dsimp only; rw [sum_smul_eq_vecMul, sum_smul_eq_vecMul, ← Matrix.mulVec_transpose,
          ← Matrix.mulVec_transpose]
        simpa [Matrix.mulVecLin_apply] using heq.symm,
       fun w ↦ by
        obtain ⟨c, hc, _⟩ := h w
        exact ⟨c, by rw [Matrix.mulVecLin_apply, ← Matrix.vecMul_transpose,
          Matrix.transpose_transpose, ← sum_smul_eq_vecMul]; exact hc⟩⟩
    let e := LinearEquiv.ofBijective (Matrix.of v)ᵀ.mulVecLin hbij
    let B : Matrix ι ι ℤ := LinearMap.toMatrix' (e.symm : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    have hmul : B * (Matrix.of v)ᵀ = 1 := by
      apply Matrix.toLin'.injective; ext y j
      simpa [B, e, Matrix.mulVecLin_mul, Matrix.mulVecLin_one] using
        congr_fun (e.symm_apply_apply (Pi.single y 1)) j
    have hu : IsUnit (Matrix.of v)ᵀ.det := Matrix.isUnit_det_of_left_inverse hmul
    rwa [Matrix.det_transpose] at hu
  · intro hv w
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (Matrix.of v)).mpr hv
    refine ⟨w ᵥ* (↑U⁻¹ : Matrix ι ι ℤ), ?_, fun c hc ↦ ?_⟩
    · dsimp only
      rw [sum_smul_eq_vecMul, Matrix.vecMul_vecMul, ← hU, Units.inv_mul, Matrix.vecMul_one]
    · dsimp only at hc; rw [sum_smul_eq_vecMul] at hc
      rw [← Matrix.vecMul_one c, ← Units.mul_inv U, ← Matrix.vecMul_vecMul, hU, hc]

/-- Equivalently, `v : ι → ι → ℤ` is unimodular if and only if there is a `Module.Basis ι ℤ (ι → ℤ)`
realizing `v`. -/
theorem isUnimodularBasis_iff_exists_basis [DecidableEq ι] {v : ι → ι → ℤ} :
    IsUnimodularBasis v ↔ ∃ b : Module.Basis ι ℤ (ι → ℤ), ∀ i, b i = v i := by
  rw [← isZBasis_iff_isUnimodularBasis, isZBasis_iff]
  constructor
  · intro h
    let f : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) :=
      { toFun := fun c ↦ ∑ i, c i • v i
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext j; simp [Finset.sum_apply, Finset.mul_sum, mul_assoc] }
    have hbij : Function.Bijective f :=
      ⟨fun c₁ c₂ heq ↦ by
        obtain ⟨_, _, huniq⟩ := h (f c₁)
        exact (huniq c₁ rfl).trans (huniq c₂ heq.symm).symm,
       fun w ↦ by obtain ⟨c, hc, _⟩ := h w; exact ⟨c, hc⟩⟩
    refine ⟨(Pi.basisFun ℤ ι).map (LinearEquiv.ofBijective f hbij), fun i ↦ ?_⟩
    have hbi : ((Pi.basisFun ℤ ι).map (LinearEquiv.ofBijective f hbij)) i =
        f (Pi.single i (1 : ℤ)) := by simp [Pi.basisFun_apply]
    rw [hbi]; simp [f, Pi.single_apply]
  · rintro ⟨b, hb⟩ w
    refine ⟨b.equivFun w, by simpa [hb] using b.sum_repr w, fun c hc ↦ ?_⟩
    have hc' : b.equivFun.symm c = w := by simpa [Module.Basis.equivFun_symm_apply, hb] using hc
    exact (b.equivFun.apply_symm_apply c).symm.trans (congr_arg b.equivFun hc')

/-- Every unimodular integer family casts to an `ℝ`-linearly independent family. -/
theorem IsUnimodularBasis.linearIndependent_real [DecidableEq ι] {v : ι → ι → ℤ}
    (hv : IsUnimodularBasis v) : LinearIndependent ℝ (fun i j ↦ (v i j : ℝ)) := by
  rw [isUnimodularBasis_iff] at hv
  have hdet_ne : ((Matrix.of fun i j ↦ (v i j : ℝ))).det ≠ 0 := by
    have hmap : (Matrix.of v).map (Int.castRingHom ℝ) = Matrix.of (fun i j ↦ (v i j : ℝ)) := rfl
    have hcast : ((Matrix.of v).det : ℝ) = (Matrix.of fun i j ↦ (v i j : ℝ)).det :=
      hmap ▸ (Int.castRingHom ℝ).map_det (Matrix.of v)
    rw [← hcast]; exact Int.cast_ne_zero.mpr hv.ne_zero
  by_contra hnot; exact hdet_ne (Matrix.det_eq_zero_of_not_linearIndependent_rows hnot)

/-- A non-unimodular shear witness in dimension `2` showing `IsUnimodularBasis` is nontrivial. -/
theorem not_isUnimodularBasis_shear_fin_two :
    ¬ IsUnimodularBasis (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => ![2, 0] | ⟨1, _⟩ => ![0, 1]) := by
  rw [isUnimodularBasis_iff_det_eq_one_or_neg_one]
  have hdet : (Matrix.of (fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => (![2, 0] : Fin 2 → ℤ) | ⟨1, _⟩ => ![0, 1])).det = 2 := by
    rw [Matrix.det_fin_two]; decide
  rw [hdet]; omega

end ZBasis

end UnimodularBasis

/-! ### 2. Delzant $H$-polytopes and bridge to `TauCeti.Toric.IsDelzant` -/

namespace GeomHPolytope

section Delzant

variable {F : Type*} {n : ℕ}

/-- Convert an integer vector `v : Fin n → ℤ` to a real vector `Fin n → ℝ`. -/
def intVecToReal (v : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

lemma intVecToReal_def (v : Fin n → ℤ) : intVecToReal v = fun i ↦ (v i : ℝ) := by rfl

@[simp, grind =]
lemma intVecToReal_apply (v : Fin n → ℤ) (i : Fin n) : intVecToReal v i = (v i : ℝ) := by rfl

@[simp]
lemma intVecToReal_add (u v : Fin n → ℤ) :
    intVecToReal (u + v) = intVecToReal u + intVecToReal v := by ext i; simp

@[simp]
lemma intVecToReal_neg (u : Fin n → ℤ) : intVecToReal (-u) = -intVecToReal u := by ext i; simp

@[simp]
lemma intVecToReal_sum {α : Type*} (s : Finset α) (u : α → Fin n → ℤ) :
    intVecToReal (∑ a ∈ s, u a) = ∑ a ∈ s, intVecToReal (u a) := by ext i; simp

/-- A compact simple $H$-polytope `P` is *Delzant in the standard basis* of $\mathbb{R}^n$ with
respect to integer outer normals `v : F → Fin n → ℤ` if each `P.normal f` equals `v f` (cast to
`ℝ`) and at every vertex `w ∈ P.vertices`, the active outer normals form a unimodular basis of
$\mathbb{Z}^n$. -/
structure IsDelzantInStdBasis [Fintype F] (P : GeomHPolytope F n) (v : F → Fin n → ℤ) : Prop where
  /-- `P` is a compact simple $H$-polytope. -/
  isCompactSimple : P.IsCompactSimpleHPolytope
  /-- Every outer normal of `P` equals the integer vector `v f` cast to `ℝ`. -/
  normal_eq : ∀ f : F, P.normal f = intVecToReal (v f)
  /-- At every vertex `w`, the active outer normals form a unimodular basis of `ℤⁿ`. -/
  vertex_unimodular : ∀ w ∈ P.vertices,
    ∃ e : Fin n ≃ P.activeFacets w, IsUnimodularBasis (fun i ↦ v (e i).val)

lemma isDelzantInStdBasis_iff [Fintype F] {P : GeomHPolytope F n} {v : F → Fin n → ℤ} :
    P.IsDelzantInStdBasis v ↔
      P.IsCompactSimpleHPolytope ∧ (∀ f : F, P.normal f = intVecToReal (v f)) ∧
      (∀ w ∈ P.vertices, ∃ e : Fin n ≃ P.activeFacets w, IsUnimodularBasis (fun i ↦ v (e i).val)) :=
  ⟨fun h ↦ ⟨h.isCompactSimple, h.normal_eq, h.vertex_unimodular⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Transporting a `GeomHPolytope` by an `ℝ`-linear equivalence on normals. -/
noncomputable def mapNormals (P : GeomHPolytope F n) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    GeomHPolytope F n where
  normal f := A (P.normal f)
  bound f := P.bound f

@[simp, grind =]
lemma mapNormals_normal (P : GeomHPolytope F n) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (f : F) :
    (P.mapNormals A).normal f = A (P.normal f) := by rfl

@[simp, grind =]
lemma mapNormals_bound (P : GeomHPolytope F n) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (f : F) :
    (P.mapNormals A).bound f = P.bound f := by rfl

/-- A `GeomHPolytope F n` is a *Delzant polytope* if there exists a change-of-frame linear
equivalence `A`, positive facet rescalings `lam`, and integer outer normals `v` such that
`(P.rescale lam).mapNormals A` is Delzant in the standard basis. -/
def IsDelzantPolytope [Fintype F] (P : GeomHPolytope F n) : Prop :=
  ∃ (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (lam : F → ℝ) (v : F → Fin n → ℤ),
    (∀ f, 0 < lam f) ∧ ((P.rescale lam).mapNormals A).IsDelzantInStdBasis v

lemma isDelzantPolytope_def [Fintype F] (P : GeomHPolytope F n) :
    P.IsDelzantPolytope =
      ∃ (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (lam : F → ℝ) (v : F → Fin n → ℤ),
        (∀ f, 0 < lam f) ∧ ((P.rescale lam).mapNormals A).IsDelzantInStdBasis v := by rfl

@[simp, grind =]
lemma isDelzantPolytope_iff [Fintype F] {P : GeomHPolytope F n} :
    P.IsDelzantPolytope ↔
      ∃ (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (lam : F → ℝ) (v : F → Fin n → ℤ),
        (∀ f, 0 < lam f) ∧ ((P.rescale lam).mapNormals A).IsDelzantInStdBasis v := Iff.rfl

theorem IsDelzantInStdBasis.isDelzantPolytope [Fintype F] {P : GeomHPolytope F n}
    {v : F → Fin n → ℤ} (hP : P.IsDelzantInStdBasis v) : P.IsDelzantPolytope := by
  refine ⟨LinearEquiv.refl ℝ (Fin n → ℝ), fun _ ↦ 1, v, fun _ ↦ one_pos, ?_⟩
  have heq : (P.rescale fun _ ↦ 1).mapNormals (LinearEquiv.refl ℝ (Fin n → ℝ)) = P := by
    ext f i <;> simp
  rwa [heq]

/-! #### Bridge to `TauCeti.Toric.IsDelzant` -/

/-- Canonical continuous linear isomorphism `Fin n → ℝ ≃L[ℝ] StrongDual ℝ (Fin n → ℝ)` via dot
product `x ↦ (u ↦ u ⬝ᵥ x)`. -/
noncomputable def dotStrongDualEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ u ⬝ᵥ x
          map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ x
          map_smul' := fun r u ↦ by simp [smul_dotProduct] }
      invFun := fun φ i ↦ φ (Pi.single i 1)
      map_add' := fun _ _ ↦ by ext u; simp [dotProduct_add]
      map_smul' := fun _ _ ↦ by ext u; simp [dotProduct_smul]
      left_inv := fun _ ↦ by ext i; simp [dotProduct, Pi.single_apply]
      right_inv := fun φ ↦ by
        ext u
        have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu, map_sum]
        simp [dotProduct] }

@[simp]
lemma dotStrongDualEquiv_apply (n : ℕ) (x u : Fin n → ℝ) :
    dotStrongDualEquiv n x u = u ⬝ᵥ x := by rfl

@[simp]
lemma dotStrongDualEquiv_symm_apply (n : ℕ) (φ : StrongDual ℝ (Fin n → ℝ)) (i : Fin n) :
    (dotStrongDualEquiv n).symm φ i = φ (Pi.single i 1) := by rfl

private lemma intCastAddHom_apply (v : Fin n → ℤ) :
    ((Int.castAddHom ℝ).compLeft (Fin n)) v = intVecToReal v := rfl

/-- The `TauCeti.Toric.facetPolyhedron` associated with inward normals `-v` and lower bounds
`-P.bound` is the exact image of `P.carrier` under `dotStrongDualEquiv n`. -/
theorem facetPolyhedron_eq_image_carrier {P : GeomHPolytope F n} {v : F → Fin n → ℤ}
    (hnorm : ∀ f, P.normal f = intVecToReal (v f)) :
    TauCeti.Toric.facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
      (fun f ↦ -v f) (fun f ↦ -P.bound f) = dotStrongDualEquiv n '' P.carrier := by
  ext φ; rw [TauCeti.Toric.mem_facetPolyhedron]
  constructor
  · intro hφ
    refine ⟨(dotStrongDualEquiv n).symm φ, mem_carrier_iff.mpr fun f ↦ ?_,
      (dotStrongDualEquiv n).apply_symm_apply φ⟩
    have hf := hφ f
    have hdot : P.normal f ⬝ᵥ (dotStrongDualEquiv n).symm φ =
        φ (((Int.castAddHom ℝ).compLeft (Fin n)) (v f)) := by
      have h1 := dotStrongDualEquiv_apply n ((dotStrongDualEquiv n).symm φ) (P.normal f)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h1
      rw [← h1, hnorm f, intCastAddHom_apply]
    rw [map_neg, map_neg] at hf; linarith
  · rintro ⟨x, hx, rfl⟩ f
    rw [map_neg, dotStrongDualEquiv_apply, neg_dotProduct, intCastAddHom_apply, ← hnorm f]
    exact neg_le_neg (mem_carrier_iff.mp hx f)

private lemma activeSet_dotStrongDualEquiv {P : GeomHPolytope F n} {v : F → Fin n → ℤ}
    [Fintype F] (hnorm : ∀ f, P.normal f = intVecToReal (v f)) (x : Fin n → ℝ) :
    TauCeti.activeSet
      (TauCeti.Toric.facetPairing ((Int.castAddHom ℝ).compLeft (Fin n)) (fun f ↦ -v f))
      (fun f ↦ -P.bound f) (dotStrongDualEquiv n x) = (P.activeFacets x : Set F) := by
  ext f
  simp only [TauCeti.mem_activeSet, TauCeti.Toric.facetPairing_apply, dotStrongDualEquiv_apply,
    map_neg, intCastAddHom_apply, neg_inj, ← hnorm f, Finset.mem_coe, mem_activeFacets_iff]

/-- Equivalence with `TauCeti.Toric.IsDelzant`: for a `GeomHPolytope F n` with integer outer
normals `v`, being Delzant in the standard basis (`IsDelzantInStdBasis`) is equivalent to
`TauCeti.Toric.IsDelzant` for the inward normals `-v` and lower bounds `-P.bound` in the standard
lattice `ℤⁿ ⊆ ℝⁿ`. -/
theorem isDelzantInStdBasis_iff_tauCeti_isDelzant [Fintype F] {P : GeomHPolytope F n}
    {v : F → Fin n → ℤ} (hnorm : ∀ f, P.normal f = intVecToReal (v f)) :
    P.IsDelzantInStdBasis v ↔
      TauCeti.Toric.IsDelzant ((Int.castAddHom ℝ).compLeft (Fin n))
        (fun f ↦ -v f) (fun f ↦ -P.bound f) := by
  classical
  set iL := (Int.castAddHom ℝ).compLeft (Fin n)
  set u := fun f ↦ -v f; set c := fun f ↦ -P.bound f; set e := dotStrongDualEquiv n
  have hlat : TauCeti.Toric.IsIntegralLattice iL := TauCeti.Toric.isIntegralLattice_intCast n
  have himg : TauCeti.Toric.facetPolyhedron iL u c = e '' P.carrier :=
    facetPolyhedron_eq_image_carrier hnorm
  have hact : ∀ x, TauCeti.activeSet (TauCeti.Toric.facetPairing iL u) c (e x) =
      (P.activeFacets x : Set F) := activeSet_dotStrongDualEquiv hnorm
  have hmem_symm : ∀ φ ∈ TauCeti.Toric.facetPolyhedron iL u c, e.symm φ ∈ P.carrier := fun φ hφ ↦ by
    rw [himg] at hφ; rcases hφ with ⟨y, hy, rfl⟩; simpa using hy
  have hspan_neg : ∀ S : Set F,
      Submodule.span ℝ ((fun f ↦ iL (u f)) '' S) = Submodule.span ℝ (P.normal '' S) := fun S ↦ by
    have him : (fun f ↦ iL (u f)) '' S = -(P.normal '' S) := by
      ext y; simp only [Set.mem_image, Set.mem_neg]
      exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, by simp [← h, u, iL, intCastAddHom_apply, hnorm f]⟩,
        fun ⟨f, hf, h⟩ ↦ ⟨f, hf, by simp [u, iL, intCastAddHom_apply, ← hnorm f, h]⟩⟩
    rw [him, Submodule.span_neg]
  have hext_iff : ∀ x, e x ∈ (TauCeti.Toric.facetPolyhedron iL u c).extremePoints ℝ ↔
      x ∈ P.carrier ∧ Submodule.span ℝ (P.normal '' (P.activeFacets x : Set F)) = ⊤ := fun x ↦ by
    rw [TauCeti.Toric.mem_extremePoints_facetPolyhedron_iff_span_eq_top, himg,
      e.injective.mem_set_image, hact x, hspan_neg]
  have hsmooth_iff : ∀ x, TauCeti.Toric.IsSmoothVertex iL u c (e x) ↔
      ∃ σe : Fin n ≃ P.activeFacets x, IsUnimodularBasis (fun i ↦ v (σe i).val) := fun x ↦ by
    rw [TauCeti.Toric.isSmoothVertex_def]
    let eqA : TauCeti.activeSet (TauCeti.Toric.facetPairing iL u) c (e x) ≃ P.activeFacets x :=
      Equiv.subtypeEquivRight (fun f ↦ by rw [hact x, Finset.mem_coe])
    constructor
    · rintro ⟨b, hb⟩
      let bA := b.reindex eqA
      have hcard_eq : Fintype.card (P.activeFacets x) = Fintype.card (Fin n) := by
        have h1 := Module.finrank_eq_card_basis bA
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
        rw [Fintype.card_fin]; exact h1.symm
      let σe : Fin n ≃ P.activeFacets x := (Fintype.equivOfCardEq hcard_eq).symm
      refine ⟨σe, isUnimodularBasis_iff_exists_basis.mpr
        ⟨(bA.reindex σe.symm).map (LinearEquiv.neg ℤ), fun i ↦ ?_⟩⟩
      have hbi : bA (σe i) = -v (σe i).val := by simpa [bA, eqA, u] using hb (eqA.symm (σe i))
      simp [hbi]
    · rintro ⟨σe, huni⟩
      have huni_neg : IsUnimodularBasis (fun i ↦ -v (σe i).val) := by
        rw [isUnimodularBasis_iff] at huni ⊢
        rw [show Matrix.of (fun i ↦ -v (σe i).val) = -(Matrix.of fun i ↦ v (σe i).val) from rfl,
          Matrix.det_neg]
        exact (isUnit_neg_one.pow _).mul huni
      obtain ⟨b, hb⟩ := isUnimodularBasis_iff_exists_basis.mp huni_neg
      exact ⟨b.reindex (σe.trans eqA.symm), fun j ↦ by simp [hb, u, eqA]⟩
  constructor
  · intro hP
    refine ⟨himg ▸ e.toContinuousLinearMap.lipschitzWith.isBounded_image
      hP.isCompactSimple.isBounded, fun φ hφ ↦ ?_, fun f ↦ ?_⟩
    · rw [← e.apply_symm_apply φ] at hφ ⊢; set x := e.symm φ
      obtain ⟨hxP, hspan⟩ := (hext_iff x).mp hφ
      have hli := hP.isCompactSimple.geomSimple (P.activeFacets x)
        ⟨x, (subset_activeFacets_iff_mem_faceSet hxP).mp Finset.Subset.rfl⟩
      have hcard : (P.activeFacets x).card = n := by
        have h1 : Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun f : P.activeFacets x ↦ P.normal f.val)) =
            Module.finrank ℝ (Fin n → ℝ) := by
          rw [show Set.range (fun f : P.activeFacets x ↦ P.normal f.val) =
            P.normal '' (P.activeFacets x : Set F) by ext y; simp, hspan, finrank_top]
        rw [finrank_span_eq_card hli, Fintype.card_coe, Module.finrank_fin_fun] at h1; exact h1
      exact (hsmooth_iff x).mpr (hP.vertex_unimodular x (mem_vertices_iff.mpr ⟨hxP, hcard⟩))
    · obtain ⟨x, hxP, hxf⟩ := hP.isCompactSimple.irredundant f
      exact ⟨e x, himg ▸ ⟨x, hxP, rfl⟩, by rw [hact x, hxf, Finset.coe_singleton]⟩
  · intro hD
    have hbdd : Bornology.IsBounded P.carrier := by
      have h1 := e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hD.isBounded
      rwa [show (e.symm.toContinuousLinearMap '' TauCeti.Toric.facetPolyhedron iL u c) =
        P.carrier by rw [himg, Set.image_image]; ext y; simp] at h1
    have hint : P.strictInterior.Nonempty := by
      obtain ⟨φ, hφP, hφact⟩ := hD.exists_activeSet_eq_empty hlat.injective
      refine ⟨e.symm φ, mem_strictInterior_iff.mpr fun f ↦
        (mem_carrier_iff.mp (hmem_symm φ hφP) f).lt_of_ne fun heq ↦ ?_⟩
      have hmem : f ∈ (P.activeFacets (e.symm φ) : Set F) :=
        Finset.mem_coe.mpr (mem_activeFacets_iff.mpr heq)
      rw [← hact (e.symm φ), e.apply_symm_apply φ, hφact] at hmem; exact hmem
    have hirr : ∀ f : F, ∃ x ∈ P.carrier, P.activeFacets x = {f} := fun f ↦ by
      obtain ⟨φ, hφP, hφf⟩ := hD.irredundant f
      refine ⟨e.symm φ, hmem_symm φ hφP, Finset.coe_injective ?_⟩
      rw [← hact (e.symm φ), e.apply_symm_apply φ, hφf, Finset.coe_singleton]
    have hsimp : ∀ σ : Finset F, (P.faceSet σ).Nonempty →
        LinearIndependent ℝ (fun f : σ ↦ P.normal f.val) := fun σ ⟨x, hx⟩ ↦ by
      obtain ⟨hxP, hxσ⟩ := mem_faceSet_iff.mp hx
      have hxφ : e x ∈ TauCeti.Toric.facetPolyhedron iL u c := himg ▸ ⟨x, hxP, rfl⟩
      obtain ⟨φv, hφv, hsub⟩ := TauCeti.Toric.exists_mem_extremePoints_activeSet_subset
        hD.isCompact hxφ
      set w := e.symm φv
      obtain ⟨σe, huni⟩ := (hsmooth_iff w).mp (hD.isSmoothVertex _ (by simpa [w] using hφv))
      have hσsub : σ ⊆ P.activeFacets w := fun f hf ↦ by
        have hf1 : f ∈ TauCeti.activeSet (TauCeti.Toric.facetPairing iL u) c (e x) := by
          rw [hact x]; exact Finset.mem_coe.mpr (mem_activeFacets_iff.mpr (hxσ f hf))
        have hf2 : f ∈ TauCeti.activeSet (TauCeti.Toric.facetPairing iL u) c (e w) := by
          simpa [w] using hsub hf1
        rw [hact w] at hf2; exact Finset.mem_coe.mp hf2
      have hli_all : LinearIndependent ℝ (fun i : Fin n ↦ P.normal (σe i).val) := by
        have h1 := huni.linearIndependent_real
        rwa [show (fun i : Fin n ↦ P.normal (σe i).val) = (fun i j ↦ (v (σe i).val j : ℝ)) by
          ext i j; rw [hnorm (σe i).val, intVecToReal_apply]]
      let emb : σ → Fin n := fun f ↦ σe.symm ⟨f.val, hσsub f.property⟩
      have hcomp := hli_all.comp emb fun _ _ hab ↦
        Subtype.ext (Subtype.mk.inj (σe.symm.injective hab))
      rwa [show (fun i : Fin n ↦ P.normal (σe i).val) ∘ emb = fun f : σ ↦ P.normal f.val by
        ext f j; simp [emb]] at hcomp
    refine ⟨⟨hbdd, hint, hirr, hsimp⟩, hnorm, fun w hw ↦ ?_⟩
    obtain ⟨hwP, hwcard⟩ := mem_vertices_iff.mp hw
    have hli_w := hsimp (P.activeFacets w)
      ⟨w, (subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩
    have hspan_w : Submodule.span ℝ (P.normal '' (P.activeFacets w : Set F)) = ⊤ := by
      rw [show P.normal '' (P.activeFacets w : Set F) =
        Set.range (fun f : P.activeFacets w ↦ P.normal f.val) by ext y; simp]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli_w, Fintype.card_coe, hwcard, Module.finrank_fin_fun]
    exact (hsmooth_iff w).mp (hD.isSmoothVertex _ ((hext_iff w).mpr ⟨hwP, hspan_w⟩))

end Delzant

/-! ### 3. Smooth geometric face chops -/

section SmoothChop

variable {F : Type*} {n : ℕ}

/-- Smooth geometric face chop of `P : GeomHPolytope F n` along `G` at depth `ε : ℝ`, adjoining
facet `none` with outer normal `∑ f ∈ G, P.normal f` and bound `(∑ f ∈ G, P.bound f) - ε`. -/
def chop (P : GeomHPolytope F n) (G : Finset F) (ε : ℝ) : GeomHPolytope (Option F) n where
  normal | none => ∑ f ∈ G, P.normal f | some f => P.normal f
  bound | none => (∑ f ∈ G, P.bound f) - ε | some f => P.bound f

@[simp, grind =] lemma chop_normal_none (P : GeomHPolytope F n) (G : Finset F) (ε : ℝ) :
    (P.chop G ε).normal none = ∑ f ∈ G, P.normal f := by rfl

@[simp, grind =] lemma chop_normal_some (P : GeomHPolytope F n) (G : Finset F) (ε : ℝ) (f : F) :
    (P.chop G ε).normal (some f) = P.normal f := by rfl

@[simp, grind =] lemma chop_bound_none (P : GeomHPolytope F n) (G : Finset F) (ε : ℝ) :
    (P.chop G ε).bound none = (∑ f ∈ G, P.bound f) - ε := by rfl

@[simp, grind =] lemma chop_bound_some (P : GeomHPolytope F n) (G : Finset F) (ε : ℝ) (f : F) :
    (P.chop G ε).bound (some f) = P.bound f := by rfl

/-- The carrier of `P.chop G ε` consists of points `x ∈ P.carrier` whose slack sum
`∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x)` is at least `ε`. -/
lemma mem_chop_carrier_iff {P : GeomHPolytope F n} {G : Finset F} {ε : ℝ} {x : Fin n → ℝ} :
    x ∈ (P.chop G ε).carrier ↔
      x ∈ P.carrier ∧ ε ≤ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) := by
  rw [mem_carrier_iff, mem_carrier_iff, Option.forall]
  simp only [chop_normal_none, chop_bound_none, chop_normal_some, chop_bound_some,
    sum_dotProduct, Finset.sum_sub_distrib]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩

lemma chop_carrier_subset (P : GeomHPolytope F n) (G : Finset F) (ε : ℝ) :
    (P.chop G ε).carrier ⊆ P.carrier := fun _ hx ↦ (mem_chop_carrier_iff.mp hx).1

/-- Integer outer normals of `P.chop G ε` obtained from integer normals `v` of `P`. -/
def chopIntNormal (v : F → Fin n → ℤ) (G : Finset F) : Option F → Fin n → ℤ
  | none => ∑ f ∈ G, v f
  | some f => v f

@[simp, grind =]
lemma chopIntNormal_none (v : F → Fin n → ℤ) (G : Finset F) :
    chopIntNormal v G none = ∑ f ∈ G, v f := by rfl

@[simp, grind =]
lemma chopIntNormal_some (v : F → Fin n → ℤ) (G : Finset F) (f : F) :
    chopIntNormal v G (some f) = v f := by rfl

private lemma sum_slack_nonneg {P : GeomHPolytope F n} {G : Finset F} {x : Fin n → ℝ}
    (hx : x ∈ P.carrier) : 0 ≤ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) :=
  Finset.sum_nonneg fun f _ ↦ sub_nonneg.mpr (mem_carrier_iff.mp hx f)

private lemma sum_slack_eq_zero_iff {P : GeomHPolytope F n} {G : Finset F} {x : Fin n → ℝ}
    (hx : x ∈ P.carrier) :
    ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) = 0 ↔ x ∈ P.faceSet G := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun f _ ↦ sub_nonneg.mpr (mem_carrier_iff.mp hx f)),
    mem_faceSet_iff]
  exact ⟨fun h ↦ ⟨hx, fun f hf ↦ (sub_eq_zero.mp (h f hf)).symm⟩,
    fun ⟨_, h⟩ f hf ↦ sub_eq_zero.mpr (h f hf).symm⟩

private lemma exists_pos_step_slack [Finite F] {P : GeomHPolytope F n}
    {σ : Finset F} {x d : Fin n → ℝ} (hx : ∀ f ∉ σ, P.normal f ⬝ᵥ x < P.bound f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ f ∉ σ, P.normal f ⬝ᵥ (x + t • d) < P.bound f := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hc : (Finset.univ \ σ).Nonempty
  · set M := ∑ f : F, |P.normal f ⬝ᵥ d| + 1
    have hM : 0 < M := by
      have : 0 ≤ ∑ f : F, |P.normal f ⬝ᵥ d| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    set m := Finset.inf' (Finset.univ \ σ) hc fun f ↦ P.bound f - P.normal f ⬝ᵥ x
    have hm : 0 < m := (Finset.lt_inf'_iff hc).mpr fun f hf ↦
      sub_pos.mpr (hx f (Finset.mem_sdiff.mp hf).2)
    refine ⟨m / M, div_pos hm hM, fun t ⟨ht0, htlt⟩ f hf ↦ ?_⟩
    have hfm : m ≤ P.bound f - P.normal f ⬝ᵥ x :=
      Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩)
    have hfM : |P.normal f ⬝ᵥ d| ≤ M := by
      have : |P.normal f ⬝ᵥ d| ≤ ∑ g : F, |P.normal g ⬝ᵥ d| :=
        Finset.single_le_sum (f := fun g ↦ |P.normal g ⬝ᵥ d|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ f)
      linarith
    have hprod : t * |P.normal f ⬝ᵥ d| < m :=
      (mul_le_mul_of_nonneg_left hfM ht0.le).trans_lt <|
        (mul_lt_mul_of_pos_right htlt hM).trans_eq (div_mul_cancel₀ _ hM.ne')
    have hle : t * (P.normal f ⬝ᵥ d) ≤ t * |P.normal f ⬝ᵥ d| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hc
    refine ⟨1, one_pos, fun _ _ f hf ↦ ?_⟩
    have hmem : f ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩
    rw [hc] at hmem; exact (Finset.notMem_empty f hmem).elim

private lemma exists_edge_ray_point [Fintype F] [DecidableEq F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {G : Finset F} {ε₀ : ℝ}
    (hε₀ : ∀ w ∈ P.vertices, w ∉ P.faceSet G → ε₀ ≤ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ w))
    {σ : Finset F} (hnotG : ¬ G ⊆ σ) (hσG : (P.faceSet (σ ∪ G)).Nonempty)
    {ε : ℝ} (hεpos : 0 < ε) (hεlt : ε < ε₀) :
    ∃ x ∈ P.faceSet σ, ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) = ε := by
  obtain ⟨f₀, hf₀G, hf₀not⟩ := Finset.not_subset.mp hnotG
  obtain ⟨w, hwv, _, hsubw⟩ := hP.exists_vertex_superset hσG
  obtain ⟨hwP, hwcard⟩ := mem_vertices_iff.mp hwv
  set τ := P.activeFacets w
  have hf₀τ : f₀ ∈ τ := hsubw (Finset.mem_union_right σ hf₀G)
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq
    ⟨w, (subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩ hwcard
  set dir : Fin n → ℝ := -u ⟨f₀, hf₀τ⟩
  have hdir_dot : ∀ g : τ, P.normal g.val ⬝ᵥ dir = if g.val = f₀ then -1 else 0 := fun g ↦ by
    simp only [dir, dotProduct_neg, hu ⟨f₀, hf₀τ⟩ g]
    by_cases hgf : g.val = f₀
    · have hge : g = ⟨f₀, hf₀τ⟩ := Subtype.ext hgf; simp [hge]
    · have hge : g ≠ ⟨f₀, hf₀τ⟩ := fun h ↦ hgf (congr_arg Subtype.val h); simp [hgf, hge]
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ w + t • dir ∈ P.carrier}
  have hdir_ne : dir ≠ 0 := fun h0 ↦ by have h1 := hdir_dot ⟨f₀, hf₀τ⟩; simp [h0] at h1
  have hSbdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hP.isBounded
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(R + ‖w‖) / ‖dir‖, fun t ⟨ht0, hwt⟩ ↦ ?_⟩
    have h1 : ‖w + t • dir‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hwt
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0,
      le_div_iff₀ (norm_pos_iff.mpr hdir_ne)]
    calc
      t * ‖dir‖ = ‖t • dir‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
      _ = ‖(w + t • dir) - w‖ := by simp
      _ ≤ ‖w + t • dir‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ R + ‖w‖ := by gcongr
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_Ici.inter (P.isClosed_carrier.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))) hSbdd
  obtain ⟨tMax, ⟨htMax0, htMaxP⟩, hmax⟩ := hScomp.exists_isMaxOn
    ⟨0, le_rfl, by simpa using hwP⟩ continuousOn_id
  set w' := w + tMax • dir
  have hdot_w' : ∀ f : F, P.normal f ⬝ᵥ w' = P.normal f ⬝ᵥ w + tMax * (P.normal f ⬝ᵥ dir) :=
    fun f ↦ by simp [w', dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hex_new : ∃ f₁ ∉ τ, P.normal f₁ ⬝ᵥ w' = P.bound f₁ := by
    by_contra! hno
    obtain ⟨δ, hδpos, hδ⟩ := exists_pos_step_slack (d := dir) (σ := τ)
      (fun f hf ↦ (mem_carrier_iff.mp htMaxP f).lt_of_ne (hno f hf))
    have hstepP : w' + (δ / 2) • dir ∈ P.carrier := mem_carrier_iff.mpr fun f ↦ by
      by_cases hfτ : f ∈ τ
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_dot ⟨f, hfτ⟩]
        have hle := mem_carrier_iff.mp htMaxP f; split_ifs <;> linarith
      · exact (hδ (δ / 2) ⟨by linarith, by linarith⟩ f hfτ).le
    have hle : tMax + δ / 2 ≤ tMax :=
      hmax ⟨by linarith, by simpa [w', add_assoc, add_smul] using hstepP⟩
    linarith
  obtain ⟨f₁, hf₁not, hf₁eq⟩ := hex_new
  have htMax_pos : 0 < tMax := htMax0.lt_of_ne' fun h0 ↦ hf₁not <| by
    have hw'w : w' = w := by simp [w', h0]
    rw [hw'w] at hf₁eq; exact mem_activeFacets_iff.mpr hf₁eq
  have hsub_ins : insert f₁ (τ.erase f₀) ⊆ P.activeFacets w' := fun g hg ↦ by
    rcases Finset.mem_insert.mp hg with rfl | hge
    · exact mem_activeFacets_iff.mpr hf₁eq
    · have hgτ := Finset.mem_of_mem_erase hge
      rw [mem_activeFacets_iff, hdot_w' g, hdir_dot ⟨g, hgτ⟩]
      simp [Finset.ne_of_mem_erase hge, mem_activeFacets_iff.mp hgτ]
  have hcard_ins : (insert f₁ (τ.erase f₀)).card = n := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hf₁not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hf₀τ, hwcard]
    have : 0 < τ.card := Finset.card_pos.mpr ⟨f₀, hf₀τ⟩; omega
  have hw'v : w' ∈ P.vertices :=
    (hP.mem_vertices_of_card_eq ((subset_activeFacets_iff_mem_faceSet htMaxP).mp hsub_ins)
      hcard_ins).1
  have hw'notG : w' ∉ P.faceSet G := fun hG ↦ by
    have h1 := (mem_faceSet_iff.mp hG).2 f₀ hf₀G
    rw [hdot_w' f₀, hdir_dot ⟨f₀, hf₀τ⟩, mem_activeFacets_iff.mp hf₀τ] at h1
    simp at h1; linarith
  have hGsub : G ⊆ τ := Finset.subset_union_right.trans hsubw
  have hslack_ray : ∀ t : ℝ, ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ (w + t • dir)) = t := fun t ↦ by
    have hterm : ∀ f ∈ G, P.bound f - P.normal f ⬝ᵥ (w + t • dir) = if f = f₀ then t else 0 :=
      fun f hf ↦ by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mem_activeFacets_iff.mp (hGsub hf),
          hdir_dot ⟨f, hGsub hf⟩]
        split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hf₀G]
  have hε_le : ε ≤ tMax := hεlt.le.trans (hslack_ray tMax ▸ hε₀ w' hw'v hw'notG)
  have hxP : w + ε • dir ∈ P.carrier := by
    refine P.convex_carrier.segment_subset hwP htMaxP
      ⟨1 - ε / tMax, ε / tMax, sub_nonneg.mpr ((div_le_one htMax_pos).mpr hε_le),
        div_nonneg hεpos.le htMax_pos.le, by ring, ?_⟩
    simp only [w', smul_add, smul_smul]
    rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul, div_mul_cancel₀ ε htMax_pos.ne']
  refine ⟨w + ε • dir, mem_faceSet_iff.mpr ⟨hxP, fun f hf ↦ ?_⟩, hslack_ray ε⟩
  have hfτ : f ∈ τ := hsubw (Finset.mem_union_left G hf)
  have hfne : f ≠ f₀ := fun h ↦ hf₀not (h ▸ hf)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_dot ⟨f, hfτ⟩, hfne, ↓reduceIte,
    mul_zero, add_zero, mem_activeFacets_iff.mp hfτ]

/-- **Small smooth face chops preserve compactness, simplicity, and realize combinatorial shaving**:
for a compact simple $H$-polytope `P` and a nonempty face `G` of codimension `≥ 2`, there exists
`ε₀ > 0` such that for every `ε ∈ Set.Ioo 0 ε₀`, `P.chop G ε` is a compact simple $H$-polytope
whose geometric facet nerve is the exact combinatorial shaving of `P.geomNerve` along `G`. -/
theorem IsCompactSimpleHPolytope.exists_chop_good [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {G : Finset F}
    (hGcard : 2 ≤ G.card) (hGne : (P.faceSet G).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      (P.chop G ε).IsCompactSimpleHPolytope ∧
      (∀ S : Finset F,
        S.map ⟨some, Option.some_injective F⟩ ∈ (P.chop G ε).geomNerve ↔
          S ∈ P.geomNerve ∧ ¬ G ⊆ S) ∧
      (∀ S : Finset F,
        insert none (S.map ⟨some, Option.some_injective F⟩) ∈ (P.chop G ε).geomNerve ↔
          S ∈ P.geomNerve ∧ ¬ G ⊆ S ∧ S ∪ G ∈ P.geomNerve) := by
  classical
  have hGnontriv : G.Nontrivial := Finset.one_lt_card.mp (by omega)
  have hVfin : P.vertices.Finite := hP.finite_vertices
  let Vout : Finset (Fin n → ℝ) := hVfin.toFinset.filter (fun w ↦ w ∉ P.faceSet G)
  have hVout_ne : Vout.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hPsubG : P.carrier ⊆ P.faceSet G := by
      rw [hP.carrier_eq_convexHull_vertices]
      refine (P.convex_faceSet G).convexHull_subset_iff.mpr fun w hw ↦ ?_
      by_contra hnot
      have hmem : w ∈ Vout := Finset.mem_filter.mpr ⟨hVfin.mem_toFinset.mpr hw, hnot⟩
      rw [hemp] at hmem; exact Finset.notMem_empty w hmem
    obtain ⟨f₁, _, f₂, hf₂G, hfne⟩ := hGnontriv
    obtain ⟨x, hxP, hxact⟩ := hP.irredundant f₁
    have hf₂act : f₂ ∈ P.activeFacets x :=
      mem_activeFacets_iff.mpr ((mem_faceSet_iff.mp (hPsubG hxP)).2 f₂ hf₂G)
    rw [hxact] at hf₂act; exact hfne (Finset.mem_singleton.mp hf₂act).symm
  set εV : ℝ := Finset.inf' Vout hVout_ne fun w ↦ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ w)
  have hεV_pos : 0 < εV := (Finset.lt_inf'_iff hVout_ne).mpr fun w hw ↦ by
    have ⟨hwv, hwnotG⟩ := Finset.mem_filter.mp hw
    have hwP := (mem_vertices_iff.mp (hVfin.mem_toFinset.mp hwv)).1
    exact (sum_slack_nonneg hwP).lt_of_ne' fun h0 ↦ hwnotG ((sum_slack_eq_zero_iff hwP).mp h0)
  have hεV_le : ∀ w ∈ P.vertices, w ∉ P.faceSet G →
      εV ≤ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ w) := fun w hw hnotG ↦
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hVfin.mem_toFinset.mpr hw, hnotG⟩)
  choose xF hxFP hxFact using hP.irredundant
  have hFne : (Finset.univ : Finset F).Nonempty :=
    let ⟨f₀, _⟩ := hGnontriv.nonempty; ⟨f₀, Finset.mem_univ f₀⟩
  set εF : ℝ := Finset.inf' Finset.univ hFne fun f ↦ ∑ g ∈ G, (P.bound g - P.normal g ⬝ᵥ xF f)
  have hεF_pos : 0 < εF := (Finset.lt_inf'_iff hFne).mpr fun f _ ↦
    (sum_slack_nonneg (hxFP f)).lt_of_ne' fun h0 ↦ by
      obtain ⟨g₁, hg₁G, hg₁ne⟩ := hGnontriv.exists_ne f
      have hg₁act : g₁ ∈ P.activeFacets (xF f) :=
        mem_activeFacets_iff.mpr ((mem_faceSet_iff.mp ((sum_slack_eq_zero_iff (hxFP f)).mp h0)).2
          g₁ hg₁G)
      rw [hxFact f] at hg₁act; exact hg₁ne (Finset.mem_singleton.mp hg₁act)
  obtain ⟨w₀, hw₀v, _, hGsubw₀⟩ := hP.exists_vertex_superset hGne
  obtain ⟨hw₀P, hw₀card⟩ := mem_vertices_iff.mp hw₀v
  set τ₀ := P.activeFacets w₀
  obtain ⟨u₀, hu₀⟩ := hP.exists_dual_vectors_of_card_eq
    ⟨w₀, (subset_activeFacets_iff_mem_faceSet hw₀P).mp Finset.Subset.rfl⟩ hw₀card
  set uG : Fin n → ℝ := -∑ f : τ₀, if f.val ∈ G then u₀ f else 0
  set dG : Fin n → ℝ := -∑ f : τ₀, if f.val ∉ G then u₀ f else 0
  have hdual_ind : ∀ (p : F → Prop) [DecidablePred p] (g : τ₀),
      P.normal g.val ⬝ᵥ (-∑ f : τ₀, if p f.val then u₀ f else 0) = if p g.val then -1 else 0 := by
    intro p _ g
    simp only [dotProduct_neg, dotProduct_sum]
    have hsum : (∑ f : τ₀, P.normal g.val ⬝ᵥ (if p f.val then u₀ f else 0)) =
        if p g.val then 1 else 0 := by
      rw [Finset.sum_eq_single g]
      · split_ifs <;> [simpa using hu₀ g g; simp]
      · intro b _ hne; split_ifs <;> [simp [hu₀ b g, Ne.symm hne]; simp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; split_ifs <;> simp
  have huG_dot : ∀ g : τ₀, P.normal g.val ⬝ᵥ uG = if g.val ∈ G then -1 else 0 := hdual_ind (· ∈ G)
  have hdG_dot : ∀ g : τ₀, P.normal g.val ⬝ᵥ dG = if g.val ∈ G then 0 else -1 := fun g ↦ by
    have h := hdual_ind (· ∉ G) g; by_cases hg : g.val ∈ G <;> simpa [dG, hg] using h
  obtain ⟨δG, hδG_pos, hδG⟩ := exists_pos_step_slack (d := dG) (σ := τ₀)
    (fun f hf ↦ (mem_carrier_iff.mp hw₀P f).lt_of_ne fun heq ↦ hf (mem_activeFacets_iff.mpr heq))
  set xG : Fin n → ℝ := w₀ + (δG / 2) • dG
  have hxG_strict : ∀ f ∉ G, P.normal f ⬝ᵥ xG < P.bound f := fun f hf ↦ by
    by_cases hfτ : f ∈ τ₀
    · simp only [xG, dotProduct_add, dotProduct_smul, smul_eq_mul, mem_activeFacets_iff.mp hfτ,
        hdG_dot ⟨f, hfτ⟩, hf, ↓reduceIte]; linarith
    · exact hδG (δG / 2) ⟨by linarith, by linarith⟩ f hfτ
  have hxG : xG ∈ P.faceSet G := mem_faceSet_iff.mpr ⟨mem_carrier_iff.mpr fun f ↦ by
    by_cases hfG : f ∈ G
    · simp only [xG, dotProduct_add, dotProduct_smul, smul_eq_mul,
        mem_activeFacets_iff.mp (hGsubw₀ hfG), hdG_dot ⟨f, hGsubw₀ hfG⟩, hfG, ↓reduceIte,
        mul_zero, add_zero, le_rfl]
    · exact (hxG_strict f hfG).le, fun f hf ↦ by
      simp only [xG, dotProduct_add, dotProduct_smul, smul_eq_mul,
        mem_activeFacets_iff.mp (hGsubw₀ hf), hdG_dot ⟨f, hGsubw₀ hf⟩, hf, ↓reduceIte,
        mul_zero, add_zero]⟩
  obtain ⟨δu, hδu_pos, hδu⟩ := exists_pos_step_slack (d := uG) (σ := G) hxG_strict
  have hGpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr (by omega)
  have hGne0 : (G.card : ℝ) ≠ 0 := hGpos.ne'
  set εG : ℝ := (G.card : ℝ) * δu / 2
  refine ⟨min εV (min εF εG), lt_min hεV_pos (lt_min hεF_pos (by positivity)),
    fun ε ⟨hεpos, hεlt⟩ ↦ ?_⟩
  have hεltV : ε < εV := hεlt.trans_le (min_le_left _ _)
  have hεltF : ε < εF := hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεltG : ε < εG := hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h2ε_lt : 2 * ε / (G.card : ℝ) < δu := by
    rw [div_lt_iff₀ hGpos]; have : 2 * εG = δu * G.card := by simp [εG]; ring
    linarith
  have h1ε_lt : ε / (G.card : ℝ) < δu :=
    lt_trans (div_lt_div_of_pos_right (by linarith) hGpos) h2ε_lt
  set Q := P.chop G ε
  have hdisj_slack : ∀ (S : Finset F), ¬ (P.faceSet (S ∪ G)).Nonempty →
      ∀ y ∈ P.faceSet S, εV ≤ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ y) := fun S hno y hy ↦ by
    have hyconv : y ∈ convexHull ℝ (P.vertices ∩ P.faceSet S) := by
      rwa [← hP.faceSet_eq_convexHull_vertices ⟨y, hy⟩]
    rw [mem_convexHull_iff_exists_fintype] at hyconv
    obtain ⟨ι, _, μ, wfn, hμ0, hμ1, hwfn, hsum⟩ := hyconv
    have hw_le : ∀ i : ι, εV ≤ ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ wfn i) := fun i ↦
      hεV_le (wfn i) (hwfn i).1 fun hmemG ↦ hno ⟨wfn i, mem_faceSet_iff.mpr
        ⟨(mem_faceSet_iff.mp (hwfn i).2).1, fun f hf ↦ (Finset.mem_union.mp hf).elim
          ((mem_faceSet_iff.mp (hwfn i).2).2 f) ((mem_faceSet_iff.mp hmemG).2 f)⟩⟩
    have hcalc : ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ y) =
        ∑ i : ι, μ i * ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ wfn i) := by
      rw [← hsum]; simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ ↦ by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    rw [hcalc]
    calc
      εV = ∑ i : ι, μ i * εV := by rw [← Finset.sum_mul, hμ1, one_mul]
      _ ≤ ∑ i : ι, μ i * ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ wfn i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw_le i) (hμ0 i)
  let emb : F ↪ Option F := ⟨some, Option.some_injective F⟩
  have hnerve_some : ∀ S : Finset F, S.map emb ∈ Q.geomNerve ↔ S ∈ P.geomNerve ∧ ¬ G ⊆ S := by
    intro S; simp only [mem_geomNerve_iff]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxQ, hxS⟩ := mem_faceSet_iff.mp hx
      obtain ⟨hxP, hxslack⟩ := mem_chop_carrier_iff.mp hxQ
      refine ⟨⟨x, mem_faceSet_iff.mpr ⟨hxP, fun f hf ↦
        hxS (some f) (Finset.mem_map.mpr ⟨f, hf, rfl⟩)⟩⟩, fun hGS ↦ ?_⟩
      have h0 : ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) = 0 := Finset.sum_eq_zero fun f hf ↦
        sub_eq_zero.mpr (hxS (some f) (Finset.mem_map.mpr ⟨f, hGS hf, rfl⟩)).symm
      linarith
    · rintro ⟨hSne, hnotG⟩
      by_cases hSG : (P.faceSet (S ∪ G)).Nonempty
      · obtain ⟨x, hxS, hxslack⟩ := exists_edge_ray_point hP hεV_le hnotG hSG hεpos hεltV
        refine ⟨x, mem_faceSet_iff.mpr ⟨mem_chop_carrier_iff.mpr
          ⟨(mem_faceSet_iff.mp hxS).1, hxslack.ge⟩, fun o ho ↦ ?_⟩⟩
        obtain ⟨f, hfS, rfl⟩ := Finset.mem_map.mp ho; exact (mem_faceSet_iff.mp hxS).2 f hfS
      · obtain ⟨y, hyS⟩ := hSne
        refine ⟨y, mem_faceSet_iff.mpr ⟨mem_chop_carrier_iff.mpr
          ⟨(mem_faceSet_iff.mp hyS).1, hεltV.le.trans (hdisj_slack S hSG y hyS)⟩, fun o ho ↦ ?_⟩⟩
        obtain ⟨f, hfS, rfl⟩ := Finset.mem_map.mp ho; exact (mem_faceSet_iff.mp hyS).2 f hfS
  have hnerve_none : ∀ S : Finset F,
      insert none (S.map emb) ∈ Q.geomNerve ↔ S ∈ P.geomNerve ∧ ¬ G ⊆ S ∧ S ∪ G ∈ P.geomNerve := by
    intro S; simp only [mem_geomNerve_iff]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxQ, hxEq⟩ := mem_faceSet_iff.mp hx; obtain ⟨hxP, _⟩ := mem_chop_carrier_iff.mp hxQ
      have hxS : x ∈ P.faceSet S := mem_faceSet_iff.mpr ⟨hxP, fun f hf ↦
        hxEq (some f) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨f, hf, rfl⟩))⟩
      have hnone_eq : ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) = ε := by
        have h1 := hxEq none (Finset.mem_insert_self none _)
        simp only [Q, chop_normal_none, chop_bound_none, sum_dotProduct] at h1
        rw [Finset.sum_sub_distrib]; linarith
      refine ⟨⟨x, hxS⟩, fun hGS ↦ ?_, ?_⟩
      · have h0 : ∑ f ∈ G, (P.bound f - P.normal f ⬝ᵥ x) = 0 :=
          Finset.sum_eq_zero fun f hf ↦ sub_eq_zero.mpr ((mem_faceSet_iff.mp hxS).2 f (hGS hf)).symm
        linarith
      · by_contra hno; linarith [hdisj_slack S hno x hxS]
    · rintro ⟨_, hnotG, hSG⟩
      obtain ⟨x, hxS, hxslack⟩ := exists_edge_ray_point hP hεV_le hnotG hSG hεpos hεltV
      refine ⟨x, mem_faceSet_iff.mpr ⟨mem_chop_carrier_iff.mpr
        ⟨(mem_faceSet_iff.mp hxS).1, hxslack.ge⟩, fun o ho ↦ ?_⟩⟩
      rcases Finset.mem_insert.mp ho with rfl | hmem
      · simp only [Q, chop_normal_none, chop_bound_none, sum_dotProduct]
        rw [Finset.sum_sub_distrib] at hxslack; linarith
      · obtain ⟨f, hfS, rfl⟩ := Finset.mem_map.mp hmem; exact (mem_faceSet_iff.mp hxS).2 f hfS
  have hQ_simple : Q.IsCompactSimpleHPolytope := by
    refine ⟨hP.isBounded.subset (P.chop_carrier_subset G ε), ?_, ?_, ?_⟩
    · refine ⟨xG + (2 * ε / (G.card : ℝ)) • uG, mem_strictInterior_iff.mpr fun o ↦ ?_⟩
      cases o with
      | none =>
        have hsum1 : ∑ f ∈ G, P.normal f ⬝ᵥ xG = ∑ f ∈ G, P.bound f :=
          Finset.sum_congr rfl fun f hf ↦ (mem_faceSet_iff.mp hxG).2 f hf
        have hsum2 : ∑ f ∈ G, P.normal f ⬝ᵥ uG = -(G.card : ℝ) := by
          have hterm : ∀ f ∈ G, P.normal f ⬝ᵥ uG = -1 := fun f hf ↦ by
            simp [huG_dot ⟨f, hGsubw₀ hf⟩, hf]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
        simp only [Q, chop_normal_none, chop_bound_none, dotProduct_add, dotProduct_smul,
          smul_eq_mul, sum_dotProduct, hsum1, hsum2]
        have : 2 * ε / (G.card : ℝ) * -(G.card : ℝ) = -(2 * ε) := by
          rw [mul_neg, div_mul_cancel₀ _ hGne0]
        linarith
      | some f =>
        by_cases hfG : f ∈ G
        · simp only [Q, chop_normal_some, chop_bound_some, dotProduct_add, dotProduct_smul,
            smul_eq_mul, (mem_faceSet_iff.mp hxG).2 f hfG, huG_dot ⟨f, hGsubw₀ hfG⟩, hfG,
            ↓reduceIte]
          have : 0 < 2 * ε / (G.card : ℝ) := by positivity
          linarith
        · exact hδu (2 * ε / (G.card : ℝ)) ⟨by positivity, h2ε_lt⟩ f hfG
    · intro o; cases o with
      | none =>
        set x0 := xG + (ε / (G.card : ℝ)) • uG
        have hx0_G : ∀ f ∈ G, P.normal f ⬝ᵥ x0 = P.bound f - ε / (G.card : ℝ) := fun f hf ↦ by
          simp only [x0, dotProduct_add, dotProduct_smul, smul_eq_mul,
            (mem_faceSet_iff.mp hxG).2 f hf, huG_dot ⟨f, hGsubw₀ hf⟩, hf, ↓reduceIte]; ring
        have hx0_none : Q.normal none ⬝ᵥ x0 = Q.bound none := by
          simp only [Q, chop_normal_none, chop_bound_none, sum_dotProduct]
          rw [Finset.sum_congr rfl hx0_G, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ hGne0]
        have hx0_lt : ∀ f : F, P.normal f ⬝ᵥ x0 < P.bound f := fun f ↦ by
          by_cases hfG : f ∈ G
          · rw [hx0_G f hfG]; have : 0 < ε / (G.card : ℝ) := div_pos hεpos hGpos; linarith
          · exact hδu (ε / (G.card : ℝ)) ⟨by positivity, h1ε_lt⟩ f hfG
        refine ⟨x0, mem_carrier_iff.mpr fun o' ↦ by cases o' with
          | none => exact hx0_none.le | some f => exact (hx0_lt f).le, ?_⟩
        ext o'; simp only [mem_activeFacets_iff, Finset.mem_singleton]
        cases o' with | none => simp [hx0_none] | some f => simp [Q, (hx0_lt f).ne]
      | some f =>
        have hslack_gt : ε < ∑ g ∈ G, (P.bound g - P.normal g ⬝ᵥ xF f) :=
          hεltF.trans_le (Finset.inf'_le _ (Finset.mem_univ f))
        refine ⟨xF f, mem_chop_carrier_iff.mpr ⟨hxFP f, hslack_gt.le⟩, ?_⟩
        ext o'; simp only [mem_activeFacets_iff, Finset.mem_singleton]
        cases o' with
        | none =>
          simp only [Q, chop_normal_none, chop_bound_none, sum_dotProduct, reduceCtorEq, iff_false]
          rw [Finset.sum_sub_distrib] at hslack_gt; linarith
        | some g =>
          simp only [Q, chop_normal_some, chop_bound_some, Option.some.injEq]
          rw [← mem_activeFacets_iff, hxFact f, Finset.mem_singleton]
    · intro σ hσne
      let S : Finset F := σ.preimage some (Option.some_injective F).injOn
      have hS_map : S.map emb = σ.erase none := by ext o; cases o <;> simp [S, emb]
      by_cases hnone : none ∈ σ
      · have hmem : insert none (S.map emb) ∈ Q.geomNerve := by
          rw [hS_map, Finset.insert_erase hnone, mem_geomNerve_iff]; exact hσne
        obtain ⟨_, hnotG, hSG⟩ := (hnerve_none S).mp hmem
        have hliSG := hP.geomSimple (S ∪ G) (mem_geomNerve_iff.mp hSG)
        obtain ⟨f₀, hf₀G, hf₀notS⟩ := Finset.not_subset.mp hnotG
        rw [Fintype.linearIndependent_iff]; intro g hg
        let c : (S ∪ G : Finset F) → ℝ := fun f ↦
          (if h : some f.val ∈ σ then g ⟨some f.val, h⟩ else 0) +
          (if f.val ∈ G then g ⟨none, hnone⟩ else 0)
        have hcomb : ∑ f : (S ∪ G : Finset F), c f • P.normal f.val = 0 := by
          have h1 : ∑ f : (S ∪ G : Finset F),
              (if h : some f.val ∈ σ then g ⟨some f.val, h⟩ else 0) • P.normal f.val =
              ∑ o ∈ σ.erase none, (if h : o ∈ σ then g ⟨o, h⟩ else 0) • Q.normal o := by
            rw [← hS_map, Finset.sum_map,
              Finset.sum_coe_sort (S ∪ G)
                (fun f ↦ (if h : some f ∈ σ then g ⟨some f, h⟩ else 0) • P.normal f),
              ← Finset.sum_subset Finset.subset_union_left]
            · refine Finset.sum_congr rfl fun f hf ↦ ?_
              have hso : some f ∈ σ := Finset.mem_preimage.mp hf; simp [emb, hso, Q]
            · intro f _ hfnotS
              have hnot : some f ∉ σ := fun h ↦ hfnotS (Finset.mem_preimage.mpr h); simp [hnot]
          have h2 : ∑ f : (S ∪ G : Finset F),
              (if f.val ∈ G then g ⟨none, hnone⟩ else 0) • P.normal f.val =
              g ⟨none, hnone⟩ • Q.normal none := by
            rw [Finset.sum_coe_sort (S ∪ G)
                (fun f ↦ (if f ∈ G then g ⟨none, hnone⟩ else 0) • P.normal f),
              ← Finset.sum_subset Finset.subset_union_right]
            · simp only [Q, chop_normal_none, Finset.smul_sum]
              exact Finset.sum_congr rfl fun f hf ↦ by simp [hf]
            · intro f _ hfnotG; simp [hfnotG]
          have h3 : ∑ o ∈ σ.erase none, (if h : o ∈ σ then g ⟨o, h⟩ else 0) • Q.normal o +
              g ⟨none, hnone⟩ • Q.normal none = ∑ o : σ, g o • Q.normal o.val := by
            have h4 : ∑ o ∈ σ, (if h : o ∈ σ then g ⟨o, h⟩ else 0) • Q.normal o =
                g ⟨none, hnone⟩ • Q.normal none +
                ∑ o ∈ σ.erase none, (if h : o ∈ σ then g ⟨o, h⟩ else 0) • Q.normal o := by
              rw [← Finset.add_sum_erase σ _ hnone]; simp [hnone]
            rw [add_comm, ← h4, ← Finset.sum_coe_sort σ
              (fun o ↦ (if h : o ∈ σ then g ⟨o, h⟩ else 0) • Q.normal o)]
            exact Finset.sum_congr rfl fun o _ ↦ by simp [o.property]
          simp only [c, add_smul, Finset.sum_add_distrib, h1, h2, h3]; exact hg
        have hc0 := Fintype.linearIndependent_iff.mp hliSG c hcomb
        have hg_none : g ⟨none, hnone⟩ = 0 := by
          have hf₀notσ : some f₀ ∉ σ := fun h ↦ hf₀notS (Finset.mem_preimage.mpr h)
          simpa [c, hf₀notσ, hf₀G] using hc0 ⟨f₀, Finset.mem_union_right S hf₀G⟩
        intro o; cases ho : o.val with
        | none => rw [show o = ⟨none, hnone⟩ from Subtype.ext ho, hg_none]
        | some f =>
          have hfσ : some f ∈ σ := ho ▸ o.property
          have h0 := hc0 ⟨f, Finset.mem_union_left G (Finset.mem_preimage.mpr hfσ)⟩
          rw [show o = ⟨some f, hfσ⟩ from Subtype.ext ho]
          by_cases hfG : f ∈ G <;> simpa [c, hfσ, hfG, hg_none] using h0
      · have hmem : S.map emb ∈ Q.geomNerve := by
          rw [hS_map, Finset.erase_eq_of_notMem hnone, mem_geomNerve_iff]; exact hσne
        have hliS := hP.geomSimple S (mem_geomNerve_iff.mp ((hnerve_some S).mp hmem).1)
        let eS : σ ≃ S :=
          { toFun := fun o ↦
              ⟨Option.get o.val (Option.isSome_iff_ne_none.mpr fun h ↦ hnone (h ▸ o.property)),
                Finset.mem_preimage.mpr (by simp [o.property])⟩
            invFun := fun f ↦ ⟨some f.val, Finset.mem_preimage.mp f.property⟩
            left_inv := fun _ ↦ Subtype.ext (by simp)
            right_inv := fun _ ↦ Subtype.ext (by simp) }
        have hcomp := hliS.comp eS eS.injective
        rwa [show (fun f : S ↦ P.normal f.val) ∘ eS = fun o : σ ↦ Q.normal o.val by
          ext o i; cases ho : o.val with
          | none => exact (hnone (ho ▸ o.property)).elim | some f => simp [eS, ho, Q]] at hcomp
  exact ⟨hQ_simple, hnerve_some, hnerve_none⟩

/-- **Small smooth face chops preserve the Delzant property**: if `P` is Delzant in the standard
basis with integer outer normals `v`, then for every sufficiently small `ε > 0`, `P.chop G ε` is
again Delzant in the standard basis with integer outer normals `chopIntNormal v G` and exact
combinatorial-shaving nerve. -/
theorem IsDelzantInStdBasis.exists_chop_good [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} {v : F → Fin n → ℤ} (hP : P.IsDelzantInStdBasis v)
    {G : Finset F} (hGcard : 2 ≤ G.card) (hGne : (P.faceSet G).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      (P.chop G ε).IsDelzantInStdBasis (chopIntNormal v G) ∧
      (∀ S : Finset F,
        S.map ⟨some, Option.some_injective F⟩ ∈ (P.chop G ε).geomNerve ↔
          S ∈ P.geomNerve ∧ ¬ G ⊆ S) ∧
      (∀ S : Finset F,
        insert none (S.map ⟨some, Option.some_injective F⟩) ∈ (P.chop G ε).geomNerve ↔
          S ∈ P.geomNerve ∧ ¬ G ⊆ S ∧ S ∪ G ∈ P.geomNerve) := by
  classical
  obtain ⟨ε₀, hε₀, hgood⟩ := hP.isCompactSimple.exists_chop_good hGcard hGne
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hQsimp, hns, hnn⟩ := hgood ε hε
  set Q := P.chop G ε; let emb : F ↪ Option F := ⟨some, Option.some_injective F⟩
  have hQnorm : ∀ o : Option F, Q.normal o = intVecToReal (chopIntNormal v G o) := fun o ↦ by
    cases o with
    | none =>
      simp only [Q, chop_normal_none, chopIntNormal_none, intVecToReal_sum]
      exact Finset.sum_congr rfl fun f _ ↦ hP.normal_eq f
    | some f => simp [Q, hP.normal_eq f]
  refine ⟨⟨hQsimp, hQnorm, fun w hw ↦ ?_⟩, hns, hnn⟩
  obtain ⟨hwQ, hwcard⟩ := mem_vertices_iff.mp hw; set σ := Q.activeFacets w
  let S : Finset F := σ.preimage some (Option.some_injective F).injOn
  have hS_map : S.map emb = σ.erase none := by ext o; cases o <;> simp [S, emb]
  by_cases hnone : none ∈ σ
  · have hmem : insert none (S.map emb) ∈ Q.geomNerve := by
      rw [hS_map, Finset.insert_erase hnone, mem_geomNerve_iff]
      exact ⟨w, (subset_activeFacets_iff_mem_faceSet hwQ).mp Finset.Subset.rfl⟩
    obtain ⟨_, hnotG, hSG⟩ := (hnn S).mp hmem
    have hScard : S.card = n - 1 := by
      have h1 : (S.map emb).card = n - 1 := by rw [hS_map, Finset.card_erase_of_mem hnone, hwcard]
      rwa [Finset.card_map] at h1
    have hSG_le : (S ∪ G).card ≤ n :=
      hP.isCompactSimple.card_le_of_nonempty_faceSet (mem_geomNerve_iff.mp hSG)
    obtain ⟨f₀, hf₀G, hf₀notS⟩ := Finset.not_subset.mp hnotG
    have hsub_ins : insert f₀ S ⊆ S ∪ G := fun f hf ↦
      (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ Finset.mem_union_right S hf₀G)
        (Finset.mem_union_left G)
    have hins_card : (insert f₀ S).card = n := by
      have : 1 ≤ σ.card := Finset.card_pos.mpr ⟨none, hnone⟩
      rw [Finset.card_insert_of_notMem hf₀notS, hScard]; omega
    have hSG_eq : S ∪ G = insert f₀ S :=
      (Finset.eq_of_subset_of_card_le hsub_ins (hSG_le.trans hins_card.symm.le)).symm
    obtain ⟨wP, hwPv, _, hwPact⟩ :=
      hP.isCompactSimple.faceSet_eq_singleton (mem_geomNerve_iff.mp hSG) (hSG_eq ▸ hins_card)
    obtain ⟨eP, huniP⟩ := hP.vertex_unimodular wP hwPv
    have hf₀_act : f₀ ∈ P.activeFacets wP := by rw [hwPact]; exact Finset.mem_union_right S hf₀G
    set i₀ : Fin n := eP.symm ⟨f₀, hf₀_act⟩; have hi₀_val : (eP i₀).val = f₀ := by simp [i₀]
    let toσ : P.activeFacets wP → σ := fun f ↦
      if h : f.val = f₀ then ⟨none, hnone⟩
      else ⟨some f.val, by
        have hfSG : f.val ∈ insert f₀ S := by rw [← hSG_eq, ← hwPact]; exact f.property
        exact Finset.mem_preimage.mp ((Finset.mem_insert.mp hfSG).resolve_left h)⟩
    let invσ : σ → P.activeFacets wP := fun ⟨o, ho⟩ ↦ match o, ho with
      | none, _ => ⟨f₀, hf₀_act⟩
      | some f, hf =>
        ⟨f, by rw [hwPact, hSG_eq]; exact Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hf)⟩
    let eqσ : P.activeFacets wP ≃ σ :=
      { toFun := toσ, invFun := invσ
        left_inv := fun ⟨f, _⟩ ↦ by
          by_cases h : f = f₀
          · subst h; simp [toσ, invσ]
          · simp [toσ, invσ, h]
        right_inv := fun ⟨o, ho⟩ ↦ by
          cases o with
          | none => simp [toσ, invσ]
          | some f =>
            have hfne : f ≠ f₀ := fun heq ↦ hf₀notS (Finset.mem_preimage.mpr (heq ▸ ho))
            simp [toσ, invσ, hfne] }
    let eQ : Fin n ≃ σ := eP.trans eqσ; refine ⟨eQ, ?_⟩
    let idxS : Finset (Fin n) := Finset.univ.filter fun i ↦ (eP i).val ∈ G.erase f₀
    have hupd := huniP.update_add_sum (i := i₀) (S := idxS) (by simp [idxS, hi₀_val])
    have hfun_eq : (fun i : Fin n ↦ chopIntNormal v G (eQ i).val) =
        Function.update (fun i : Fin n ↦ v (eP i).val) i₀
          (v (eP i₀).val + ∑ j ∈ idxS, v (eP j).val) := by
      ext i k; by_cases hi : i = i₀
      · subst hi
        have hval : (eQ i₀).val = none := by simp [eQ, eqσ, toσ, hi₀_val]
        rw [hval, chopIntNormal_none, Function.update_self, hi₀_val]
        have hsum_idx : ∑ j ∈ idxS, v (eP j).val = ∑ f ∈ G.erase f₀, v f := by
          refine Finset.sum_bij (fun j _ ↦ (eP j).val) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ heq ↦ eP.injective (Subtype.ext heq)) (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
          have hfP : f ∈ P.activeFacets wP := by
            rw [hwPact]; exact Finset.mem_union_right S (Finset.mem_of_mem_erase hf)
          exact ⟨eP.symm ⟨f, hfP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hf⟩,
            by simp⟩
        rw [hsum_idx, Finset.add_sum_erase G v hf₀G]
      · have hne_f₀ : (eP i).val ≠ f₀ := fun heq ↦
          hi (eP.injective (Subtype.ext (heq.trans hi₀_val.symm)))
        have hval : (eQ i).val = some (eP i).val := by simp [eQ, eqσ, toσ, hne_f₀]
        rw [hval, chopIntNormal_some, Function.update_of_ne hi]
    rwa [hfun_eq]
  · have hScard : S.card = n := by
      have h1 : (S.map emb).card = n := by rwa [hS_map, Finset.erase_eq_of_notMem hnone]
      rwa [Finset.card_map] at h1
    have hwS : w ∈ P.faceSet S := mem_faceSet_iff.mpr
      ⟨(mem_chop_carrier_iff.mp hwQ).1, fun f hf ↦ by
        have hso : some f ∈ σ := Finset.mem_preimage.mp hf
        simpa [Q] using mem_activeFacets_iff.mp hso⟩
    obtain ⟨hwPv, hwPact⟩ := hP.isCompactSimple.mem_vertices_of_card_eq hwS hScard
    obtain ⟨eP, huniP⟩ := hP.vertex_unimodular w hwPv
    let eqσ : P.activeFacets w ≃ σ :=
      { toFun := fun f ↦ ⟨some f.val, Finset.mem_preimage.mp
          (show f.val ∈ S from hwPact ▸ f.property)⟩
        invFun := fun o ↦
          ⟨Option.get o.val (Option.isSome_iff_ne_none.mpr fun h ↦ hnone (h ▸ o.property)),
            by rw [hwPact]; exact Finset.mem_preimage.mpr (by simp [o.property])⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) }
    refine ⟨eP.trans eqσ, ?_⟩
    rwa [show (fun i : Fin n ↦ chopIntNormal v G ((eP.trans eqσ) i).val) =
      fun i : Fin n ↦ v (eP i).val from rfl]

end SmoothChop

end GeomHPolytope

/-! ### 4. Affine-hyperplane $H$-polytopes (`HyperplaneHPolytope`) -/

/-- A geometric facet $H$-polytope in the sum-constant affine hyperplane
$\{x : V \to \mathbb{R} \mid \sum_v x_v = \mathrm{totalSum}\}$, cut out by upper half-space
inequalities `normal f ⬝ᵥ x ≤ bound f`. -/
@[ext]
structure HyperplaneHPolytope (V F : Type*) where
  /-- Constant coordinate sum defining the ambient hyperplane `∑ v, x v = totalSum`. -/
  totalSum : ℝ
  /-- Outer normal vector assigned to each facet label `f : F`. -/
  normal : F → (V → ℝ)
  /-- Upper half-space bound assigned to each facet label `f : F`. -/
  bound : F → ℝ

namespace HyperplaneHPolytope

section Coord

variable {V F : Type*}

/-- Affine parametrization `Fin n → (V → ℝ)` of `{x | ∑ v, x v = c}` via a root `r : V` and
bijection `e : Fin n ≃ {v : V // v ≠ r}`. -/
def liftPoint [DecidableEq V] {n : ℕ} (c : ℝ) (r : V) (e : Fin n ≃ {v : V // v ≠ r})
    (y : Fin n → ℝ) : V → ℝ :=
  fun v ↦ if h : v = r then c - ∑ i : Fin n, y i else y (e.symm ⟨v, h⟩)

/-- Projection `(V → ℝ) → (Fin n → ℝ)` inverse to `liftPoint` on `{∑ v, x v = c}`. -/
def projPoint {n : ℕ} {r : V} (e : Fin n ≃ {v : V // v ≠ r}) (x : V → ℝ) : Fin n → ℝ :=
  fun i ↦ x (e i).val

@[simp, grind =] lemma projPoint_apply {n : ℕ} {r : V} (e : Fin n ≃ {v : V // v ≠ r})
    (x : V → ℝ) (i : Fin n) : projPoint e x i = x (e i).val := by rfl

@[simp, grind =] lemma liftPoint_root [DecidableEq V] {n : ℕ} (c : ℝ) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (y : Fin n → ℝ) :
    liftPoint c r e y r = c - ∑ i : Fin n, y i := by simp [liftPoint]

@[simp, grind =] lemma liftPoint_ne [DecidableEq V] {n : ℕ} (c : ℝ) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (y : Fin n → ℝ) {v : V} (hv : v ≠ r) :
    liftPoint c r e y v = y (e.symm ⟨v, hv⟩) := by simp [liftPoint, hv]

@[simp] lemma projPoint_liftPoint [DecidableEq V] {n : ℕ} (c : ℝ) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (y : Fin n → ℝ) : projPoint e (liftPoint c r e y) = y := by
  ext i; simp [projPoint, liftPoint, (e i).property]

/-- Reduction of `Q : HyperplaneHPolytope V F` to a `GeomHPolytope F n` in coordinates
`e : Fin n ≃ {v : V // v ≠ r}` relative to `r : V`. -/
def toGeomHPolytope {n : ℕ} (Q : HyperplaneHPolytope V F) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) : GeomHPolytope F n where
  normal f i := Q.normal f (e i).val - Q.normal f r
  bound f := Q.bound f - Q.totalSum * Q.normal f r

@[simp, grind =] lemma toGeomHPolytope_normal {n : ℕ} (Q : HyperplaneHPolytope V F) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (f : F) (i : Fin n) :
    (Q.toGeomHPolytope r e).normal f i = Q.normal f (e i).val - Q.normal f r := by rfl

@[simp, grind =] lemma toGeomHPolytope_bound {n : ℕ} (Q : HyperplaneHPolytope V F) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (f : F) :
    (Q.toGeomHPolytope r e).bound f = Q.bound f - Q.totalSum * Q.normal f r := by rfl

end Coord

section Polytope

variable {V F : Type*} [Fintype V]

/-- The affine hyperplane `{x : V → ℝ | ∑ v, x v = Q.totalSum}`. -/
def hyperplane (Q : HyperplaneHPolytope V F) : Set (V → ℝ) := {x | ∑ v : V, x v = Q.totalSum}

@[simp, grind =] lemma mem_hyperplane_iff {Q : HyperplaneHPolytope V F} {x : V → ℝ} :
    x ∈ Q.hyperplane ↔ ∑ v : V, x v = Q.totalSum := Iff.rfl

/-- The closed convex polyhedron `{x ∈ Q.hyperplane | ∀ f, Q.normal f ⬝ᵥ x ≤ Q.bound f}`. -/
def carrier (Q : HyperplaneHPolytope V F) : Set (V → ℝ) :=
  {x | x ∈ Q.hyperplane ∧ ∀ f : F, Q.normal f ⬝ᵥ x ≤ Q.bound f}

@[simp, grind =] lemma mem_carrier_iff {Q : HyperplaneHPolytope V F} {x : V → ℝ} :
    x ∈ Q.carrier ↔ ∑ v : V, x v = Q.totalSum ∧ ∀ f : F, Q.normal f ⬝ᵥ x ≤ Q.bound f := Iff.rfl

/-- The face intersection `{x ∈ Q.carrier | ∀ f ∈ σ, Q.normal f ⬝ᵥ x = Q.bound f}`. -/
def faceSet (Q : HyperplaneHPolytope V F) (σ : Finset F) : Set (V → ℝ) :=
  {x ∈ Q.carrier | ∀ f ∈ σ, Q.normal f ⬝ᵥ x = Q.bound f}

@[simp, grind =] lemma mem_faceSet_iff {Q : HyperplaneHPolytope V F} {σ : Finset F} {x : V → ℝ} :
    x ∈ Q.faceSet σ ↔ x ∈ Q.carrier ∧ ∀ f ∈ σ, Q.normal f ⬝ᵥ x = Q.bound f := Iff.rfl

private lemma sum_erase_eq_sum_fin [DecidableEq V] {n : ℕ} (r : V) (e : Fin n ≃ {v : V // v ≠ r})
    (g : V → ℝ) : ∑ v ∈ Finset.univ.erase r, g v = ∑ i : Fin n, g (e i).val :=
  Finset.sum_bij (fun v hv ↦ e.symm ⟨v, Finset.ne_of_mem_erase hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj (e.symm.injective h))
    (fun i _ ↦ ⟨(e i).val, Finset.mem_erase.mpr ⟨(e i).property, Finset.mem_univ _⟩, by simp⟩)
    (fun _ _ ↦ by simp)

lemma sum_liftPoint [DecidableEq V] {n : ℕ} (c : ℝ) (r : V) (e : Fin n ≃ {v : V // v ≠ r})
    (y : Fin n → ℝ) : ∑ v : V, liftPoint c r e y v = c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), liftPoint_root,
    sum_erase_eq_sum_fin r e (liftPoint c r e y)]
  have hsum : ∑ i : Fin n, liftPoint c r e y (e i).val = ∑ i : Fin n, y i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [liftPoint_ne _ r e y (e i).property]
  rw [hsum]; ring

lemma liftPoint_projPoint [DecidableEq V] {n : ℕ} (c : ℝ) (r : V) (e : Fin n ≃ {v : V // v ≠ r})
    {x : V → ℝ} (hx : ∑ v : V, x v = c) : liftPoint c r e (projPoint e x) = x := by
  ext v; by_cases hv : v = r
  · subst hv
    rw [liftPoint_root, ← hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      sum_erase_eq_sum_fin v e x]
    simp only [projPoint_apply]; ring
  · simp [liftPoint_ne c r e _ hv]

lemma dotProduct_toGeomHPolytope_eq [DecidableEq V] {n : ℕ} (Q : HyperplaneHPolytope V F) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (f : F) (y : Fin n → ℝ) :
    (Q.toGeomHPolytope r e).normal f ⬝ᵥ y =
      Q.normal f ⬝ᵥ liftPoint Q.totalSum r e y - Q.totalSum * Q.normal f r := by
  simp only [dotProduct, toGeomHPolytope_normal, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ Q.normal f v * liftPoint Q.totalSum r e y v)
    (Finset.mem_univ r), liftPoint_root, sum_erase_eq_sum_fin r e]
  have hsum : ∑ i : Fin n, Q.normal f (e i).val * liftPoint Q.totalSum r e y (e i).val =
      ∑ i : Fin n, Q.normal f (e i).val * y i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [liftPoint_ne _ r e y (e i).property]
  rw [hsum]; ring

lemma liftPoint_mem_carrier_iff [DecidableEq V] {n : ℕ} (Q : HyperplaneHPolytope V F) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (y : Fin n → ℝ) :
    liftPoint Q.totalSum r e y ∈ Q.carrier ↔ y ∈ (Q.toGeomHPolytope r e).carrier := by
  simp only [mem_carrier_iff, GeomHPolytope.mem_carrier_iff, sum_liftPoint, true_and,
    dotProduct_toGeomHPolytope_eq, toGeomHPolytope_bound, sub_le_sub_iff_right]

lemma liftPoint_mem_faceSet_iff [DecidableEq V] {n : ℕ} (Q : HyperplaneHPolytope V F) (r : V)
    (e : Fin n ≃ {v : V // v ≠ r}) (σ : Finset F) (y : Fin n → ℝ) :
    liftPoint Q.totalSum r e y ∈ Q.faceSet σ ↔ y ∈ (Q.toGeomHPolytope r e).faceSet σ := by
  simp only [mem_faceSet_iff, GeomHPolytope.mem_faceSet_iff, liftPoint_mem_carrier_iff,
    dotProduct_toGeomHPolytope_eq, toGeomHPolytope_bound, sub_left_inj]

/-- Face nonemptiness of `Q : HyperplaneHPolytope V F` is equivalent to face nonemptiness of its
coordinate reduction `Q.toGeomHPolytope r e`. -/
theorem nonempty_faceSet_toGeomHPolytope_iff {n : ℕ} (Q : HyperplaneHPolytope V F)
    (r : V) (e : Fin n ≃ {v : V // v ≠ r}) (σ : Finset F) :
    ((Q.toGeomHPolytope r e).faceSet σ).Nonempty ↔ (Q.faceSet σ).Nonempty := by
  classical
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨liftPoint Q.totalSum r e y, (Q.liftPoint_mem_faceSet_iff r e σ y).mpr hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨projPoint e x, (Q.liftPoint_mem_faceSet_iff r e σ _).mp <| by
      rwa [liftPoint_projPoint Q.totalSum r e (mem_carrier_iff.mp (mem_faceSet_iff.mp hx).1).1]⟩⟩

/-- **Normal-fan nerve rigidity for hyperplane $H$-polytopes**. -/
theorem nonempty_faceSet_iff_of_hasCompleteNormalFan [Fintype F] {n : ℕ}
    {P Q : HyperplaneHPolytope V F} (r : V) (e : Fin n ≃ {v : V // v ≠ r})
    {lam : F → ℝ} (hlam : ∀ f, 0 < lam f)
    (hnorm : ∀ f, (Q.toGeomHPolytope r e).normal f = lam f • (P.toGeomHPolytope r e).normal f)
    (hP : (P.toGeomHPolytope r e).HasCompleteNormalFan)
    (hQ : (Q.toGeomHPolytope r e).IsCompactSimpleHPolytope)
    (hsub : ∀ σ : Finset F, (P.faceSet σ).Nonempty → (Q.faceSet σ).Nonempty)
    (σ : Finset F) : (P.faceSet σ).Nonempty ↔ (Q.faceSet σ).Nonempty := by
  rw [← P.nonempty_faceSet_toGeomHPolytope_iff r e, ← Q.nonempty_faceSet_toGeomHPolytope_iff r e]
  exact GeomHPolytope.nonempty_faceSet_iff_of_hasCompleteNormalFan hlam hnorm hP hQ
    (fun τ hτ ↦ (Q.nonempty_faceSet_toGeomHPolytope_iff r e τ).mpr
      (hsub τ ((P.nonempty_faceSet_toGeomHPolytope_iff r e τ).mp hτ))) σ

end Polytope

end HyperplaneHPolytope

/-! ### 5. Standard cube model and `[Nontrivial]` separation witnesses -/

namespace GeomHPolytope

section StdCube

/-- Integer outer normals of `[-1, 1]^n`: `(i, false) ↦ e_i`, `(i, true) ↦ -e_i`. -/
def stdCubeIntNormal (n : ℕ) : Fin n × Bool → Fin n → ℤ
  | (i, false) => Pi.single i 1
  | (i, true) => Pi.single i (-1)

@[simp, grind =]
lemma stdCubeIntNormal_false (n : ℕ) (i : Fin n) :
    stdCubeIntNormal n (i, false) = Pi.single i 1 := by rfl

@[simp, grind =]
lemma stdCubeIntNormal_true (n : ℕ) (i : Fin n) :
    stdCubeIntNormal n (i, true) = Pi.single i (-1) := by rfl

/-- The standard hypercube `[-1, 1]^n` as a `GeomHPolytope (Fin n × Bool) n`. -/
def stdCube (n : ℕ) : GeomHPolytope (Fin n × Bool) n where
  normal f := intVecToReal (stdCubeIntNormal n f)
  bound _ := 1

@[simp, grind =]
lemma stdCube_normal (n : ℕ) (f : Fin n × Bool) :
    (stdCube n).normal f = intVecToReal (stdCubeIntNormal n f) := by rfl

@[simp, grind =]
lemma stdCube_bound (n : ℕ) (f : Fin n × Bool) : (stdCube n).bound f = 1 := by rfl

private lemma stdCube_dot_false (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    (stdCube n).normal (i, false) ⬝ᵥ x = x i := by
  simp [stdCube_normal, stdCubeIntNormal, dotProduct, Pi.single_apply, apply_ite]

private lemma stdCube_dot_true (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    (stdCube n).normal (i, true) ⬝ᵥ x = -x i := by
  simp [stdCube_normal, stdCubeIntNormal, dotProduct, Pi.single_apply, apply_ite]

private lemma stdCube_no_opp {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (h1 : (stdCube n).normal (i, false) ⬝ᵥ x = (stdCube n).bound (i, false))
    (h2 : (stdCube n).normal (i, true) ⬝ᵥ x = (stdCube n).bound (i, true)) : False := by
  rw [stdCube_dot_false, stdCube_bound] at h1; rw [stdCube_dot_true, stdCube_bound] at h2; linarith

lemma mem_stdCube_carrier_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (stdCube n).carrier ↔ ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_carrier_iff]
  refine ⟨fun hx i ↦ ?_, fun hx ⟨i, b⟩ ↦ ?_⟩
  · have h1 := hx (i, false); have h2 := hx (i, true)
    rw [stdCube_dot_false, stdCube_bound] at h1; rw [stdCube_dot_true, stdCube_bound] at h2
    exact ⟨by linarith, h1⟩
  · cases b with
    | false => rw [stdCube_dot_false, stdCube_bound]; exact (hx i).2
    | true => rw [stdCube_dot_true, stdCube_bound]; linarith [(hx i).1]

/-- For every `n : ℕ`, the standard hypercube `[-1, 1]^n` is a compact simple $H$-polytope. -/
theorem isCompactSimpleHPolytope_stdCube (n : ℕ) : (stdCube n).IsCompactSimpleHPolytope := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]; exact abs_le.mpr (mem_stdCube_carrier_iff.mp hx i)
  · refine ⟨0, mem_strictInterior_iff.mpr fun ⟨i, b⟩ ↦ ?_⟩
    cases b with
    | false => rw [stdCube_dot_false, stdCube_bound]; norm_num
    | true => rw [stdCube_dot_true, stdCube_bound]; norm_num
  · intro ⟨i, b⟩
    let x : Fin n → ℝ := Pi.single i (if b then -1 else 1)
    refine ⟨x, mem_stdCube_carrier_iff.mpr fun j ↦ by
      by_cases hji : j = i; · subst hji; cases b <;> simp [x]
      · simp [x, hji], ?_⟩
    ext ⟨j, b'⟩; simp only [mem_activeFacets_iff, Finset.mem_singleton, Prod.mk.injEq]
    cases b' with
    | false =>
      rw [stdCube_dot_false, stdCube_bound]
      by_cases hji : j = i; · subst hji; cases b <;> [simp [x]; (simp [x]; norm_num)]
      · simp [x, hji]
    | true =>
      rw [stdCube_dot_true, stdCube_bound]
      by_cases hji : j = i; · subst hji; cases b <;> [(simp [x]; norm_num); simp [x]]
      · simp [x, hji]
  · intro σ ⟨x, hx⟩
    obtain ⟨_, hxσ⟩ := mem_faceSet_iff.mp hx
    rw [Fintype.linearIndependent_iff]; intro g hg ⟨⟨i, b⟩, hmem⟩
    have hgi := congr_fun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
    have hterm : ∀ f : σ, g f * (stdCube n).normal f.val i =
        if f = ⟨(i, b), hmem⟩ then g f * (if b then -1 else 1) else 0 := fun ⟨⟨j, b'⟩, hfm⟩ ↦ by
      by_cases hji : j = i
      · subst hji
        have hbb : b' = b := by
          cases b <;> cases b'
          · rfl
          · exact (stdCube_no_opp (hxσ _ hmem) (hxσ _ hfm)).elim
          · exact (stdCube_no_opp (hxσ _ hfm) (hxσ _ hmem)).elim
          · rfl
        subst hbb; simp only [↓reduceIte]; cases b' <;> simp [stdCubeIntNormal]
      · have hne : (⟨(j, b'), hfm⟩ : σ) ≠ ⟨(i, b), hmem⟩ :=
          fun h ↦ hji (congr_arg (fun t : σ ↦ t.val.1) h)
        simp only [hne, ↓reduceIte]; cases b' <;> simp [stdCubeIntNormal, Ne.symm hji]
    rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_ite_eq'] at hgi
    cases b <;> simpa using hgi

/-- For every `n : ℕ`, the standard hypercube `[-1, 1]^n` is Delzant in the standard basis. -/
theorem isDelzantInStdBasis_stdCube (n : ℕ) :
    (stdCube n).IsDelzantInStdBasis (stdCubeIntNormal n) := by
  refine ⟨isCompactSimpleHPolytope_stdCube n, fun _ ↦ rfl, fun w hw ↦ ?_⟩
  obtain ⟨_, hwcard⟩ := mem_vertices_iff.mp hw
  have hinj : Function.Injective (fun f : (stdCube n).activeFacets w ↦ f.val.1) := by
    rintro ⟨⟨i₁, b₁⟩, h₁⟩ ⟨⟨i₂, b₂⟩, h₂⟩ heq
    dsimp only at heq; subst heq; apply Subtype.ext
    cases b₁ <;> cases b₂
    · rfl
    · exact (stdCube_no_opp (mem_activeFacets_iff.mp h₁) (mem_activeFacets_iff.mp h₂)).elim
    · exact (stdCube_no_opp (mem_activeFacets_iff.mp h₂) (mem_activeFacets_iff.mp h₁)).elim
    · rfl
  have hbij : Function.Bijective (fun f : (stdCube n).activeFacets w ↦ f.val.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_coe, hwcard, Fintype.card_fin]⟩
  let e : Fin n ≃ (stdCube n).activeFacets w := (Equiv.ofBijective _ hbij).symm
  refine ⟨e, ?_⟩
  let s : Fin n → ℤ := fun i ↦ if (e i).val.2 then -1 else 1
  have hfun : (fun i : Fin n ↦ stdCubeIntNormal n (e i).val) =
      fun i : Fin n ↦ (Pi.single i (s i) : Fin n → ℤ) := by
    ext i j
    have hi : (e i).val.1 = i := (Equiv.ofBijective _ hbij).apply_symm_apply i
    cases hb : (e i).val.2 <;> [have hpair : (e i).val = (i, false) := Prod.ext hi hb;
      have hpair : (e i).val = (i, true) := Prod.ext hi hb] <;> simp [s, hpair, stdCubeIntNormal]
  rw [hfun]; exact isUnimodularBasis_neg_single s fun i ↦ by dsimp only [s]; split_ifs <;> simp

/-- Positive `[Nontrivial]` witness: `stdCube 2` is Delzant in the standard basis. -/
theorem exists_isDelzantInStdBasis_fin_two :
    ∃ (P : GeomHPolytope (Fin 2 × Bool) 2) (v : Fin 2 × Bool → Fin 2 → ℤ),
      P.IsDelzantInStdBasis v :=
  ⟨stdCube 2, stdCubeIntNormal 2, isDelzantInStdBasis_stdCube 2⟩

/-- Negative `[Nontrivial]` witness: scaling the first coordinate normal of `stdCube 2` by `2`
gives a compact simple $H$-polytope that is not Delzant in the standard basis with those integer
normals (determinant `±2`). -/
theorem exists_not_isDelzantInStdBasis_fin_two :
    ∃ (P : GeomHPolytope (Fin 2 × Bool) 2) (v : Fin 2 × Bool → Fin 2 → ℤ),
      P.IsCompactSimpleHPolytope ∧ (∀ f, P.normal f = intVecToReal (v f)) ∧
      ¬ P.IsDelzantInStdBasis v := by
  let v : Fin 2 × Bool → Fin 2 → ℤ := fun f ↦
    if f.1 = 0 then (2 : ℤ) • stdCubeIntNormal 2 f else stdCubeIntNormal 2 f
  let lam : Fin 2 × Bool → ℝ := fun f ↦ if f.1 = 0 then 2 else 1
  have hlam : ∀ f, 0 < lam f := fun f ↦ by dsimp only [lam]; split_ifs <;> norm_num
  let P : GeomHPolytope (Fin 2 × Bool) 2 := (stdCube 2).rescale lam
  have hPnorm : ∀ f, P.normal f = intVecToReal (v f) := fun ⟨i, b⟩ ↦ by
    ext j; fin_cases i <;> cases b <;>
      simp [P, lam, v, stdCube_normal, stdCubeIntNormal, Pi.single_apply, apply_ite]
  refine ⟨P, v, (isCompactSimpleHPolytope_stdCube 2).rescale hlam, hPnorm, fun hDelz ↦ ?_⟩
  have hact_cube : (stdCube 2).activeFacets (fun _ ↦ 1) = {(0, false), (1, false)} := by
    ext ⟨i, b⟩
    simp only [mem_activeFacets_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> cases b <;>
      [(rw [stdCube_dot_false, stdCube_bound]; simp);
       (rw [stdCube_dot_true, stdCube_bound]; simp; norm_num);
       (rw [stdCube_dot_false, stdCube_bound]; simp);
       (rw [stdCube_dot_true, stdCube_bound]; simp; norm_num)]
  have h0v : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ (stdCube 2).vertices :=
    mem_vertices_iff.mpr ⟨mem_stdCube_carrier_iff.mpr fun _ ↦ ⟨by norm_num, le_rfl⟩,
      by rw [hact_cube]; decide⟩
  obtain ⟨e, huni⟩ := hDelz.vertex_unimodular (fun _ ↦ 1)
    (by simpa [P, rescale_vertices_eq hlam] using h0v)
  have hactP : P.activeFacets (fun _ ↦ 1) = {(0, false), (1, false)} := by
    rw [show P = (stdCube 2).rescale lam from rfl, activeFacets_rescale hlam, hact_cube]
  have h2dvd : ∀ i : Fin 2, 2 ∣ v (e i).val 0 := fun i ↦ by
    rcases Finset.mem_insert.mp (show (e i).val ∈ ({(0, false), (1, false)} :
        Finset (Fin 2 × Bool)) from hactP ▸ (e i).property) with h0 | h1
    · rw [h0]; simp [v, stdCubeIntNormal]
    · rw [Finset.mem_singleton.mp h1]; simp [v, stdCubeIntNormal]
  have hdet_even : 2 ∣ (Matrix.of fun i : Fin 2 ↦ v (e i).val).det := by
    rw [Matrix.det_fin_two]; obtain ⟨a, ha⟩ := h2dvd 0; obtain ⟨b, hb⟩ := h2dvd 1
    exact ⟨a * v (e 1).val 1 - v (e 0).val 1 * b, by simp only [Matrix.of_apply, ha, hb]; ring⟩
  rcases isUnimodularBasis_iff_det_eq_one_or_neg_one.mp huni with h1 | h1 <;>
    rw [h1] at hdet_even <;> omega

end StdCube

end GeomHPolytope
