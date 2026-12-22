module

public import PaperLib.Algebra.Superalgebra.SemiAlternative.Basic

/-!
# Even Equivalences, Superalgebra Transport, and Semi-Alternative Cocycles

Equivariance and classification machinery for non-associative superalgebras `(M, ℳ, mul)` over a
commutative ring `R`:

1. Even `R`-linear equivalences `IsEvenLinearEquiv ℳ 𝒩 e`, conjugation transport `conjugateBilin e`
   of bilinear operations, and invariance (`↔`) of every superalgebra variety predicate
   (`IsAssociativeSuper`, `IsSuperCommutativeMul`, `IsSemiAlternativeSuper`,
   `IsAssosymmetricSuper`, `IsPermSuper`, `IsLieAdmissibleSuper`, `IsMalcevSuperBracket`) and
   supercommutator / Jordan decomposition.
2. Bundled superalgebra isomorphisms `SuperAlgEquiv ℳ 𝒩 mulM mulN` with `EquivLike`,
   `LinearEquivClass`, `@[ext]`, `@[simp]`, `@[symm]`, `@[trans]`, and variety invariance.
3. The semi-alternative cocycle set `SuperSemiAltCocycle ℳ br` (`Z²(M, br)`), its expanded
   eight-term characterization `mem_superSemiAltCocycle_iff_expanded`, right action `cocycleAct`,
   invariance under even bracket automorphisms `cocycleAct_mem_superSemiAltCocycle`, reconstruction
   `jordanSuperProd_mem_superSemiAltCocycle`, and the orbit-isomorphism theorem
   `exists_superAlgEquiv_add_iff_exists_aut`.

## Main declarations

- `Superalgebra.IsEvenLinearEquiv`, `Superalgebra.conjugateBilin`: parity-preserving `R`-linear
  equivalences and bilinear conjugation transport.
- `Superalgebra.SuperAlgEquiv`: bundled even `R`-linear isomorphisms of non-associative
  superalgebras.
- `Superalgebra.IsSuperSemiAltCocycle`, `Superalgebra.SuperSemiAltCocycle`,
  `Superalgebra.mem_superSemiAltCocycle_iff_expanded`, `Superalgebra.cocycleAct`,
  `Superalgebra.cocycleAct_mem_superSemiAltCocycle`,
  `Superalgebra.jordanSuperProd_mem_superSemiAltCocycle`,
  `Superalgebra.exists_superAlgEquiv_add_iff_exists_aut`: `Z²(A, A)` cocycle space and the
  orbit-isomorphism theorem.
-/

@[expose] public section

namespace Superalgebra

private lemma map_linearEquiv_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (u : ℤˣ) (x : M) : e (u • x) = u • e x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### 4. Even equivalences, transport, `Z²(A, A)` cocycles, and the orbit-isomorphism theorem -/

section EvenEquivAndConjugation
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` is *even* between `(M, ℳ)` and `(N, 𝒩)` if it
preserves homogeneous parity pieces: `e x ∈ 𝒩 i ↔ x ∈ ℳ i` for all `i : ZMod 2` and `x : M`. -/
def IsEvenLinearEquiv (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (e : M ≃ₗ[R] N) : Prop :=
  ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, e x ∈ 𝒩 i ↔ x ∈ ℳ i

theorem isEvenLinearEquiv_def (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (e : M ≃ₗ[R] N) :
    IsEvenLinearEquiv ℳ 𝒩 e = (∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, e x ∈ 𝒩 i ↔ x ∈ ℳ i) := rfl

@[simp, grind =] theorem isEvenLinearEquiv_iff {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {e : M ≃ₗ[R] N} :
    IsEvenLinearEquiv ℳ 𝒩 e ↔ ∀ (i : ZMod 2) (x : M), e x ∈ 𝒩 i ↔ x ∈ ℳ i :=
  ⟨fun h i x ↦ h (i := i) (x := x), fun h _ _ ↦ h _ _⟩

/-- The identity linear equivalence is even. -/
theorem isEvenLinearEquiv_refl (ℳ : ZMod 2 → Submodule R M) :
    IsEvenLinearEquiv ℳ ℳ (LinearEquiv.refl R M) := fun _ _ ↦ Iff.rfl

/-- Inverse of an even linear equivalence is even. -/
theorem IsEvenLinearEquiv.symm {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) :
    IsEvenLinearEquiv 𝒩 ℳ e.symm := fun i y ↦ by
  rw [← he (i := i) (x := e.symm y), e.apply_symm_apply]

/-- Composition of even linear equivalences is even. -/
theorem IsEvenLinearEquiv.trans {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {𝒬 : ZMod 2 → Submodule R P} {e₁ : M ≃ₗ[R] N} {e₂ : N ≃ₗ[R] P}
    (h₁ : IsEvenLinearEquiv ℳ 𝒩 e₁) (h₂ : IsEvenLinearEquiv 𝒩 𝒬 e₂) :
    IsEvenLinearEquiv ℳ 𝒬 (e₁.trans e₂) := fun i x ↦ by
  simp only [LinearEquiv.trans_apply]; rw [h₂, h₁]

theorem IsEvenLinearEquiv.map_mem_iff {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) (i : ZMod 2) (x : M) :
    e x ∈ 𝒩 i ↔ x ∈ ℳ i := he (i := i) (x := x)

theorem IsEvenLinearEquiv.symm_map_mem_iff {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e)
    (i : ZMod 2) (y : N) : e.symm y ∈ ℳ i ↔ y ∈ 𝒩 i := he.symm (i := i) (x := y)

/-- An even linear equivalence is degree-`0` homogeneous as an `R`-linear map. -/
theorem IsEvenLinearEquiv.isHomogeneous {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) :
    LinearMap.IsHomogeneous (e : M →ₗ[R] N) ℳ 𝒩 0 :=
  LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [add_zero]; exact (he (i := i)).mpr hx

theorem isEvenLinearEquiv_iff_isHomogeneous {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {e : M ≃ₗ[R] N} :
    IsEvenLinearEquiv ℳ 𝒩 e ↔
      LinearMap.IsHomogeneous (e : M →ₗ[R] N) ℳ 𝒩 0 ∧
        LinearMap.IsHomogeneous (e.symm : N →ₗ[R] M) 𝒩 ℳ 0 :=
  ⟨fun he ↦ ⟨he.isHomogeneous, he.symm.isHomogeneous⟩,
   fun ⟨h1, h2⟩ i x ↦
    ⟨fun hx ↦ by
      have hs := h2.map_mem hx; rw [add_zero, LinearEquiv.coe_toLinearMap, e.symm_apply_apply] at hs
      exact hs,
     fun hx ↦ by simpa only [add_zero, LinearEquiv.coe_toLinearMap] using h1.map_mem hx⟩⟩

/-- Every degree-`0` homogeneous linear equivalence between direct-sum superspaces is even. -/
theorem isEvenLinearEquiv_of_isHomogeneous {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    {e : M ≃ₗ[R] N} (he : LinearMap.IsHomogeneous (e : M →ₗ[R] N) ℳ 𝒩 0) :
    IsEvenLinearEquiv ℳ 𝒩 e := by
  rw [isEvenLinearEquiv_iff_isHomogeneous]
  refine ⟨he, LinearMap.isHomogeneous_def.mpr fun i y hy ↦ ?_⟩
  rw [add_zero, LinearEquiv.coe_toLinearMap]
  have hdecomp : proj ℳ i (e.symm y) + proj ℳ (i + 1) (e.symm y) = e.symm y := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact proj_zero_add_proj_one ℳ (e.symm y)
    · rw [add_comm, show (1 : ZMod 2) + 1 = 0 by decide]
      exact proj_zero_add_proj_one ℳ (e.symm y)
  have heq : y - e (proj ℳ i (e.symm y)) = e (proj ℳ (i + 1) (e.symm y)) :=
    sub_eq_iff_eq_add.mpr (by
      rw [← map_add, add_comm (proj ℳ (i + 1) (e.symm y)), hdecomp, e.apply_symm_apply])
  have hmem0 : y - e (proj ℳ i (e.symm y)) ∈ 𝒩 i :=
    sub_mem hy (by
      simpa only [add_zero, LinearEquiv.coe_toLinearMap] using he.map_mem (proj_mem ℳ i (e.symm y)))
  have hmem1 : e (proj ℳ (i + 1) (e.symm y)) ∈ 𝒩 (i + 1) := by
    simpa only [add_zero, LinearEquiv.coe_toLinearMap] using
      he.map_mem (proj_mem ℳ (i + 1) (e.symm y))
  have h0 : e (proj ℳ (i + 1) (e.symm y)) = 0 :=
    eq_zero_of_mem_of_mem_add_one 𝒩 (heq ▸ hmem0) hmem1
  have hproj0 : proj ℳ (i + 1) (e.symm y) = 0 := e.injective (h0.trans (map_zero e).symm)
  rw [← hdecomp, hproj0, add_zero]
  exact proj_mem ℳ i (e.symm y)

/-- An even linear equivalence commutes with the homogeneous projections `proj`. -/
theorem IsEvenLinearEquiv.map_proj {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e) (i : ZMod 2) (x : M) :
    e (proj ℳ i x) = proj 𝒩 i (e x) := by
  have h0 : e (proj ℳ 0 x) ∈ 𝒩 0 := (he.map_mem_iff 0 _).mpr (proj_mem ℳ 0 x)
  have h1 : e (proj ℳ 1 x) ∈ 𝒩 1 := (he.map_mem_iff 1 _).mpr (proj_mem ℳ 1 x)
  have hex : e (proj ℳ 0 x) + e (proj ℳ 1 x) = e x := by rw [← map_add, proj_zero_add_proj_one]
  conv_rhs => rw [← hex, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒩 h0, proj_of_mem_ne 𝒩 h1 (by decide), add_zero]
  · rw [proj_of_mem_ne 𝒩 h0 (by decide), proj_of_mem_same 𝒩 h1, zero_add]

/-- Conjugation transport `(e • mul) x y = e (mul (e.symm x) (e.symm y))` of an `R`-bilinear map
along a linear equivalence `e : M ≃ₗ[R] N`. -/
def conjugateBilin (e : M ≃ₗ[R] N) (mul : M →ₗ[R] M →ₗ[R] M) : N →ₗ[R] N →ₗ[R] N :=
  LinearMap.mk₂ R (fun x y ↦ e (mul (e.symm x) (e.symm y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

theorem conjugateBilin_def (e : M ≃ₗ[R] N) (mul : M →ₗ[R] M →ₗ[R] M) :
    conjugateBilin e mul = LinearMap.mk₂ R (fun x y ↦ e (mul (e.symm x) (e.symm y)))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [map_add])
      (fun _ _ _ ↦ by simp only [map_smul]) := rfl

@[simp, grind =] theorem conjugateBilin_apply (e : M ≃ₗ[R] N) (mul : M →ₗ[R] M →ₗ[R] M)
    (x y : N) : conjugateBilin e mul x y = e (mul (e.symm x) (e.symm y)) := rfl

@[simp] theorem conjugateBilin_refl (mul : M →ₗ[R] M →ₗ[R] M) :
    conjugateBilin (LinearEquiv.refl R M) mul = mul := by ext x y; rfl

theorem conjugateBilin_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) (mul : M →ₗ[R] M →ₗ[R] M) :
    conjugateBilin (e₁.trans e₂) mul = conjugateBilin e₂ (conjugateBilin e₁ mul) := by
  ext x y; simp

@[simp] theorem conjugateBilin_symm_apply (e : M ≃ₗ[R] N) (mul : M →ₗ[R] M →ₗ[R] M) :
    conjugateBilin e.symm (conjugateBilin e mul) = mul := by ext x y; simp

@[simp] theorem conjugateBilin_apply_symm (e : M ≃ₗ[R] N) (mul : N →ₗ[R] N →ₗ[R] N) :
    conjugateBilin e (conjugateBilin e.symm mul) = mul := by ext x y; simp

theorem conjugateBilin_add (e : M ≃ₗ[R] N) (mul₁ mul₂ : M →ₗ[R] M →ₗ[R] M) :
    conjugateBilin e (mul₁ + mul₂) = conjugateBilin e mul₁ + conjugateBilin e mul₂ := by
  ext x y; simp

theorem conjugateBilin_smul (e : M ≃ₗ[R] N) (r : R) (mul : M →ₗ[R] M →ₗ[R] M) :
    conjugateBilin e (r • mul) = r • conjugateBilin e mul := by
  ext x y; simp

/-- Conjugation commutes with `LinearMap.mulAssociator`. -/
theorem mulAssociator_conjugateBilin (e : M ≃ₗ[R] N) (mul : M →ₗ[R] M →ₗ[R] M) (x y z : N) :
    LinearMap.mulAssociator (conjugateBilin e mul) x y z =
      e (LinearMap.mulAssociator mul (e.symm x) (e.symm y) (e.symm z)) := by
  simp only [LinearMap.mulAssociator_apply, conjugateBilin_apply, e.symm_apply_apply, map_sub]

/-- Conjugation commutes with `superJacobiatorHom`. -/
theorem superJacobiatorHom_conjugateBilin (e : M ≃ₗ[R] N) (i j k : ZMod 2)
    (br : M →ₗ[R] M →ₗ[R] M) (x y z : N) :
    superJacobiatorHom i j k (conjugateBilin e br) x y z =
      e (superJacobiatorHom i j k br (e.symm x) (e.symm y) (e.symm z)) := by
  simp only [superJacobiatorHom_apply, conjugateBilin_apply, e.symm_apply_apply, map_add,
    map_linearEquiv_units_smul e]

/-- Conjugation commutes with `superSagleDefectHom`. -/
theorem superSagleDefectHom_conjugateBilin (e : M ≃ₗ[R] N) (i j k l : ZMod 2)
    (br : M →ₗ[R] M →ₗ[R] M) (x y z t : N) :
    superSagleDefectHom i j k l (conjugateBilin e br) x y z t =
      e (superSagleDefectHom i j k l br (e.symm x) (e.symm y) (e.symm z) (e.symm t)) := by
  simp only [superSagleDefectHom_apply, conjugateBilin_apply, e.symm_apply_apply, map_sub,
    map_add, map_linearEquiv_units_smul e]

section Transport
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
variable {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e)
include he

/-- Degree-`γ` homogeneity is invariant under conjugation by an even linear equivalence. -/
theorem isHomogeneousBilinearMap_conjugateBilin_iff (γ : ZMod 2) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsHomogeneousBilinearMap 𝒩 γ (conjugateBilin e mul) ↔
      IsHomogeneousBilinearMap ℳ γ mul := by
  simp only [isHomogeneousBilinearMap_iff, conjugateBilin_apply, he.map_mem_iff]
  refine ⟨fun h i j x y hx hy ↦ ?_, fun h i j x y hx hy ↦ ?_⟩
  · have hm := h i j (e x) (e y) ((he.map_mem_iff i x).mpr hx) ((he.map_mem_iff j y).mpr hy)
    simpa only [e.symm_apply_apply] using hm
  · exact h i j (e.symm x) (e.symm y) ((he.symm_map_mem_iff i x).mpr hx)
      ((he.symm_map_mem_iff j y).mpr hy)

/-- Super-symmetry is invariant under conjugation by an even linear equivalence. -/
theorem isSuperSymmBilin_conjugateBilin_iff (θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSymmBilin 𝒩 (conjugateBilin e θ) ↔ IsSuperSymmBilin ℳ θ := by
  simp only [isSuperSymmBilin_iff, conjugateBilin_apply]
  refine ⟨fun h i j x y hx hy ↦ e.injective ?_, fun h i j x y hx hy ↦ ?_⟩
  · have hm := h i j (e x) (e y) ((he.map_mem_iff i x).mpr hx) ((he.map_mem_iff j y).mpr hy)
    simpa only [e.symm_apply_apply, map_linearEquiv_units_smul e] using hm
  · rw [h i j (e.symm x) (e.symm y) ((he.symm_map_mem_iff i x).mpr hx)
      ((he.symm_map_mem_iff j y).mpr hy), map_linearEquiv_units_smul e]

/-- Super-skew-symmetry is invariant under conjugation by an even linear equivalence. -/
theorem isSuperSkewBilin_conjugateBilin_iff (θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSkewBilin 𝒩 (conjugateBilin e θ) ↔ IsSuperSkewBilin ℳ θ := by
  simp only [isSuperSkewBilin_iff, conjugateBilin_apply]
  refine ⟨fun h i j x y hx hy ↦ e.injective ?_, fun h i j x y hx hy ↦ ?_⟩
  · have hm := h i j (e x) (e y) ((he.map_mem_iff i x).mpr hx) ((he.map_mem_iff j y).mpr hy)
    simpa only [e.symm_apply_apply, map_neg, map_linearEquiv_units_smul e] using hm
  · rw [h i j (e.symm x) (e.symm y) ((he.symm_map_mem_iff i x).mpr hx)
      ((he.symm_map_mem_iff j y).mpr hy), map_neg, map_linearEquiv_units_smul e]

/-- Conjugation commutes with `unnormSuperComm`. -/
theorem unnormSuperComm_conjugateBilin [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm 𝒩 (conjugateBilin e mul) = conjugateBilin e (unnormSuperComm ℳ mul) := by
  refine bilinearMap_ext_of_mem 𝒩 fun i j x hx y hy ↦ ?_
  rw [unnormSuperComm_apply_of_mem 𝒩 _ hx hy, conjugateBilin_apply, conjugateBilin_apply,
    conjugateBilin_apply, unnormSuperComm_apply_of_mem ℳ _
      ((he.symm_map_mem_iff i x).mpr hx) ((he.symm_map_mem_iff j y).mpr hy),
    map_sub, map_linearEquiv_units_smul e]

/-- Conjugation commutes with `unnormJordanSuperProd`. -/
theorem unnormJordanSuperProd_conjugateBilin [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition 𝒩] (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormJordanSuperProd 𝒩 (conjugateBilin e mul) =
      conjugateBilin e (unnormJordanSuperProd ℳ mul) := by
  refine bilinearMap_ext_of_mem 𝒩 fun i j x hx y hy ↦ ?_
  rw [unnormJordanSuperProd_apply_of_mem 𝒩 _ hx hy, conjugateBilin_apply, conjugateBilin_apply,
    conjugateBilin_apply, unnormJordanSuperProd_apply_of_mem ℳ _
      ((he.symm_map_mem_iff i x).mpr hx) ((he.symm_map_mem_iff j y).mpr hy),
    map_add, map_linearEquiv_units_smul e]

/-- Conjugation commutes with `superComm`. -/
theorem superComm_conjugateBilin [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [Invertible (2 : R)] (mul : M →ₗ[R] M →ₗ[R] M) :
    superComm 𝒩 (conjugateBilin e mul) = conjugateBilin e (superComm ℳ mul) := by
  rw [superComm_def, superComm_def, conjugateBilin_smul, unnormSuperComm_conjugateBilin he]

/-- Conjugation commutes with `jordanSuperProd`. -/
theorem jordanSuperProd_conjugateBilin [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [Invertible (2 : R)] (mul : M →ₗ[R] M →ₗ[R] M) :
    jordanSuperProd 𝒩 (conjugateBilin e mul) = conjugateBilin e (jordanSuperProd ℳ mul) := by
  rw [jordanSuperProd_def, jordanSuperProd_def, conjugateBilin_smul,
    unnormJordanSuperProd_conjugateBilin he]

/-- Associativity is invariant under conjugation by an even linear equivalence. -/
theorem isAssociativeSuper_conjugateBilin_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssociativeSuper 𝒩 (conjugateBilin e mul) ↔ IsAssociativeSuper ℳ mul := by
  rw [isAssociativeSuper_iff_mulAssociator_eq_zero, isAssociativeSuper_iff_mulAssociator_eq_zero,
    isHomogeneousBilinearMap_conjugateBilin_iff he]
  refine and_congr_right fun _ ↦ ⟨fun h x y z ↦ e.injective ?_, fun h x y z ↦ ?_⟩
  · have hm := h (e x) (e y) (e z)
    rw [map_zero]
    rwa [mulAssociator_conjugateBilin, e.symm_apply_apply, e.symm_apply_apply,
      e.symm_apply_apply] at hm
  · rw [mulAssociator_conjugateBilin, h, map_zero]

/-- Supercommutativity is invariant under conjugation by an even linear equivalence. -/
theorem isSuperCommutativeMul_conjugateBilin_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperCommutativeMul 𝒩 (conjugateBilin e mul) ↔ IsSuperCommutativeMul ℳ mul := by
  rw [isSuperCommutativeMul_def, isSuperCommutativeMul_def,
    isHomogeneousBilinearMap_conjugateBilin_iff he, isSuperSymmBilin_conjugateBilin_iff he]

/-- Semi-alternativity is invariant under conjugation by an even linear equivalence. -/
theorem isSemiAlternativeSuper_conjugateBilin_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSemiAlternativeSuper 𝒩 (conjugateBilin e mul) ↔ IsSemiAlternativeSuper ℳ mul := by
  rw [isSemiAlternativeSuper_iff, isSemiAlternativeSuper_iff,
    isHomogeneousBilinearMap_conjugateBilin_iff he]
  refine and_congr_right fun _ ↦ ⟨fun h i j k x y z hx hy hz ↦ e.injective ?_,
    fun h i j k x y z hx hy hz ↦ ?_⟩
  · have hm := h i j k (e x) (e y) (e z) ((he.map_mem_iff i x).mpr hx)
      ((he.map_mem_iff j y).mpr hy) ((he.map_mem_iff k z).mpr hz)
    simpa only [mulAssociator_conjugateBilin, e.symm_apply_apply,
      map_linearEquiv_units_smul e] using hm
  · simp only [mulAssociator_conjugateBilin,
      h i j k _ _ _ ((he.symm_map_mem_iff i x).mpr hx) ((he.symm_map_mem_iff j y).mpr hy)
        ((he.symm_map_mem_iff k z).mpr hz),
      map_linearEquiv_units_smul e]

/-- Assosymmetry is invariant under conjugation by an even linear equivalence. -/
theorem isAssosymmetricSuper_conjugateBilin_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssosymmetricSuper 𝒩 (conjugateBilin e mul) ↔ IsAssosymmetricSuper ℳ mul := by
  rw [isAssosymmetricSuper_iff, isAssosymmetricSuper_iff,
    isHomogeneousBilinearMap_conjugateBilin_iff he]
  refine and_congr_right fun _ ↦ ⟨fun h i j k x y z hx hy hz ↦ ?_, fun h i j k x y z hx hy hz ↦ ?_⟩
  · have hm := h i j k (e x) (e y) (e z) ((he.map_mem_iff i x).mpr hx)
      ((he.map_mem_iff j y).mpr hy) ((he.map_mem_iff k z).mpr hz)
    simp only [mulAssociator_conjugateBilin, e.symm_apply_apply] at hm
    exact ⟨e.injective (by simpa only [map_linearEquiv_units_smul e] using hm.1),
      e.injective (by simpa only [map_linearEquiv_units_smul e] using hm.2)⟩
  · have hm := h i j k (e.symm x) (e.symm y) (e.symm z) ((he.symm_map_mem_iff i x).mpr hx)
      ((he.symm_map_mem_iff j y).mpr hy) ((he.symm_map_mem_iff k z).mpr hz)
    simp only [mulAssociator_conjugateBilin]
    exact ⟨by rw [hm.1, map_linearEquiv_units_smul e],
      by rw [hm.2, map_linearEquiv_units_smul e]⟩

/-- The perm property is invariant under conjugation by an even linear equivalence. -/
theorem isPermSuper_conjugateBilin_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsPermSuper 𝒩 (conjugateBilin e mul) ↔ IsPermSuper ℳ mul := by
  rw [isPermSuper_iff, isPermSuper_iff, isAssociativeSuper_conjugateBilin_iff he]
  refine and_congr_right fun _ ↦ ⟨fun h i j x y z hx hy ↦ e.injective ?_,
    fun h i j x y z hx hy ↦ ?_⟩
  · have hm := h i j (e x) (e y) (e z) ((he.map_mem_iff i x).mpr hx) ((he.map_mem_iff j y).mpr hy)
    simpa only [conjugateBilin_apply, e.symm_apply_apply, map_linearEquiv_units_smul e] using hm
  · simp only [conjugateBilin_apply, e.symm_apply_apply]
    rw [h i j (e.symm x) (e.symm y) (e.symm z) ((he.symm_map_mem_iff i x).mpr hx)
      ((he.symm_map_mem_iff j y).mpr hy), map_linearEquiv_units_smul e]

/-- Lie-admissibility is invariant under conjugation by an even linear equivalence. -/
theorem isLieAdmissibleSuper_conjugateBilin_iff [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition 𝒩] (mul : M →ₗ[R] M →ₗ[R] M) :
    IsLieAdmissibleSuper 𝒩 (conjugateBilin e mul) ↔ IsLieAdmissibleSuper ℳ mul := by
  rw [isLieAdmissibleSuper_iff, isLieAdmissibleSuper_iff,
    isHomogeneousBilinearMap_conjugateBilin_iff he, unnormSuperComm_conjugateBilin he]
  refine and_congr_right fun _ ↦ ⟨fun h i j k x y z hx hy hz ↦ e.injective ?_,
    fun h i j k x y z hx hy hz ↦ ?_⟩
  · have hm := h i j k (e x) (e y) (e z) ((he.map_mem_iff i x).mpr hx)
      ((he.map_mem_iff j y).mpr hy) ((he.map_mem_iff k z).mpr hz)
    rw [map_zero]
    rwa [superJacobiatorHom_conjugateBilin, e.symm_apply_apply, e.symm_apply_apply,
      e.symm_apply_apply] at hm
  · rw [superJacobiatorHom_conjugateBilin, h i j k _ _ _ ((he.symm_map_mem_iff i x).mpr hx)
      ((he.symm_map_mem_iff j y).mpr hy) ((he.symm_map_mem_iff k z).mpr hz), map_zero]

/-- The Malcev superbracket property is invariant under conjugation by an even equivalence. -/
theorem isMalcevSuperBracket_conjugateBilin_iff (br : M →ₗ[R] M →ₗ[R] M) :
    IsMalcevSuperBracket 𝒩 (conjugateBilin e br) ↔ IsMalcevSuperBracket ℳ br := by
  rw [isMalcevSuperBracket_iff, isMalcevSuperBracket_iff,
    isHomogeneousBilinearMap_conjugateBilin_iff he, isSuperSkewBilin_conjugateBilin_iff he]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i j k l x y z t hx hy hz ht ↦ e.injective ?_,
     fun h i j k l x y z t hx hy hz ht ↦ ?_⟩
  · have hm := h i j k l (e x) (e y) (e z) (e t) ((he.map_mem_iff i x).mpr hx)
      ((he.map_mem_iff j y).mpr hy) ((he.map_mem_iff k z).mpr hz) ((he.map_mem_iff l t).mpr ht)
    rw [map_zero]
    rwa [superSagleDefectHom_conjugateBilin, e.symm_apply_apply, e.symm_apply_apply,
      e.symm_apply_apply, e.symm_apply_apply] at hm
  · rw [superSagleDefectHom_conjugateBilin, h i j k l _ _ _ _
      ((he.symm_map_mem_iff i x).mpr hx) ((he.symm_map_mem_iff j y).mpr hy)
      ((he.symm_map_mem_iff k z).mpr hz) ((he.symm_map_mem_iff l t).mpr ht), map_zero]

end Transport
end EvenEquivAndConjugation

section SuperAlgEquivAndCocycles
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- An even `R`-linear isomorphism of non-associative superalgebras `(M, ℳ, mulM)` and
`(N, 𝒩, mulN)`. -/
structure SuperAlgEquiv (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (mulM : M →ₗ[R] M →ₗ[R] M) (mulN : N →ₗ[R] N →ₗ[R] N) extends M ≃ₗ[R] N where
  /-- The equivalence preserves parity components. -/
  map_mem_iff' : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, toFun x ∈ 𝒩 i ↔ x ∈ ℳ i
  /-- The equivalence preserves the bilinear multiplication. -/
  map_mul' : ∀ x y : M, toFun (mulM x y) = mulN (toFun x) (toFun y)

namespace SuperAlgEquiv

section API
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
  {𝒬 : ZMod 2 → Submodule R P}
  {mulM : M →ₗ[R] M →ₗ[R] M} {mulN : N →ₗ[R] N →ₗ[R] N} {mulP : P →ₗ[R] P →ₗ[R] P}

attribute [coe] SuperAlgEquiv.toLinearEquiv

/-- Coercion from `SuperAlgEquiv` to the underlying `R`-linear equivalence. -/
instance instCoeToLinearEquiv : CoeOut (SuperAlgEquiv ℳ 𝒩 mulM mulN) (M ≃ₗ[R] N) :=
  ⟨SuperAlgEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `SuperAlgEquiv`. -/
instance instEquivLike : EquivLike (SuperAlgEquiv ℳ 𝒩 mulM mulN) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `SuperAlgEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (SuperAlgEquiv ℳ 𝒩 mulM mulN) R M N where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    ⇑(e : M ≃ₗ[R] N) = e := rfl

@[simp] theorem mk_apply (e : M ≃ₗ[R] N) (hmem hmul) (x : M) :
    (⟨e, hmem, hmul⟩ : SuperAlgEquiv ℳ 𝒩 mulM mulN) x = e x := rfl

@[simp, grind =] theorem map_mul (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) (x y : M) :
    e (mulM x y) = mulN (e x) (e y) := e.map_mul' x y

@[simp] theorem map_mem_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) (i : ZMod 2) (x : M) :
    e x ∈ 𝒩 i ↔ x ∈ ℳ i := @e.map_mem_iff' i x

/-- Underlying `IsEvenLinearEquiv` predicate of a `SuperAlgEquiv`. -/
theorem isEvenLinearEquiv (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsEvenLinearEquiv ℳ 𝒩 (e : M ≃ₗ[R] N) := fun i x ↦ e.map_mem_iff i x

/-- Conjugating `mulM` by a `SuperAlgEquiv` recovers `mulN`. -/
theorem conjugateBilin_eq (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    conjugateBilin (e : M ≃ₗ[R] N) mulM = mulN := by
  ext x y
  have hx : e ((e : M ≃ₗ[R] N).symm x) = x := (e : M ≃ₗ[R] N).apply_symm_apply x
  have hy : e ((e : M ≃ₗ[R] N).symm y) = y := (e : M ≃ₗ[R] N).apply_symm_apply y
  rw [conjugateBilin_apply, coe_toLinearEquiv, e.map_mul, hx, hy]

/-- Construct a `SuperAlgEquiv` from an even linear equivalence conjugating `mulM` to `mulN`. -/
def ofIsEvenLinearEquiv (e : M ≃ₗ[R] N) (he : IsEvenLinearEquiv ℳ 𝒩 e)
    (hmul : conjugateBilin e mulM = mulN) : SuperAlgEquiv ℳ 𝒩 mulM mulN where
  toLinearEquiv := e
  map_mem_iff' := he
  map_mul' x y := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hmul (e x)) (e y)
    simpa only [conjugateBilin_apply, e.symm_apply_apply, LinearEquiv.toFun_eq_coe] using h

@[simp] theorem toLinearEquiv_ofIsEvenLinearEquiv (e : M ≃ₗ[R] N) (he : IsEvenLinearEquiv ℳ 𝒩 e)
    (hmul : conjugateBilin e mulM = mulN) :
    (ofIsEvenLinearEquiv e he hmul : M ≃ₗ[R] N) = e := rfl

@[ext] theorem ext {e₁ e₂ : SuperAlgEquiv ℳ 𝒩 mulM mulN} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity superalgebra equivalence on `(M, ℳ, mulM)`. -/
def refl (ℳ : ZMod 2 → Submodule R M) (mulM : M →ₗ[R] M →ₗ[R] M) :
    SuperAlgEquiv ℳ ℳ mulM mulM :=
  ⟨LinearEquiv.refl R M, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

@[simp] theorem refl_apply (x : M) : refl ℳ mulM x = x := rfl

/-- Inhabited instance for superalgebra automorphisms. -/
instance instInhabited : Inhabited (SuperAlgEquiv ℳ ℳ mulM mulM) := ⟨refl ℳ mulM⟩

/-- Inverse of a superalgebra equivalence. -/
@[symm] def symm (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) : SuperAlgEquiv 𝒩 ℳ mulN mulM where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mem_iff' := e.isEvenLinearEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm (mulN x y)) = mulN x y :=
      e.toLinearEquiv.apply_symm_apply (mulN x y)
    change e (e.toLinearEquiv.symm (mulN x y)) =
      e (mulM (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hxy, e.map_mul, hx, hy]

@[simp] theorem symm_apply_apply (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) (x : M) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) (x : N) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x

@[simp] theorem toLinearEquiv_symm (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    (e.symm : N ≃ₗ[R] M) = (e : M ≃ₗ[R] N).symm := rfl

@[simp] theorem symm_symm (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl ℳ mulM).symm = refl ℳ mulM := rfl

/-- Composition of superalgebra equivalences. -/
@[trans] def trans (e₁ : SuperAlgEquiv ℳ 𝒩 mulM mulN) (e₂ : SuperAlgEquiv 𝒩 𝒬 mulN mulP) :
    SuperAlgEquiv ℳ 𝒬 mulM mulP :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
   e₁.isEvenLinearEquiv.trans e₂.isEvenLinearEquiv,
   fun _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : SuperAlgEquiv ℳ 𝒩 mulM mulN)
    (e₂ : SuperAlgEquiv 𝒩 𝒬 mulN mulP) (x : M) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem refl_trans (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) : (refl ℳ mulM).trans e = e := rfl

@[simp] theorem trans_refl (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) : e.trans (refl 𝒩 mulN) = e := rfl

@[simp] theorem self_trans_symm (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    e.trans e.symm = refl ℳ mulM := ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    e.symm.trans e = refl 𝒩 mulN := ext e.apply_symm_apply

/-- Associativity is invariant under `SuperAlgEquiv`. -/
theorem isAssociativeSuper_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsAssociativeSuper ℳ mulM ↔ IsAssociativeSuper 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isAssociativeSuper_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

/-- Supercommutativity is invariant under `SuperAlgEquiv`. -/
theorem isSuperCommutativeMul_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsSuperCommutativeMul ℳ mulM ↔ IsSuperCommutativeMul 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isSuperCommutativeMul_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

/-- Semi-alternativity is invariant under `SuperAlgEquiv`. -/
theorem isSemiAlternativeSuper_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsSemiAlternativeSuper ℳ mulM ↔ IsSemiAlternativeSuper 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isSemiAlternativeSuper_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

/-- Assosymmetry is invariant under `SuperAlgEquiv`. -/
theorem isAssosymmetricSuper_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsAssosymmetricSuper ℳ mulM ↔ IsAssosymmetricSuper 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isAssosymmetricSuper_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

/-- The perm superalgebra property is invariant under `SuperAlgEquiv`. -/
theorem isPermSuper_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsPermSuper ℳ mulM ↔ IsPermSuper 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isPermSuper_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

/-- Lie-admissibility is invariant under `SuperAlgEquiv`. -/
theorem isLieAdmissibleSuper_iff [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsLieAdmissibleSuper ℳ mulM ↔ IsLieAdmissibleSuper 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isLieAdmissibleSuper_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

/-- The Malcev superbracket property is invariant under `SuperAlgEquiv`. -/
theorem isMalcevSuperBracket_iff (e : SuperAlgEquiv ℳ 𝒩 mulM mulN) :
    IsMalcevSuperBracket ℳ mulM ↔ IsMalcevSuperBracket 𝒩 mulN := by
  rw [← e.conjugateBilin_eq]
  exact (isMalcevSuperBracket_conjugateBilin_iff e.isEvenLinearEquiv mulM).symm

end API
end SuperAlgEquiv

section CocycleMethod
variable (ℳ : ZMod 2 → Submodule R M)

/-- Predicate defining `Z²(M, br)`: an even super-symmetric bilinear map `θ` such that `br + θ`
is semi-alternative. -/
def IsSuperSemiAltCocycle (br θ : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 θ ∧ IsSuperSymmBilin ℳ θ ∧ IsSemiAlternativeSuper ℳ (br + θ)

theorem isSuperSemiAltCocycle_def (br θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSemiAltCocycle ℳ br θ =
      (IsHomogeneousBilinearMap ℳ 0 θ ∧ IsSuperSymmBilin ℳ θ ∧
        IsSemiAlternativeSuper ℳ (br + θ)) := rfl

@[simp, grind =] theorem isSuperSemiAltCocycle_iff {br θ : M →ₗ[R] M →ₗ[R] M} :
    IsSuperSemiAltCocycle ℳ br θ ↔
      IsHomogeneousBilinearMap ℳ 0 θ ∧ IsSuperSymmBilin ℳ θ ∧
        IsSemiAlternativeSuper ℳ (br + θ) := Iff.rfl

/-- The semi-alternative cocycle set `Z²(M, br)` of even super-symmetric bilinear maps `θ` for
which `br + θ` is semi-alternative. -/
def SuperSemiAltCocycle (br : M →ₗ[R] M →ₗ[R] M) : Set (M →ₗ[R] M →ₗ[R] M) :=
  {θ | IsSuperSemiAltCocycle ℳ br θ}

theorem superSemiAltCocycle_def (br : M →ₗ[R] M →ₗ[R] M) :
    SuperSemiAltCocycle ℳ br = {θ | IsSuperSemiAltCocycle ℳ br θ} := rfl

@[simp, grind =] theorem mem_superSemiAltCocycle_iff {br θ : M →ₗ[R] M →ₗ[R] M} :
    θ ∈ SuperSemiAltCocycle ℳ br ↔
      IsHomogeneousBilinearMap ℳ 0 θ ∧ IsSuperSymmBilin ℳ θ ∧
        IsSemiAlternativeSuper ℳ (br + θ) := Iff.rfl

variable {ℳ} in
theorem IsSuperSemiAltCocycle.isHomogeneous {br θ : M →ₗ[R] M →ₗ[R] M}
    (hθ : IsSuperSemiAltCocycle ℳ br θ) : IsHomogeneousBilinearMap ℳ 0 θ := hθ.1

variable {ℳ} in
theorem IsSuperSemiAltCocycle.isSuperSymmBilin {br θ : M →ₗ[R] M →ₗ[R] M}
    (hθ : IsSuperSemiAltCocycle ℳ br θ) : IsSuperSymmBilin ℳ θ := hθ.2.1

variable {ℳ} in
theorem IsSuperSemiAltCocycle.isSemiAlternativeSuper {br θ : M →ₗ[R] M →ₗ[R] M}
    (hθ : IsSuperSemiAltCocycle ℳ br θ) : IsSemiAlternativeSuper ℳ (br + θ) := hθ.2.2

/-- Expanded eight-term characterization of `θ ∈ SuperSemiAltCocycle ℳ br` for an even bracket
`br`. -/
theorem mem_superSemiAltCocycle_iff_expanded {br θ : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsHomogeneousBilinearMap ℳ 0 br) :
    θ ∈ SuperSemiAltCocycle ℳ br ↔
      IsHomogeneousBilinearMap ℳ 0 θ ∧ IsSuperSymmBilin ℳ θ ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          θ (θ x y) z + br (θ x y) z + θ (br x y) z + br (br x y) z +
            koszulSign i (j + k) •
              (θ y (θ z x) + br y (θ z x) + θ y (br z x) + br y (br z x)) =
          θ x (θ y z) + br x (θ y z) + θ x (br y z) + br x (br y z) +
            koszulSign i (j + k) •
              (θ (θ y z) x + br (θ y z) x + θ (br y z) x + br (br y z) x) := by
  rw [mem_superSemiAltCocycle_iff]
  refine and_congr_right fun hθ ↦ and_congr_right fun _ ↦ ?_
  rw [isSemiAlternativeSuper_iff]
  refine ⟨fun ⟨_, h⟩ i j k x y z hx hy hz ↦ ?_, fun h ↦ ⟨hbr.add hθ, fun i j k x y z hx hy hz ↦ ?_⟩⟩
  · have hm := h i j k x y z hx hy hz
    simp only [LinearMap.mulAssociator_apply, LinearMap.add_apply, map_add, smul_add, smul_sub]
      at hm
    refine eq_of_sub_eq_zero ?_
    rw [← sub_eq_zero.mpr hm]
    simp only [smul_add]
    abel
  · have hm := h i j k x y z hx hy hz
    simp only [smul_add] at hm
    simp only [LinearMap.mulAssociator_apply, LinearMap.add_apply, map_add, smul_add, smul_sub]
    refine eq_of_sub_eq_zero ?_
    rw [← sub_eq_zero.mpr hm]
    abel

/-- Right action `(θ * φ) x y = φ.symm (θ (φ x) (φ y))` of linear automorphisms `φ : M ≃ₗ[R] M`
on bilinear maps `θ`. -/
def cocycleAct (φ : M ≃ₗ[R] M) (θ : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  conjugateBilin φ.symm θ

theorem cocycleAct_def (φ : M ≃ₗ[R] M) (θ : M →ₗ[R] M →ₗ[R] M) :
    cocycleAct φ θ = conjugateBilin φ.symm θ := rfl

@[simp, grind =] theorem cocycleAct_apply (φ : M ≃ₗ[R] M) (θ : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    cocycleAct φ θ x y = φ.symm (θ (φ x) (φ y)) := rfl

@[simp] theorem cocycleAct_refl (θ : M →ₗ[R] M →ₗ[R] M) :
    cocycleAct (LinearEquiv.refl R M) θ = θ := by ext x y; rfl

theorem cocycleAct_trans (φ₁ φ₂ : M ≃ₗ[R] M) (θ : M →ₗ[R] M →ₗ[R] M) :
    cocycleAct (φ₁.trans φ₂) θ = cocycleAct φ₁ (cocycleAct φ₂ θ) := by
  ext x y; simp

/-- The cocycle set `SuperSemiAltCocycle ℳ br` is invariant under the right action of even
bracket automorphisms `φ : SuperAlgEquiv ℳ ℳ br br`. -/
theorem cocycleAct_mem_superSemiAltCocycle {br θ : M →ₗ[R] M →ₗ[R] M}
    (φ : SuperAlgEquiv ℳ ℳ br br) (hθ : θ ∈ SuperSemiAltCocycle ℳ br) :
    cocycleAct (φ : M ≃ₗ[R] M) θ ∈ SuperSemiAltCocycle ℳ br := by
  rw [mem_superSemiAltCocycle_iff] at hθ ⊢
  have hφ : IsEvenLinearEquiv ℳ ℳ (φ : M ≃ₗ[R] M).symm := φ.isEvenLinearEquiv.symm
  refine ⟨(isHomogeneousBilinearMap_conjugateBilin_iff hφ 0 θ).mpr hθ.1,
    (isSuperSymmBilin_conjugateBilin_iff hφ θ).mpr hθ.2.1, ?_⟩
  have hbr : conjugateBilin (φ : M ≃ₗ[R] M).symm br = br := by
    simpa only [SuperAlgEquiv.toLinearEquiv_symm] using φ.symm.conjugateBilin_eq
  have heq : br + cocycleAct (φ : M ≃ₗ[R] M) θ =
      conjugateBilin (φ : M ≃ₗ[R] M).symm (br + θ) := by
    rw [conjugateBilin_add, hbr, cocycleAct_def]
  rw [heq]
  exact (isSemiAlternativeSuper_conjugateBilin_iff hφ (br + θ)).mpr hθ.2.2

/-- Reconstruction: when `2` is invertible, the Jordan superproduct `jordanSuperProd ℳ mul` of
any semi-alternative superalgebra `(M, ℳ, mul)` belongs to
`SuperSemiAltCocycle ℳ (superComm ℳ mul)`, with `superComm ℳ mul + jordanSuperProd ℳ mul = mul`. -/
theorem jordanSuperProd_mem_superSemiAltCocycle [DirectSum.Decomposition ℳ] [Invertible (2 : R)]
    {mul : M →ₗ[R] M →ₗ[R] M} (hmul : IsSemiAlternativeSuper ℳ mul) :
    jordanSuperProd ℳ mul ∈ SuperSemiAltCocycle ℳ (superComm ℳ mul) := by
  rw [mem_superSemiAltCocycle_iff]
  refine ⟨isHomogeneousBilinearMap_jordanSuperProd ℳ hmul.1,
    isSuperSymmBilin_jordanSuperProd ℳ mul, ?_⟩
  rwa [superComm_add_jordanSuperProd ℳ mul]

/-- **Orbit-isomorphism theorem**: when `2` is invertible, for a super-skew-symmetric bracket
`br` and super-symmetric maps `θ, ϑ`, `(M, br + θ)` and `(M, br + ϑ)` are isomorphic as
superalgebras if and only if there exists an even bracket automorphism `φ : SuperAlgEquiv ℳ ℳ br br`
with `cocycleAct (φ : M ≃ₗ[R] M) θ = ϑ`. -/
theorem exists_superAlgEquiv_add_iff_exists_aut [DirectSum.Decomposition ℳ] [Invertible (2 : R)]
    {br θ ϑ : M →ₗ[R] M →ₗ[R] M} (hbr : IsSuperSkewBilin ℳ br)
    (hθ : IsSuperSymmBilin ℳ θ) (hϑ : IsSuperSymmBilin ℳ ϑ) :
    Nonempty (SuperAlgEquiv ℳ ℳ (br + θ) (br + ϑ)) ↔
      ∃ φ : SuperAlgEquiv ℳ ℳ br br, cocycleAct (φ : M ≃ₗ[R] M) θ = ϑ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨φ, hact⟩ ↦ ?_⟩
  · have hes : IsEvenLinearEquiv ℳ ℳ (e : M ≃ₗ[R] M) := e.isEvenLinearEquiv
    have hconj : conjugateBilin (e : M ≃ₗ[R] M) (br + θ) = br + ϑ := e.conjugateBilin_eq
    have hsc := congrArg (superComm ℳ) hconj
    rw [superComm_conjugateBilin hes,
      superComm_add_of_isSuperSkew_of_isSuperSymm ℳ hbr hθ,
      superComm_add_of_isSuperSkew_of_isSuperSymm ℳ hbr hϑ] at hsc
    have hjp := congrArg (jordanSuperProd ℳ) hconj
    rw [jordanSuperProd_conjugateBilin hes,
      jordanSuperProd_add_of_isSuperSkew_of_isSuperSymm ℳ hbr hθ,
      jordanSuperProd_add_of_isSuperSkew_of_isSuperSymm ℳ hbr hϑ] at hjp
    refine ⟨(SuperAlgEquiv.ofIsEvenLinearEquiv (e : M ≃ₗ[R] M) hes hsc).symm, ?_⟩
    rw [cocycleAct_def, SuperAlgEquiv.toLinearEquiv_symm,
      SuperAlgEquiv.toLinearEquiv_ofIsEvenLinearEquiv, LinearEquiv.symm_symm]
    exact hjp
  · have he : IsEvenLinearEquiv ℳ ℳ (φ : M ≃ₗ[R] M).symm := φ.isEvenLinearEquiv.symm
    have hbr' : conjugateBilin (φ : M ≃ₗ[R] M).symm br = br := by
      simpa only [SuperAlgEquiv.toLinearEquiv_symm] using φ.symm.conjugateBilin_eq
    have hsum : conjugateBilin (φ : M ≃ₗ[R] M).symm (br + θ) = br + ϑ := by
      rw [conjugateBilin_add, hbr', ← cocycleAct_def, hact]
    exact ⟨SuperAlgEquiv.ofIsEvenLinearEquiv (φ : M ≃ₗ[R] M).symm he hsum⟩

end CocycleMethod
end SuperAlgEquivAndCocycles

end Superalgebra
