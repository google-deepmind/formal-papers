module

public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# The Koszul complex with module coefficients: core complex and functoriality

For a commutative ring `R`, an `R`-module `M`, an `R`-linear functional `φ : Module.Dual R M`, and
a coefficient `R`-module `N`, tensoring the exterior Koszul complex `K(φ)` over `R` with `N` yields
the homological Koszul complex `K(φ; N)` with `n`-th chain module `⋀[R]^n M ⊗[R] N` and boundary
operator `koszulModuleDifferential φ N n = d_n^φ ⊗ id_N`.

This file defines `PaperLib.koszulModuleDifferential`, the `ℕ`-indexed homological chain complex
`PaperLib.koszulModuleComplex φ N` in `ChainComplex (ModuleCat R) ℕ`, degree-zero range and
homotopy identities for the tensored differential, exactness characterization in positive degrees,
covariant functoriality in both `(M, φ)` (`mapLeft`, `mapLeftIso`) and `N` (`mapRight`,
`mapRightIso`), and the `R`-linear additive functor
`PaperLib.koszulModuleFunctor φ : ModuleCat R ⥤ ChainComplex (ModuleCat R) ℕ`.

## Main definitions

* `PaperLib.koszulModuleDifferential`: the tensored Koszul differential
  `d_n^φ ⊗ id_N : (⋀[R]^(n + 1) M ⊗[R] N) →ₗ[R] (⋀[R]^n M ⊗[R] N)`.
* `PaperLib.koszulModuleComplex`: the `ℕ`-indexed homological chain complex `K(φ; N)` in
  `ChainComplex (ModuleCat R) ℕ`.
* `PaperLib.koszulModuleComplex.mapLeft` and `PaperLib.koszulModuleComplex.mapLeftIso`: covariant
  functoriality in `(M, φ)` for `R`-linear maps `g : M →ₗ[R] M'` satisfying `ψ ∘ₗ g = φ`.
* `PaperLib.koszulModuleComplex.mapRight` and `PaperLib.koszulModuleComplex.mapRightIso`:
  covariant functoriality in the coefficient `R`-module `N`.
* `PaperLib.koszulModuleFunctor`: the covariant `R`-linear additive functor
  `ModuleCat R ⥤ ChainComplex (ModuleCat R) ℕ`.

## Main results

* `PaperLib.koszulModuleDifferential_comp_koszulModuleDifferential` and
  `PaperLib.koszulModuleComplex.exactAt_succ_iff`: square-zero differential law and positive-degree
  exactness criterion for `K(φ; N)`.
* `PaperLib.lid_zeroEquiv_rTensor_comp_koszulModuleDifferential_zero` and
  `PaperLib.map_range_koszulModuleDifferential_zero`: identification of the degree-zero
  differential and its image `LinearMap.range φ • (⊤ : Submodule R N)` under
  `⋀[R]^0 M ⊗[R] N ≃ₗ[R] N`.
* `PaperLib.koszulModuleDifferential_comp_map_left`,
  `PaperLib.lTensor_comp_koszulModuleDifferential`, and
  `PaperLib.koszulModuleComplex.mapLeft_comp_mapRight`: naturality of the differential and
  commutativity of left and right functoriality.
* `PaperLib.koszulModuleDifferential_comp_wedgeLeft_rTensor_zero` and
  `PaperLib.wedgeLeft_rTensor_comp_koszulModuleDifferential_add`: exterior-multiplication homotopy
  identities `d_0^{φ, N} ∘ (wedgeLeft m 0 ⊗ id_N) = φ(m) • id` and
  `(wedgeLeft m n ⊗ id_N) ∘ d_n^{φ, N} + d_{n+1}^{φ, N} ∘ (wedgeLeft m (n + 1) ⊗ id_N) = φ(m) • id`.

## References

* J.-L. Koszul, *Homologie et cohomologie des algèbres de Lie*,
  Bull. Soc. Math. France **78** (1950), 65–127. DOI: `10.24033/bsmf.1410`.
* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Revised ed.,
  Cambridge Stud. Adv. Math. **39**, Cambridge Univ. Press, 1998. ISBN `0-521-56674-6`.
* H. Matsumura, *Commutative Ring Theory*,
  Cambridge Stud. Adv. Math. **8**, Cambridge Univ. Press, 1987. ISBN `978-0-521-36764-6`.
* C. A. Weibel, *An Introduction to Homological Algebra*,
  Cambridge Stud. Adv. Math. **38**, Cambridge Univ. Press, 1994. ISBN `978-0-521-43500-0`.
-/

public section

noncomputable section

universe u v w

namespace PaperLib

open CategoryTheory Limits TauCeti
open scoped TensorProduct

section Differential

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N]

/-- The Koszul differential `⋀[R]^(n + 1) M ⊗[R] N →ₗ[R] ⋀[R]^n M ⊗[R] N` of a linear functional
`φ` with coefficients in an `R`-module `N`, defined as `koszulDifferential φ n ⊗ id_N`. -/
def koszulModuleDifferential (n : ℕ) : (⋀[R]^(n + 1) M ⊗[R] N) →ₗ[R] (⋀[R]^n M ⊗[R] N) :=
  LinearMap.rTensor N (koszulDifferential φ n)

/-- Definitional expansion of `koszulModuleDifferential` as right tensoring with `N`. -/
theorem koszulModuleDifferential_def (n : ℕ) :
    koszulModuleDifferential φ N n = LinearMap.rTensor N (koszulDifferential φ n) :=
  (rfl)

/-- On pure tensors, `koszulModuleDifferential` acts on the exterior-power factor by
`koszulDifferential φ n` and fixes the coefficient factor in `N`. -/
@[simp, grind =]
theorem koszulModuleDifferential_tmul (n : ℕ) (x : ⋀[R]^(n + 1) M) (y : N) :
    koszulModuleDifferential φ N n (x ⊗ₜ[R] y) = koszulDifferential φ n x ⊗ₜ[R] y :=
  (rfl)

/-- Alternating-deletion formula for `koszulModuleDifferential` on a wedge product tensored with a
coefficient element `y ∈ N`. -/
theorem koszulModuleDifferential_ιMulti_tmul (n : ℕ) (v : Fin (n + 1) → M) (y : N) :
    koszulModuleDifferential φ N n (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] y) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * φ (v i)) •
        (exteriorPower.ιMulti R n (i.removeNth v) ⊗ₜ[R] y) := by
  simp only [koszulModuleDifferential_tmul, koszulDifferential_ιMulti, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

/-- Consecutive Koszul differentials with coefficients in `N` compose to zero. -/
@[simp]
theorem koszulModuleDifferential_comp_koszulModuleDifferential (n : ℕ) :
    koszulModuleDifferential φ N n ∘ₗ koszulModuleDifferential φ N (n + 1) = 0 := by
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def, ← LinearMap.rTensor_comp,
    koszulDifferential_comp_koszulDifferential, LinearMap.rTensor_zero]

/-- Elementwise square-zero identity for `koszulModuleDifferential`. -/
@[simp]
theorem koszulModuleDifferential_koszulModuleDifferential (n : ℕ) (z : ⋀[R]^(n + 2) M ⊗[R] N) :
    koszulModuleDifferential φ N n (koszulModuleDifferential φ N (n + 1) z) = 0 :=
  LinearMap.congr_fun (koszulModuleDifferential_comp_koszulModuleDifferential φ N n) z

/-- Under the canonical identification `⋀[R]^0 M ⊗[R] N ≃ₗ[R] R ⊗[R] N ≃ₗ[R] N`, the degree-zero
Koszul differential with coefficients in `N` becomes `x ⊗ₜ y ↦ φ(oneEquiv x) • y`. -/
theorem lid_zeroEquiv_rTensor_comp_koszulModuleDifferential_zero :
    ((TensorProduct.lid R N).toLinearMap ∘ₗ
        LinearMap.rTensor N (exteriorPower.zeroEquiv R M).toLinearMap) ∘ₗ
      koszulModuleDifferential φ N 0 =
      (TensorProduct.lid R N).toLinearMap ∘ₗ
        LinearMap.rTensor N (φ ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap) := by
  rw [LinearMap.comp_assoc, koszulModuleDifferential_def, ← LinearMap.rTensor_comp,
    zeroEquiv_comp_koszulDifferential_zero]

/-- Transporting the image of `koszulModuleDifferential φ N 0` along `⋀[R]^0 M ⊗[R] N ≃ₗ[R] N`
yields the submodule `LinearMap.range φ • (⊤ : Submodule R N)`. -/
theorem map_range_koszulModuleDifferential_zero :
    (LinearMap.range (koszulModuleDifferential φ N 0)).map
        ((TensorProduct.lid R N).toLinearMap ∘ₗ
          LinearMap.rTensor N (exteriorPower.zeroEquiv R M).toLinearMap) =
      LinearMap.range φ • (⊤ : Submodule R N) := by
  rw [← LinearMap.range_comp, lid_zeroEquiv_rTensor_comp_koszulModuleDifferential_zero,
    LinearMap.rTensor_comp, ← LinearMap.comp_assoc,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (LinearMap.rTensor_surjective N
        (exteriorPower.oneEquiv R M).surjective))]
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap, eq_top_iff]
    intro z _
    rw [Submodule.mem_comap]
    refine TensorProduct.inductionOn z (fun m y ↦ ?_) fun a b ha hb ↦ by
      rw [map_add]
      exact add_mem ha hb
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul] using
      Submodule.smul_mem_smul (LinearMap.mem_range_self φ m) Submodule.mem_top
  · rw [Submodule.smul_le]
    rintro r ⟨m, rfl⟩ y _
    exact ⟨m ⊗ₜ[R] y, by simp⟩

variable {φ} in
/-- Left naturality of `koszulModuleDifferential`: if `ψ ∘ₗ g = φ`, then `⋀ g ⊗ id_N` intertwines
the Koszul differentials of `φ` and `ψ` with coefficients in `N`. -/
theorem koszulModuleDifferential_comp_map_left {M' : Type*} [AddCommGroup M'] [Module R M']
    {ψ : Module.Dual R M'} {g : M →ₗ[R] M'} (h : ψ ∘ₗ g = φ) (n : ℕ) :
    koszulModuleDifferential ψ N n ∘ₗ LinearMap.rTensor N (exteriorPower.map (n + 1) g) =
      LinearMap.rTensor N (exteriorPower.map n g) ∘ₗ koszulModuleDifferential φ N n := by
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp, koszulDifferential_comp_map _ h n]

/-- Elementwise left naturality of `koszulModuleDifferential`. -/
@[simp]
theorem koszulModuleDifferential_map_left {M' : Type*} [AddCommGroup M'] [Module R M']
    (ψ : Module.Dual R M') (g : M →ₗ[R] M') (n : ℕ) (z : ⋀[R]^(n + 1) M ⊗[R] N) :
    koszulModuleDifferential ψ N n (LinearMap.rTensor N (exteriorPower.map (n + 1) g) z) =
      LinearMap.rTensor N (exteriorPower.map n g)
        (koszulModuleDifferential (ψ ∘ₗ g) N n z) :=
  LinearMap.congr_fun (koszulModuleDifferential_comp_map_left N rfl n) z

/-- Right naturality of `koszulModuleDifferential`: for any `R`-linear map `f : N →ₗ[R] N'`,
`id ⊗ f` intertwines `koszulModuleDifferential φ N n` and `koszulModuleDifferential φ N' n`. -/
theorem lTensor_comp_koszulModuleDifferential {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (n : ℕ) :
    LinearMap.lTensor (⋀[R]^n M) f ∘ₗ koszulModuleDifferential φ N n =
      koszulModuleDifferential φ N' n ∘ₗ LinearMap.lTensor (⋀[R]^(n + 1) M) f := by
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- Elementwise right naturality of `koszulModuleDifferential`. -/
@[simp]
theorem lTensor_koszulModuleDifferential {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (n : ℕ) (z : ⋀[R]^(n + 1) M ⊗[R] N) :
    LinearMap.lTensor (⋀[R]^n M) f (koszulModuleDifferential φ N n z) =
      koszulModuleDifferential φ N' n (LinearMap.lTensor (⋀[R]^(n + 1) M) f z) :=
  LinearMap.congr_fun (lTensor_comp_koszulModuleDifferential φ N f n) z

/-- Degree-zero Koszul homotopy identity with module coefficients:
`d_0^{φ, N} ∘ (wedgeLeft m 0 ⊗ id_N) = φ(m) • id`. -/
theorem koszulModuleDifferential_comp_wedgeLeft_rTensor_zero (m : M) :
    koszulModuleDifferential φ N 0 ∘ₗ LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft m 0) =
      φ m • LinearMap.id := by
  rw [koszulModuleDifferential_def, ← LinearMap.rTensor_comp,
    koszulDifferential_comp_wedgeLeft_zero, LinearMap.rTensor_smul, LinearMap.rTensor_id]

/-- Positive-degree Koszul homotopy identity with module coefficients:
`(wedgeLeft m n ⊗ id_N) ∘ d_n^{φ, N} + d_{n+1}^{φ, N} ∘ (wedgeLeft m (n + 1) ⊗ id_N)` equals
`φ(m) • id`. -/
theorem wedgeLeft_rTensor_comp_koszulModuleDifferential_add (m : M) (n : ℕ) :
    LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft m n) ∘ₗ koszulModuleDifferential φ N n +
        koszulModuleDifferential φ N (n + 1) ∘ₗ
          LinearMap.rTensor N (ExteriorAlgebra.wedgeLeft m (n + 1)) =
      φ m • LinearMap.id := by
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_add, wedgeLeft_comp_koszulDifferential_add,
    LinearMap.rTensor_smul, LinearMap.rTensor_id]

end Differential

section Complex

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The **Koszul complex with module coefficients** `K(φ; N)` of a linear functional `φ : M →ₗ[R] R`
and an `R`-module `N`: the `ℕ`-indexed homological chain complex in `ModuleCat R` with `n`-th term
`⋀[R]^n M ⊗[R] N` and differential `koszulModuleDifferential φ N`. -/
@[expose] def koszulModuleComplex (φ : Module.Dual R M) (N : Type w) [AddCommGroup N]
    [Module R N] : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (⋀[R]^n M ⊗[R] N))
    (fun n ↦ ModuleCat.ofHom (koszulModuleDifferential φ N n))
    fun n ↦ ModuleCat.hom_ext (koszulModuleDifferential_comp_koszulModuleDifferential φ N n)

/-- In degree `n`, the chain module of `koszulModuleComplex φ N` is `⋀[R]^n M ⊗[R] N`. -/
@[simp, grind =]
theorem koszulModuleComplex_X (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N]
    (n : ℕ) :
    (koszulModuleComplex φ N).X n = ModuleCat.of R (⋀[R]^n M ⊗[R] N) :=
  (rfl)

/-- The differential `(n + 1) → n` of `koszulModuleComplex φ N` is
`koszulModuleDifferential φ N n`. -/
theorem koszulModuleComplex_d (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N]
    (n : ℕ) :
    (koszulModuleComplex φ N).d (n + 1) n = ModuleCat.ofHom (koszulModuleDifferential φ N n) := by
  simp [koszulModuleComplex]

/-- Elementwise evaluation of the differential of `koszulModuleComplex φ N`. -/
@[simp, grind =]
theorem koszulModuleComplex_d_apply (φ : Module.Dual R M) (N : Type w) [AddCommGroup N]
    [Module R N] (n : ℕ) (z : ⋀[R]^(n + 1) M ⊗[R] N) :
    ((koszulModuleComplex φ N).d (n + 1) n).hom z = koszulModuleDifferential φ N n z :=
  congr($(koszulModuleComplex_d φ N n).hom z)

end Complex

namespace koszulModuleComplex

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The Koszul complex `K(φ; N)` is exact in degree `k + 1` if and only if the linear maps
`koszulModuleDifferential φ N (k + 1)` and `koszulModuleDifferential φ N k` are exact. -/
theorem exactAt_succ_iff (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N]
    (k : ℕ) :
    (koszulModuleComplex φ N).ExactAt (k + 1) ↔
      Function.Exact (koszulModuleDifferential φ N (k + 1)) (koszulModuleDifferential φ N k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, koszulModuleComplex_d]
  rfl

section MapLeft

variable {M' M'' : Type v} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {φ : Module.Dual R M} {ψ : Module.Dual R M'} {χ : Module.Dual R M''}

/-- The chain map `K(φ; N) ⟶ K(ψ; N)` induced by `g : M →ₗ[R] M'` with `ψ ∘ₗ g = φ`, acting in
degree `n` as `⋀^n g ⊗ id_N`. -/
def mapLeft (g : M →ₗ[R] M') (h : ψ ∘ₗ g = φ) (N : Type w) [AddCommGroup N] [Module R N] :
    koszulModuleComplex φ N ⟶ koszulModuleComplex ψ N :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (LinearMap.rTensor N (exteriorPower.map n g)))
    fun n ↦ by
      rw [koszulModuleComplex_d, koszulModuleComplex_d]
      exact ModuleCat.hom_ext (koszulModuleDifferential_comp_map_left N h n)

/-- In degree `n`, `mapLeft g h N` acts as `LinearMap.rTensor N (exteriorPower.map n g)`. -/
@[simp]
theorem mapLeft_f (g : M →ₗ[R] M') (h : ψ ∘ₗ g = φ) (N : Type w) [AddCommGroup N] [Module R N]
    (n : ℕ) :
    (mapLeft g h N).f n = ModuleCat.ofHom (LinearMap.rTensor N (exteriorPower.map n g)) :=
  (rfl)

/-- `mapLeft` preserves the identity linear map on `M`. -/
@[simp]
theorem mapLeft_id (N : Type w) [AddCommGroup N] [Module R N] :
    mapLeft (φ := φ) LinearMap.id (LinearMap.comp_id φ) N = 𝟙 (koszulModuleComplex φ N) := by
  ext n : 1
  rw [mapLeft_f, exteriorPower.map_id, LinearMap.rTensor_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- `mapLeft` respects composition of compatible linear maps. -/
@[reassoc]
theorem mapLeft_comp (g : M →ₗ[R] M') (h : ψ ∘ₗ g = φ) (g' : M' →ₗ[R] M'') (h' : χ ∘ₗ g' = ψ)
    (N : Type w) [AddCommGroup N] [Module R N] :
    mapLeft (g' ∘ₗ g) (by rw [← LinearMap.comp_assoc, h', h]) N =
      mapLeft g h N ≫ mapLeft g' h' N := by
  ext n : 1
  rw [mapLeft_f, HomologicalComplex.comp_f, mapLeft_f, mapLeft_f, exteriorPower.map_comp,
    LinearMap.rTensor_comp]
  exact ModuleCat.ofHom_comp _ _

/-- The chain isomorphism `K(φ; N) ≅ K(ψ; N)` induced by a linear equivalence `e : M ≃ₗ[R] M'`
satisfying `ψ ∘ₗ e.toLinearMap = φ`. -/
def mapLeftIso (e : M ≃ₗ[R] M') (h : ψ ∘ₗ e.toLinearMap = φ) (N : Type w) [AddCommGroup N]
    [Module R N] :
    koszulModuleComplex φ N ≅ koszulModuleComplex ψ N where
  hom := mapLeft e.toLinearMap h N
  inv := mapLeft e.symm.toLinearMap
    (by rw [← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) N
  hom_inv_id := by
    rw [← mapLeft_comp, ← mapLeft_id]
    congr 1
    exact e.symm_comp
  inv_hom_id := by
    rw [← mapLeft_comp, ← mapLeft_id]
    congr 1
    exact e.comp_symm

/-- Forward chain map of `mapLeftIso`. -/
@[simp]
theorem mapLeftIso_hom (e : M ≃ₗ[R] M') (h : ψ ∘ₗ e.toLinearMap = φ) (N : Type w)
    [AddCommGroup N] [Module R N] :
    (mapLeftIso e h N).hom = mapLeft e.toLinearMap h N :=
  (rfl)

/-- Inverse chain map of `mapLeftIso`. -/
@[simp]
theorem mapLeftIso_inv (e : M ≃ₗ[R] M') (h : ψ ∘ₗ e.toLinearMap = φ) (N : Type w)
    [AddCommGroup N] [Module R N] :
    (mapLeftIso e h N).inv =
      mapLeft e.symm.toLinearMap
        (by rw [← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) N :=
  (rfl)

end MapLeft

section MapRight

variable (φ : Module.Dual R M) {N₁ N₂ N₃ : Type w} [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]

/-- The chain map `K(φ; N₁) ⟶ K(φ; N₂)` induced by an `R`-linear map `f : N₁ →ₗ[R] N₂` of
coefficient modules, acting in degree `n` as `id_{⋀^n M} ⊗ f`. -/
def mapRight (f : N₁ →ₗ[R] N₂) : koszulModuleComplex φ N₁ ⟶ koszulModuleComplex φ N₂ :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (LinearMap.lTensor (⋀[R]^n M) f)) fun n ↦ by
    rw [koszulModuleComplex_d, koszulModuleComplex_d]
    exact ModuleCat.hom_ext (lTensor_comp_koszulModuleDifferential φ N₁ f n).symm

/-- In degree `n`, `mapRight φ f` acts as `LinearMap.lTensor (⋀[R]^n M) f`. -/
@[simp]
theorem mapRight_f (f : N₁ →ₗ[R] N₂) (n : ℕ) :
    (mapRight φ f).f n = ModuleCat.ofHom (LinearMap.lTensor (⋀[R]^n M) f) :=
  (rfl)

/-- `mapRight` sends the identity linear map on `N₁` to the identity chain map. -/
@[simp]
theorem mapRight_id : mapRight φ (LinearMap.id : N₁ →ₗ[R] N₁) = 𝟙 (koszulModuleComplex φ N₁) := by
  ext n : 1
  rw [mapRight_f, LinearMap.lTensor_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- `mapRight` sends the zero linear map to the zero chain map. -/
@[simp]
theorem mapRight_zero : mapRight φ (0 : N₁ →ₗ[R] N₂) = 0 := by
  ext n : 1
  rw [mapRight_f, LinearMap.lTensor_zero, HomologicalComplex.zero_f_apply]
  exact ModuleCat.ofHom_zero

/-- `mapRight` is additive in the coefficient linear map. -/
@[simp]
theorem mapRight_add (f g : N₁ →ₗ[R] N₂) :
    mapRight φ (f + g) = mapRight φ f + mapRight φ g := by
  ext n : 1
  rw [mapRight_f, LinearMap.lTensor_add, HomologicalComplex.add_f_apply, mapRight_f, mapRight_f]
  exact ModuleCat.ofHom_add _ _

/-- `mapRight` is `R`-linear in the coefficient linear map. -/
@[simp]
theorem mapRight_smul (r : R) (f : N₁ →ₗ[R] N₂) :
    mapRight φ (r • f) = r • mapRight φ f := by
  ext n : 1
  rw [mapRight_f, LinearMap.lTensor_smul, HomologicalComplex.smul_f_apply, mapRight_f]
  exact ModuleCat.hom_ext rfl

/-- `mapRight` preserves composition of coefficient linear maps. -/
@[reassoc]
theorem mapRight_comp (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    mapRight φ (g ∘ₗ f) = mapRight φ f ≫ mapRight φ g := by
  ext n : 1
  rw [mapRight_f, HomologicalComplex.comp_f, mapRight_f, mapRight_f, LinearMap.lTensor_comp]
  exact ModuleCat.ofHom_comp _ _

/-- Left and right functoriality of `koszulModuleComplex` commute. -/
@[reassoc]
theorem mapLeft_comp_mapRight {M' : Type v} [AddCommGroup M'] [Module R M']
    {ψ : Module.Dual R M'} (g : M →ₗ[R] M') (h : ψ ∘ₗ g = φ) (f : N₁ →ₗ[R] N₂) :
    mapLeft g h N₁ ≫ mapRight ψ f = mapRight φ f ≫ mapLeft g h N₂ := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, mapLeft_f, mapRight_f, mapRight_f,
    mapLeft_f]
  refine ModuleCat.hom_ext ?_
  change LinearMap.lTensor (⋀[R]^n M') f ∘ₗ LinearMap.rTensor N₁ (exteriorPower.map n g) =
    LinearMap.rTensor N₂ (exteriorPower.map n g) ∘ₗ LinearMap.lTensor (⋀[R]^n M) f
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- The chain isomorphism `K(φ; N₁) ≅ K(φ; N₂)` induced by a linear equivalence `e : N₁ ≃ₗ[R] N₂`
of coefficient modules. -/
def mapRightIso (e : N₁ ≃ₗ[R] N₂) : koszulModuleComplex φ N₁ ≅ koszulModuleComplex φ N₂ where
  hom := mapRight φ e.toLinearMap
  inv := mapRight φ e.symm.toLinearMap
  hom_inv_id := by
    rw [← mapRight_comp, e.symm_comp, mapRight_id]
  inv_hom_id := by
    rw [← mapRight_comp, e.comp_symm, mapRight_id]

/-- Forward chain map of `mapRightIso`. -/
@[simp]
theorem mapRightIso_hom (e : N₁ ≃ₗ[R] N₂) :
    (mapRightIso φ e).hom = mapRight φ e.toLinearMap :=
  (rfl)

/-- Inverse chain map of `mapRightIso`. -/
@[simp]
theorem mapRightIso_inv (e : N₁ ≃ₗ[R] N₂) :
    (mapRightIso φ e).inv = mapRight φ e.symm.toLinearMap :=
  (rfl)

end MapRight

end koszulModuleComplex

section Functor

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (φ : Module.Dual R M)

/-- The covariant `R`-linear functor `ModuleCat R ⥤ ChainComplex (ModuleCat R) ℕ` sending a
coefficient module `N` to `koszulModuleComplex φ N` and a morphism `f` to `mapRight φ f.hom`. -/
@[expose] def koszulModuleFunctor :
    ModuleCat.{max u v w} R ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj N := koszulModuleComplex φ N
  map f := koszulModuleComplex.mapRight φ f.hom
  map_id N := by simp [ModuleCat.hom_id]
  map_comp f g := by simp [ModuleCat.hom_comp, koszulModuleComplex.mapRight_comp]

/-- Object evaluation of `koszulModuleFunctor`. -/
@[simp]
theorem koszulModuleFunctor_obj (N : ModuleCat.{max u v w} R) :
    (koszulModuleFunctor.{u, v, w} φ).obj N = koszulModuleComplex φ N :=
  (rfl)

/-- Morphism evaluation of `koszulModuleFunctor`. -/
@[simp]
theorem koszulModuleFunctor_map {N₁ N₂ : ModuleCat.{max u v w} R} (f : N₁ ⟶ N₂) :
    (koszulModuleFunctor.{u, v, w} φ).map f = koszulModuleComplex.mapRight φ f.hom :=
  (rfl)

/-- `koszulModuleFunctor φ` is an additive functor. -/
instance instAdditiveKoszulModuleFunctor : (koszulModuleFunctor.{u, v, w} φ).Additive where
  map_add {_ _} {f g} := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.lTensor_add (⋀[R]^n M) f.hom g.hom)

/-- `koszulModuleFunctor φ` is an `R`-linear functor. -/
instance instLinearKoszulModuleFunctor : (koszulModuleFunctor.{u, v, w} φ).Linear R where
  map_smul {_ _} f r := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.lTensor_smul (⋀[R]^n M) r f.hom)

end Functor

end PaperLib
