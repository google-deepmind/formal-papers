module

public import PaperLib.Algebra.Lie.InvertibleDerivation
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Complex, Para-Complex, Pseudo-Riemannian, and Symplectic Lie Algebras

Coordinate-free algebraic geometry of bilinear brackets `bracket : G →ₗ[R] G →ₗ[R] G` over a
commutative ring `R`, with canonical bridges to Mathlib `[LieRing L] [LieAlgebra R L]` via
`LieAlgebra.lieBracket R L`:

1. **Nijenhuis torsion & complex / para-complex / complex-product structures**:
   `LinearMap.nijenhuisTorsion`, `LinearMap.IsComplexLieStructure`,
   `LinearMap.IsAbelianComplexLieStructure`, `LinearMap.IsParaComplexLieStructure`,
   `LinearMap.IsAbelianParaComplexLieStructure`, `LinearMap.IsComplexProductLieStructure`,
   automatic integrability of abelian structures, `toLinearEquiv`, `(J ∘ₗ K)² = id`,
   `eigenspaceEquiv : ker (K - id) ≃ₗ[R] ker (K + id)`, and the finite-dimensional `finrank`
   equivalence for equal-rank eigenspaces.
2. **Pseudo-Riemannian Lie algebras, Levi-Civita Koszul products, and flatness**:
   `LinearMap.IsLieBracket`, `LinearMap.IsPseudoRiemannianLieAlgebra`, `LinearMap.koszulForm`,
   `LinearMap.IsLeviCivitaProduct`, `LinearMap.leviCivitaProduct`, and
   `LinearMap.IsFlatPseudoRiemannianLieAlgebra`, proving the Koszul characterization, uniqueness,
   explicit construction from a flat isomorphism when `[Invertible (2 : R)]`, finite-dimensional
   `∃!`, and equivalence of flatness with vanishing `algCurvature`.
3. **Symplectic Lie algebras, Chu's theorem, and symplectic left-symmetric algebras**:
   `LinearMap.IsSymplecticCocycle`, `LinearMap.IsSymplecticLieAlgebra`, `LinearMap.IsChuProduct`,
   `LinearMap.chuProduct`, `LinearMap.IsInvariantBilinForm`, `LinearMap.IsSymplecticLeftSymmetric`,
   Chu's theorem (`commBracket mul = bracket`, `IsLeftSymmetric mul`, uniqueness, explicit
   `chuProduct`, finite-dimensional `∃!`, coadjoint intertwining), the bridge to
   `LinearMap.BilinForm.IsLieTwoCocycle`, and the symplectic Lie algebra and Chu comparison of any
   symplectic left-symmetric algebra.
4. **Nontrivial positive and negative witnesses** on `R × R` over `[Nontrivial R]`.

## Main declarations

- `LinearMap.nijenhuisTorsion`, `LinearMap.nijenhuisTorsion_self`,
  `LinearMap.nijenhuisTorsion_swap`, `LinearMap.IsComplexLieStructure`,
  `LinearMap.IsAbelianComplexLieStructure`, `LinearMap.IsParaComplexLieStructure`,
  `LinearMap.IsAbelianParaComplexLieStructure`, `LinearMap.IsComplexProductLieStructure`,
  `LinearMap.isComplexLieStructure_of_abelian`, `LinearMap.isParaComplexLieStructure_of_abelian`,
  `LinearMap.IsComplexLieStructure.toLinearEquiv`,
  `LinearMap.IsParaComplexLieStructure.toLinearEquiv`,
  `LinearMap.IsComplexProductLieStructure.comp_comp_self`,
  `LinearMap.IsComplexProductLieStructure.eigenspaceEquiv`,
  `LinearMap.nonempty_ker_add_id_equiv_ker_sub_id_iff_finrank`,
  `LinearMap.isParaComplexLieStructure_iff_finrank`.
- `LinearMap.IsLieBracket`, `LieAlgebra.isLieBracket_lieBracket`,
  `LinearMap.IsPseudoRiemannianLieAlgebra`, `LinearMap.koszulForm`,
  `LinearMap.IsLeviCivitaProduct`, `LinearMap.isLeviCivitaProduct_iff_commBracket_and_skew`,
  `LinearMap.IsLeviCivitaProduct.eq_of_separatingLeft`, `LinearMap.leviCivitaProduct`,
  `LinearMap.existsUnique_isLeviCivitaProduct`, `LinearMap.IsFlatPseudoRiemannianLieAlgebra`,
  `LinearMap.isFlatPseudoRiemannianLieAlgebra_iff_algCurvature_eq_zero`.
- `LinearMap.IsSymplecticCocycle`, `LinearMap.isSymplecticCocycle_lieBracket_iff`,
  `LinearMap.IsSymplecticLieAlgebra`, `LinearMap.IsChuProduct`,
  `LinearMap.IsChuProduct.commBracket_eq`, `LinearMap.IsChuProduct.isLeftSymmetric`,
  `LinearMap.IsChuProduct.eq_of_separatingLeft`, `LinearMap.chuProduct`,
  `LinearMap.existsUnique_isChuProduct`, `LinearMap.IsChuProduct.coadjoint_intertwine`,
  `LinearMap.IsChuProduct.apply_bracket_eq_neg_apply_mul`, `LinearMap.IsInvariantBilinForm`,
  `LinearMap.IsSymplecticLeftSymmetric`,
  `LinearMap.IsSymplecticLeftSymmetric.isSymplecticLieAlgebra`,
  `LinearMap.IsSymplecticLeftSymmetric.isChuProduct`.
- `LinearMap.stdComplexEnd`, `LinearMap.stdParaComplexEnd`, `LinearMap.stdHyperbolicForm`,
  `LinearMap.stdSymplecticForm`, `LinearMap.stdAbelianSympLSAMul`,
  `LinearMap.stdComplexProductWitness`, `LinearMap.stdPseudoRiemannianWitness`,
  `LinearMap.stdSymplecticLeftSymmetricWitness`.
-/

@[expose] public section

namespace LinearMap

/-! ### 1. Nijenhuis Torsion and Complex, Para-Complex, and Complex-Product Structures -/

section NijenhuisAndComplexProduct
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G)

/-- The *Nijenhuis torsion* of `A : Module.End R G` for an `R`-bilinear bracket `bracket`, given by
`N_A(u, v) = [A u, A v] - A [A u, v] - A [u, A v] + A (A [u, v])`. -/
def nijenhuisTorsion (A : Module.End R G) : G →ₗ[R] G →ₗ[R] G :=
  bracket.compl₁₂ A A - (bracket.compl₁₂ A LinearMap.id).compr₂ A -
    (bracket.compl₁₂ LinearMap.id A).compr₂ A + bracket.compr₂ (A ∘ₗ A)

/-- Definitional unfolding of `LinearMap.nijenhuisTorsion`. -/
theorem nijenhuisTorsion_def (A : Module.End R G) :
    nijenhuisTorsion bracket A =
      bracket.compl₁₂ A A - (bracket.compl₁₂ A LinearMap.id).compr₂ A -
        (bracket.compl₁₂ LinearMap.id A).compr₂ A + bracket.compr₂ (A ∘ₗ A) := rfl

@[simp, grind =] theorem nijenhuisTorsion_apply (A : Module.End R G) (u v : G) :
    nijenhuisTorsion bracket A u v =
      bracket (A u) (A v) - A (bracket (A u) v) - A (bracket u (A v)) + A (A (bracket u v)) := rfl

@[simp, grind =] theorem nijenhuisTorsion_zero_bracket (A : Module.End R G) :
    nijenhuisTorsion (0 : G →ₗ[R] G →ₗ[R] G) A = 0 := by ext u v; simp

@[simp, grind =] theorem nijenhuisTorsion_zero_end :
    nijenhuisTorsion bracket 0 = 0 := by ext u v; simp

@[simp, grind =] theorem nijenhuisTorsion_id :
    nijenhuisTorsion bracket LinearMap.id = 0 := by
  ext u v; simp only [nijenhuisTorsion_apply, LinearMap.id_apply, LinearMap.zero_apply]; abel

/-- For an alternating bracket (`bracket x x = 0`), the Nijenhuis torsion vanishes on the
diagonal. -/
theorem nijenhuisTorsion_self {bracket : G →ₗ[R] G →ₗ[R] G}
    (hself : ∀ x : G, bracket x x = 0) (A : Module.End R G) (u : G) :
    nijenhuisTorsion bracket A u u = 0 := by
  rw [nijenhuisTorsion_apply, hself (A u), hself u, map_zero, map_zero,
    bracket_skew_of_self hself (A u) u, map_neg]; abel

/-- For an alternating bracket (`bracket x x = 0`), the Nijenhuis torsion is skew-symmetric. -/
theorem nijenhuisTorsion_swap {bracket : G →ₗ[R] G →ₗ[R] G}
    (hself : ∀ x : G, bracket x x = 0) (A : Module.End R G) (u v : G) :
    nijenhuisTorsion bracket A v u = -nijenhuisTorsion bracket A u v := by
  simp only [nijenhuisTorsion_apply]
  rw [bracket_skew_of_self hself (A u) (A v), bracket_skew_of_self hself u (A v),
    bracket_skew_of_self hself (A u) v, bracket_skew_of_self hself u v]
  simp only [map_neg]; abel

/-- Simplified Nijenhuis torsion formula when `A ∘ₗ A = -LinearMap.id`. -/
theorem nijenhuisTorsion_of_comp_self_eq_neg_id {A : Module.End R G}
    (hA : A ∘ₗ A = -LinearMap.id) (u v : G) :
    nijenhuisTorsion bracket A u v =
      bracket (A u) (A v) - A (bracket (A u) v) - A (bracket u (A v)) - bracket u v := by
  have hAA : A (A (bracket u v)) = -bracket u v := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hA (bracket u v)
  rw [nijenhuisTorsion_apply, hAA, ← sub_eq_add_neg]

/-- Simplified Nijenhuis torsion formula when `A ∘ₗ A = LinearMap.id`. -/
theorem nijenhuisTorsion_of_comp_self_eq_id {A : Module.End R G}
    (hA : A ∘ₗ A = LinearMap.id) (u v : G) :
    nijenhuisTorsion bracket A u v =
      bracket (A u) (A v) - A (bracket (A u) v) - A (bracket u (A v)) + bracket u v := by
  have hAA : A (A (bracket u v)) = bracket u v := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hA (bracket u v)
  rw [nijenhuisTorsion_apply, hAA]

/-- A *complex structure* on `(G, bracket)` is an endomorphism `J` with `J ∘ₗ J = -id` and
vanishing Nijenhuis torsion `nijenhuisTorsion bracket J = 0`. -/
def IsComplexLieStructure (J : Module.End R G) : Prop :=
  J ∘ₗ J = -LinearMap.id ∧ nijenhuisTorsion bracket J = 0

/-- Definitional unfolding of `LinearMap.IsComplexLieStructure`. -/
theorem isComplexLieStructure_def (J : Module.End R G) :
    IsComplexLieStructure bracket J =
      (J ∘ₗ J = -LinearMap.id ∧ nijenhuisTorsion bracket J = 0) := rfl

@[simp, grind =] theorem isComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {J : Module.End R G} :
    IsComplexLieStructure bracket J ↔
      J ∘ₗ J = -LinearMap.id ∧ nijenhuisTorsion bracket J = 0 := Iff.rfl

/-- An *abelian complex structure* on `(G, bracket)` is a complex structure `J` with
`[J u, J v] = [u, v]` for all `u, v : G`. -/
def IsAbelianComplexLieStructure (J : Module.End R G) : Prop :=
  IsComplexLieStructure bracket J ∧ ∀ u v : G, bracket (J u) (J v) = bracket u v

/-- Definitional unfolding of `LinearMap.IsAbelianComplexLieStructure`. -/
theorem isAbelianComplexLieStructure_def (J : Module.End R G) :
    IsAbelianComplexLieStructure bracket J =
      (IsComplexLieStructure bracket J ∧ ∀ u v : G, bracket (J u) (J v) = bracket u v) := rfl

/-- Equivalence unfolding of `LinearMap.IsAbelianComplexLieStructure`. -/
theorem isAbelianComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {J : Module.End R G} :
    IsAbelianComplexLieStructure bracket J ↔
      IsComplexLieStructure bracket J ∧ ∀ u v : G, bracket (J u) (J v) = bracket u v := Iff.rfl

/-- A *para-complex structure* on `(G, bracket)` is an involution `K` (`K ∘ₗ K = id`) with
`N_K = 0` whose `-1`- and `+1`-eigenspaces `ker (K + id)` and `ker (K - id)` are isomorphic. -/
def IsParaComplexLieStructure (K : Module.End R G) : Prop :=
  K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
    Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id))

/-- Definitional unfolding of `LinearMap.IsParaComplexLieStructure`. -/
theorem isParaComplexLieStructure_def (K : Module.End R G) :
    IsParaComplexLieStructure bracket K =
      (K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
        Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id))) :=
  rfl

@[simp, grind =] theorem isParaComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {K : Module.End R G} :
    IsParaComplexLieStructure bracket K ↔
      K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
        Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id)) :=
  Iff.rfl

/-- An *abelian para-complex structure* on `(G, bracket)` is a para-complex structure `K` with
`[K u, K v] = -[u, v]` for all `u, v : G`. -/
def IsAbelianParaComplexLieStructure (K : Module.End R G) : Prop :=
  IsParaComplexLieStructure bracket K ∧ ∀ u v : G, bracket (K u) (K v) = -bracket u v

/-- Definitional unfolding of `LinearMap.IsAbelianParaComplexLieStructure`. -/
theorem isAbelianParaComplexLieStructure_def (K : Module.End R G) :
    IsAbelianParaComplexLieStructure bracket K =
      (IsParaComplexLieStructure bracket K ∧
        ∀ u v : G, bracket (K u) (K v) = -bracket u v) := rfl

/-- Equivalence unfolding of `LinearMap.IsAbelianParaComplexLieStructure`. -/
theorem isAbelianParaComplexLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {K : Module.End R G} :
    IsAbelianParaComplexLieStructure bracket K ↔
      IsParaComplexLieStructure bracket K ∧
        ∀ u v : G, bracket (K u) (K v) = -bracket u v := Iff.rfl

/-- A *complex-product structure* on `(G, bracket)` is an anticommuting pair `(J, K)` of a complex
structure `J` and a para-complex structure `K` (`K ∘ₗ J = -(J ∘ₗ K)`). -/
def IsComplexProductLieStructure (J K : Module.End R G) : Prop :=
  IsComplexLieStructure bracket J ∧ IsParaComplexLieStructure bracket K ∧
    K ∘ₗ J = -(J ∘ₗ K)

/-- Definitional unfolding of `LinearMap.IsComplexProductLieStructure`. -/
theorem isComplexProductLieStructure_def (J K : Module.End R G) :
    IsComplexProductLieStructure bracket J K =
      (IsComplexLieStructure bracket J ∧ IsParaComplexLieStructure bracket K ∧
        K ∘ₗ J = -(J ∘ₗ K)) := rfl

/-- Equivalence unfolding of `LinearMap.IsComplexProductLieStructure`. -/
theorem isComplexProductLieStructure_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {J K : Module.End R G} :
    IsComplexProductLieStructure bracket J K ↔
      IsComplexLieStructure bracket J ∧ IsParaComplexLieStructure bracket K ∧
        K ∘ₗ J = -(J ∘ₗ K) := Iff.rfl

variable {bracket}

/-- Pointwise evaluation `J (J u) = -u` for a complex structure `J`. -/
theorem IsComplexLieStructure.apply_apply {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (u : G) : J (J u) = -u := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ.1 u

/-- Pointwise evaluation `K (K u) = u` for a para-complex structure `K`. -/
theorem IsParaComplexLieStructure.apply_apply {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) (u : G) : K (K u) = u := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK.1 u

/-- Automatic integrability of an abelian almost-complex structure: if `J ∘ₗ J = -id` and
`[J u, J v] = [u, v]`, then `N_J = 0`, so `J` is an abelian complex structure. -/
theorem isComplexLieStructure_of_abelian {J : Module.End R G} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hab : ∀ u v : G, bracket (J u) (J v) = bracket u v) :
    IsAbelianComplexLieStructure bracket J := by
  have hJJ : ∀ x : G, J (J x) = -x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  refine ⟨⟨hJ2, ?_⟩, hab⟩
  ext u v
  rw [nijenhuisTorsion_of_comp_self_eq_neg_id bracket hJ2, hab u v]
  have hcross : bracket (J u) v = -bracket u (J v) := by
    have h1 := hab (J u) v
    rw [hJJ u, map_neg, LinearMap.neg_apply] at h1
    exact h1.symm
  rw [hcross, map_neg, LinearMap.zero_apply, LinearMap.zero_apply]; abel

/-- Automatic integrability of an abelian almost-para-complex structure: if `K ∘ₗ K = id`,
`[K u, K v] = -[u, v]`, and `ker (K + id) ≃ₗ[R] ker (K - id)` is nonempty, then `N_K = 0`. -/
theorem isParaComplexLieStructure_of_abelian {K : Module.End R G} (hK2 : K ∘ₗ K = LinearMap.id)
    (heig : Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[R] LinearMap.ker (K - LinearMap.id)))
    (hab : ∀ u v : G, bracket (K u) (K v) = -bracket u v) :
    IsAbelianParaComplexLieStructure bracket K := by
  have hKK : ∀ x : G, K (K x) = x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK2 x
  refine ⟨⟨hK2, ?_, heig⟩, hab⟩
  ext u v
  rw [nijenhuisTorsion_of_comp_self_eq_id bracket hK2, hab u v]
  have hcross : bracket (K u) v = -bracket u (K v) := by
    have h1 := hab (K u) v
    rw [hKK u] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  rw [hcross, map_neg, LinearMap.zero_apply, LinearMap.zero_apply]; abel

/-- Every complex structure `J` is an `R`-linear automorphism with inverse `-J`. -/
def IsComplexLieStructure.toLinearEquiv {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) : G ≃ₗ[R] G where
  toLinearMap := J
  invFun := fun u ↦ -J u
  left_inv u := by simp [hJ.apply_apply u]
  right_inv u := by simp [hJ.apply_apply u]

@[simp, grind =] theorem IsComplexLieStructure.toLinearEquiv_apply {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (u : G) : hJ.toLinearEquiv u = J u := rfl

@[simp, grind =] theorem IsComplexLieStructure.toLinearEquiv_symm_apply {J : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (u : G) : hJ.toLinearEquiv.symm u = -J u := rfl

/-- Every para-complex structure `K` is an involutive `R`-linear automorphism with inverse `K`. -/
def IsParaComplexLieStructure.toLinearEquiv {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) : G ≃ₗ[R] G where
  toLinearMap := K
  invFun := K
  left_inv u := hK.apply_apply u
  right_inv u := hK.apply_apply u

@[simp, grind =] theorem IsParaComplexLieStructure.toLinearEquiv_apply {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) (u : G) : hK.toLinearEquiv u = K u := rfl

@[simp, grind =] theorem IsParaComplexLieStructure.toLinearEquiv_symm_apply {K : Module.End R G}
    (hK : IsParaComplexLieStructure bracket K) (u : G) : hK.toLinearEquiv.symm u = K u := rfl

/-- Given anticommuting `J, K : Module.End R G` with `J ∘ₗ J = -id` and `K ∘ₗ K = id`, the
composition `J ∘ₗ K` is an involution: `(J ∘ₗ K) ∘ₗ (J ∘ₗ K) = LinearMap.id`. -/
theorem comp_comp_self_of_anticomm {J K : Module.End R G} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hK2 : K ∘ₗ K = LinearMap.id) (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    (J ∘ₗ K) ∘ₗ (J ∘ₗ K) = LinearMap.id := by
  ext u
  have hJJ : ∀ x, J (J x) = -x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  have hKK : ∀ x, K (K x) = x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hK2 x
  have hKJ' : ∀ x, K (J x) = -J (K x) := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hKJ x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hKJ' (K u), hKK u, map_neg, hJJ u, neg_neg]

/-- For a complex-product structure `(J, K)`, the endomorphism `J ∘ₗ K` is an involution. -/
theorem IsComplexProductLieStructure.comp_comp_self {J K : Module.End R G}
    (hJK : IsComplexProductLieStructure bracket J K) :
    (J ∘ₗ K) ∘ₗ (J ∘ₗ K) = LinearMap.id :=
  comp_comp_self_of_anticomm hJK.1.1 hJK.2.1.1 hJK.2.2

/-- Whenever `J, K : Module.End R G` satisfy `J ∘ₗ J = -id` and `K ∘ₗ J = -(J ∘ₗ K)`,
`J` induces an `R`-linear isomorphism `ker (K - id) ≃ₗ[R] ker (K + id)` with inverse `-J`. -/
def eigenspaceEquivOfAnticomm {J K : Module.End R G} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    LinearMap.ker (K - LinearMap.id) ≃ₗ[R] LinearMap.ker (K + LinearMap.id) where
  toFun u :=
    ⟨J u.val, by
      have hu : K u.val = u.val := sub_eq_zero.mp (LinearMap.mem_ker.mp u.property)
      have hKJu : K (J u.val) = -J (K u.val) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hKJ u.val
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, hKJu, hu, neg_add_cancel]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun v :=
    ⟨-J v.val, by
      have hv : K v.val = -v.val := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp v.property)
      have hKJv : K (J v.val) = -J (K v.val) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hKJ v.val
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_neg, hKJv, hv, map_neg,
        neg_neg, sub_self]⟩
  left_inv u := by
    ext
    have hJJ : J (J u.val) = -u.val := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 u.val
    change -J (J u.val) = u.val; rw [hJJ, neg_neg]
  right_inv v := by
    ext
    have hJJ : J (J v.val) = -v.val := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 v.val
    change J (-J v.val) = v.val; rw [map_neg, hJJ, neg_neg]

@[simp, grind =] theorem eigenspaceEquivOfAnticomm_coe_apply {J K : Module.End R G}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (hKJ : K ∘ₗ J = -(J ∘ₗ K))
    (u : LinearMap.ker (K - LinearMap.id)) :
    (eigenspaceEquivOfAnticomm hJ2 hKJ u : G) = J u.val := rfl

@[simp, grind =] theorem eigenspaceEquivOfAnticomm_symm_coe_apply {J K : Module.End R G}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (hKJ : K ∘ₗ J = -(J ∘ₗ K))
    (v : LinearMap.ker (K + LinearMap.id)) :
    ((eigenspaceEquivOfAnticomm hJ2 hKJ).symm v : G) = -J v.val := rfl

/-- In a complex-product structure `(J, K)`, `J` induces an explicit `R`-linear isomorphism
`ker (K - id) ≃ₗ[R] ker (K + id)`. -/
def IsComplexProductLieStructure.eigenspaceEquiv {J K : Module.End R G}
    (hJK : IsComplexProductLieStructure bracket J K) :
    LinearMap.ker (K - LinearMap.id) ≃ₗ[R] LinearMap.ker (K + LinearMap.id) :=
  eigenspaceEquivOfAnticomm hJK.1.1 hJK.2.2

@[simp, grind =] theorem IsComplexProductLieStructure.eigenspaceEquiv_coe_apply
    {J K : Module.End R G} (hJK : IsComplexProductLieStructure bracket J K)
    (u : LinearMap.ker (K - LinearMap.id)) : (hJK.eigenspaceEquiv u : G) = J u.val := rfl

/-- Constructor for `IsComplexProductLieStructure`: once `J` is a complex structure and `K` is an
integrable involution anticommuting with `J`, the eigenspace equivalence is supplied by `J`. -/
theorem isComplexProductLieStructure_of_anticomm {J K : Module.End R G}
    (hJ : IsComplexLieStructure bracket J) (hK2 : K ∘ₗ K = LinearMap.id)
    (hNK : nijenhuisTorsion bracket K = 0) (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    IsComplexProductLieStructure bracket J K :=
  ⟨hJ, ⟨hK2, hNK, ⟨(eigenspaceEquivOfAnticomm hJ.1 hKJ).symm⟩⟩, hKJ⟩
end NijenhuisAndComplexProduct

section ParaComplexFinrank
variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] [FiniteDimensional F G]

/-- Over a finite-dimensional vector space, `Nonempty (ker (K + id) ≃ₗ[F] ker (K - id))` is
equivalent to equality of dimensions `finrank F (ker (K + id)) = finrank F (ker (K - id))`. -/
theorem nonempty_ker_add_id_equiv_ker_sub_id_iff_finrank (K : Module.End F G) :
    Nonempty (LinearMap.ker (K + LinearMap.id) ≃ₗ[F] LinearMap.ker (K - LinearMap.id)) ↔
      Module.finrank F (LinearMap.ker (K + LinearMap.id)) =
        Module.finrank F (LinearMap.ker (K - LinearMap.id)) :=
  FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq

/-- Finite-dimensional characterization of `IsParaComplexLieStructure` using `Module.finrank`. -/
theorem isParaComplexLieStructure_iff_finrank (bracket : G →ₗ[F] G →ₗ[F] G)
    (K : Module.End F G) :
    IsParaComplexLieStructure bracket K ↔
      K ∘ₗ K = LinearMap.id ∧ nijenhuisTorsion bracket K = 0 ∧
        Module.finrank F (LinearMap.ker (K + LinearMap.id)) =
          Module.finrank F (LinearMap.ker (K - LinearMap.id)) := by
  rw [isParaComplexLieStructure_iff, nonempty_ker_add_id_equiv_ker_sub_id_iff_finrank]
end ParaComplexFinrank

/-! ### 2. Pseudo-Riemannian Lie Algebras, Levi-Civita Koszul Products, and Flatness -/

section PseudoRiemannian
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G) (g : LinearMap.BilinForm R G)

/-- An `R`-bilinear map `bracket` is a *Lie bracket* if it is alternating (`bracket u u = 0`) and
satisfies the cyclic Jacobi identity. -/
def IsLieBracket : Prop :=
  (∀ u : G, bracket u u = 0) ∧
    ∀ u v w : G, cyclicSum (fun x y z ↦ bracket x (bracket y z)) u v w = 0

/-- Definitional unfolding of `LinearMap.IsLieBracket`. -/
theorem isLieBracket_def :
    IsLieBracket bracket =
      ((∀ u : G, bracket u u = 0) ∧
        ∀ u v w : G, cyclicSum (fun x y z ↦ bracket x (bracket y z)) u v w = 0) := rfl

@[simp, grind =] theorem isLieBracket_iff {bracket : G →ₗ[R] G →ₗ[R] G} :
    IsLieBracket bracket ↔
      (∀ u : G, bracket u u = 0) ∧
        ∀ u v w : G, bracket u (bracket v w) + bracket v (bracket w u) + bracket w (bracket u v) =
          0 := Iff.rfl

/-- Skew-symmetry `bracket v u = -bracket u v` of a Lie bracket. -/
theorem IsLieBracket.skew {bracket : G →ₗ[R] G →ₗ[R] G} (h : IsLieBracket bracket)
    (u v : G) : bracket v u = -bracket u v := bracket_skew_of_self h.1 u v

/-- The commutator bracket of any Lie-admissible product is a Lie bracket. -/
theorem IsLieAdmissible.isLieBracket_commBracket {mul : G →ₗ[R] G →ₗ[R] G}
    (h : IsLieAdmissible mul) : IsLieBracket (commBracket mul) := ⟨commBracket_self mul, h⟩

/-- A *pseudo-Riemannian Lie algebra* consists of a Lie bracket `bracket` and a symmetric
nondegenerate bilinear form `g` on `G`. -/
def IsPseudoRiemannianLieAlgebra : Prop :=
  IsLieBracket bracket ∧ g.IsSymm ∧ g.Nondegenerate

/-- Definitional unfolding of `LinearMap.IsPseudoRiemannianLieAlgebra`. -/
theorem isPseudoRiemannianLieAlgebra_def :
    IsPseudoRiemannianLieAlgebra bracket g =
      (IsLieBracket bracket ∧ g.IsSymm ∧ g.Nondegenerate) := rfl

/-- Equivalence unfolding of `LinearMap.IsPseudoRiemannianLieAlgebra`. -/
theorem isPseudoRiemannianLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} :
    IsPseudoRiemannianLieAlgebra bracket g ↔
      IsLieBracket bracket ∧ g.IsSymm ∧ g.Nondegenerate := Iff.rfl

/-- The Koszul trilinear expression `g [u, v] w + g [w, u] v + g [w, v] u`. -/
def koszulForm (u v w : G) : R := g (bracket u v) w + g (bracket w u) v + g (bracket w v) u

/-- Definitional unfolding of `LinearMap.koszulForm`. -/
theorem koszulForm_def (u v w : G) :
    koszulForm bracket g u v w = g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := rfl

@[simp, grind =] theorem koszulForm_apply (u v w : G) :
    koszulForm bracket g u v w = g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := rfl

/-- An `R`-bilinear product `conn` is a *Levi-Civita product* for `(bracket, g)` if it satisfies
the `2`-scaled Koszul identity `2 • g (conn u v) w = koszulForm bracket g u v w`. -/
def IsLeviCivitaProduct (conn : G →ₗ[R] G →ₗ[R] G) : Prop :=
  ∀ u v w : G, 2 • g (conn u v) w = koszulForm bracket g u v w

/-- Definitional unfolding of `LinearMap.IsLeviCivitaProduct`. -/
theorem isLeviCivitaProduct_def (conn : G →ₗ[R] G →ₗ[R] G) :
    IsLeviCivitaProduct bracket g conn =
      ∀ u v w : G, 2 • g (conn u v) w = koszulForm bracket g u v w := rfl

@[simp, grind =] theorem isLeviCivitaProduct_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} {conn : G →ₗ[R] G →ₗ[R] G} :
    IsLeviCivitaProduct bracket g conn ↔
      ∀ u v w : G,
        2 • g (conn u v) w = g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := Iff.rfl

/-- Every torsion-free (`commBracket conn = bracket`) and `g`-skew-left-multiplication product
satisfies Koszul's formula in any characteristic. -/
theorem isLeviCivitaProduct_of_commBracket_and_skew {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} (hg : g.IsSymm) {conn : G →ₗ[R] G →ₗ[R] G}
    (htors : commBracket conn = bracket)
    (hskew : ∀ u v w : G, g (conn u v) w + g v (conn u w) = 0) :
    IsLeviCivitaProduct bracket g conn := by
  intro u v w
  have hlie : ∀ x y : G, conn x y - conn y x = bracket x y := fun x y ↦ by
    rw [← htors, commBracket_apply]
  rw [koszulForm_apply, ← hlie u v, ← hlie w u, ← hlie w v]
  simp only [map_sub, LinearMap.sub_apply]
  have huv : g (conn v u) w + g (conn v w) u = 0 := by rw [hg.eq (conn v w) u]; exact hskew v u w
  have hwu : g (conn w u) v + g (conn w v) u = 0 := by rw [hg.eq (conn w v) u]; exact hskew w u v
  have huw : g (conn u w) v = -g (conn u v) w := by
    rw [hg.eq (conn u w) v]; exact eq_neg_of_add_eq_zero_right (hskew u v w)
  rw [two_nsmul]
  have hrel :
      g (conn u v) w - g (conn v u) w + (g (conn w u) v - g (conn u w) v) +
        (g (conn w v) u - g (conn v w) u) =
      g (conn u v) w - g (conn u w) v + (g (conn w u) v + g (conn w v) u) -
        (g (conn v u) w + g (conn v w) u) := by abel
  rw [hrel, huw, hwu, huv]; abel

/-- **Koszul characterization of the Levi-Civita product**: for a symmetric left-separating form
`g`, `2`-cancellative `R`, and an alternating bracket `bracket`, `IsLeviCivitaProduct` holds iff
`commBracket conn = bracket` and left multiplications of `conn` are `g`-skew. -/
theorem isLeviCivitaProduct_iff_commBracket_and_skew {bracket : G →ₗ[R] G →ₗ[R] G}
    (hself : ∀ u : G, bracket u u = 0) {g : LinearMap.BilinForm R G} (hg : g.IsSymm)
    (hgsep : g.SeparatingLeft) (h2 : Function.Injective (fun r : R ↦ 2 • r))
    (conn : G →ₗ[R] G →ₗ[R] G) :
    IsLeviCivitaProduct bracket g conn ↔
      commBracket conn = bracket ∧ ∀ u v w : G, g (conn u v) w + g v (conn u w) = 0 := by
  refine ⟨fun hlc ↦ ⟨?_, ?_⟩, fun ⟨htors, hskew⟩ ↦
    isLeviCivitaProduct_of_commBracket_and_skew hg htors hskew⟩
  · ext u v
    refine sub_eq_zero.mp (hgsep (commBracket conn u v - bracket u v) fun w ↦ ?_)
    apply h2; dsimp only
    rw [smul_zero, map_sub, LinearMap.sub_apply, commBracket_apply, map_sub, LinearMap.sub_apply,
      smul_sub, smul_sub, hlc u v w, hlc v u w]
    simp only [koszulForm_apply, bracket_skew_of_self hself u v, map_neg, LinearMap.neg_apply,
      two_nsmul]; abel
  · intro u v w
    apply h2; dsimp only
    rw [smul_zero, smul_add, hg.eq v (conn u w), hlc u v w, hlc u w v]
    simp only [koszulForm_apply]
    have h1 : g (bracket w u) v = -g (bracket u w) v := by
      rw [bracket_skew_of_self hself u w, map_neg, LinearMap.neg_apply]
    have h2' : g (bracket w v) u = -g (bracket v w) u := by
      rw [bracket_skew_of_self hself v w, map_neg, LinearMap.neg_apply]
    have h3 : g (bracket v u) w = -g (bracket u v) w := by
      rw [bracket_skew_of_self hself u v, map_neg, LinearMap.neg_apply]
    rw [h1, h2', h3]; abel

/-- Uniqueness of the Levi-Civita product under `2`-cancellativity and left-separation of `g`. -/
theorem IsLeviCivitaProduct.eq_of_separatingLeft {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} (hgsep : g.SeparatingLeft)
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) {conn₁ conn₂ : G →ₗ[R] G →ₗ[R] G}
    (h₁ : IsLeviCivitaProduct bracket g conn₁) (h₂ : IsLeviCivitaProduct bracket g conn₂) :
    conn₁ = conn₂ := by
  ext u v
  refine sub_eq_zero.mp (hgsep (conn₁ u v - conn₂ u v) fun w ↦ ?_)
  apply h2; dsimp only
  rw [smul_zero, map_sub, LinearMap.sub_apply, smul_sub, h₁ u v w, h₂ u v w, sub_self]

/-- The Koszul linear functional `w ↦ koszulForm bracket g u v w` valued in `Module.Dual R G`. -/
def koszulDual : G →ₗ[R] G →ₗ[R] Module.Dual R G where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ koszulForm bracket g u v w
          map_add' := fun _ _ ↦ by
            simp only [koszulForm_apply, map_add, LinearMap.add_apply]; abel
          map_smul' := fun _ _ ↦ by
            simp only [koszulForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, koszulForm_apply,
          map_add]; abel
      map_smul' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, koszulForm_apply,
          map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, koszulForm_apply,
      map_add]; abel
  map_smul' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, koszulForm_apply,
      map_smul, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem koszulDual_apply (u v w : G) :
    koszulDual bracket g u v w =
      g (bracket u v) w + g (bracket w u) v + g (bracket w v) u := rfl

/-- Explicit Levi-Civita product from `[Invertible (2 : R)]` and
`flatEquiv : G ≃ₗ[R] Module.Dual R G`. -/
def leviCivitaProduct [Invertible (2 : R)] (flatEquiv : G ≃ₗ[R] Module.Dual R G) :
    G →ₗ[R] G →ₗ[R] G :=
  ⅟(2 : R) • (koszulDual bracket g).compr₂ flatEquiv.symm.toLinearMap

/-- Definitional unfolding of `LinearMap.leviCivitaProduct`. -/
theorem leviCivitaProduct_def [Invertible (2 : R)] (flatEquiv : G ≃ₗ[R] Module.Dual R G) :
    leviCivitaProduct bracket g flatEquiv =
      ⅟(2 : R) • (koszulDual bracket g).compr₂ flatEquiv.symm.toLinearMap := rfl

@[simp, grind =] theorem leviCivitaProduct_apply [Invertible (2 : R)]
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (u v : G) :
    leviCivitaProduct bracket g flatEquiv u v =
      ⅟(2 : R) • flatEquiv.symm (koszulDual bracket g u v) := rfl

/-- When `flatEquiv` represents `g` (`∀ x y, flatEquiv x y = g x y`), `leviCivitaProduct`
satisfies Koszul's identity `IsLeviCivitaProduct bracket g`. -/
theorem isLeviCivitaProduct_leviCivitaProduct [Invertible (2 : R)]
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y) :
    IsLeviCivitaProduct bracket g (leviCivitaProduct bracket g flatEquiv) := by
  intro u v w
  rw [leviCivitaProduct_apply, map_smul, LinearMap.smul_apply, two_nsmul, ← two_smul R,
    smul_smul, mul_invOf_self, one_smul, ← hflat, flatEquiv.apply_symm_apply, koszulDual_apply,
    koszulForm_apply]

/-- A *flat pseudo-Riemannian Lie algebra* is a pseudo-Riemannian Lie algebra `(bracket, g)` with
a left-symmetric Levi-Civita product `conn`. -/
def IsFlatPseudoRiemannianLieAlgebra (conn : G →ₗ[R] G →ₗ[R] G) : Prop :=
  IsPseudoRiemannianLieAlgebra bracket g ∧
    IsLeviCivitaProduct bracket g conn ∧ IsLeftSymmetric conn

/-- Definitional unfolding of `LinearMap.IsFlatPseudoRiemannianLieAlgebra`. -/
theorem isFlatPseudoRiemannianLieAlgebra_def (conn : G →ₗ[R] G →ₗ[R] G) :
    IsFlatPseudoRiemannianLieAlgebra bracket g conn =
      (IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        IsLeftSymmetric conn) := rfl

/-- Equivalence unfolding of `LinearMap.IsFlatPseudoRiemannianLieAlgebra`. -/
theorem isFlatPseudoRiemannianLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {g : LinearMap.BilinForm R G} {conn : G →ₗ[R] G →ₗ[R] G} :
    IsFlatPseudoRiemannianLieAlgebra bracket g conn ↔
      IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        IsLeftSymmetric conn := Iff.rfl

/-- Flatness of a pseudo-Riemannian Lie algebra is equivalent to vanishing of the algebraic
curvature `algCurvature conn` of its Levi-Civita product. -/
theorem isFlatPseudoRiemannianLieAlgebra_iff_algCurvature_eq_zero
    (conn : G →ₗ[R] G →ₗ[R] G) :
    IsFlatPseudoRiemannianLieAlgebra bracket g conn ↔
      IsPseudoRiemannianLieAlgebra bracket g ∧ IsLeviCivitaProduct bracket g conn ∧
        ∀ u v : G, algCurvature conn u v = 0 := by
  rw [isFlatPseudoRiemannianLieAlgebra_iff, isLeftSymmetric_iff_algCurvature_eq_zero]
end PseudoRiemannian

section PseudoRiemannianFiniteDim
variable {K G : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup G] [Module K G]
  [FiniteDimensional K G]

private lemma nsmul_two_injective_of_invertible {R : Type*} [CommRing R] [Invertible (2 : R)] :
    Function.Injective (fun r : R ↦ 2 • r) := fun a b h ↦ by
  have h1 : (2 : R) * a = (2 : R) * b := by simpa [two_nsmul, two_mul] using h
  simpa [← mul_assoc] using congrArg (⅟(2 : R) * ·) h1

/-- Over a finite-dimensional vector space over a field of characteristic `≠ 2`, every
nondegenerate bilinear form `g` and bracket `bracket` admit a unique Levi-Civita product. -/
theorem existsUnique_isLeviCivitaProduct (bracket : G →ₗ[K] G →ₗ[K] G)
    {g : LinearMap.BilinForm K G} (hg : g.Nondegenerate) :
    ∃! conn : G →ₗ[K] G →ₗ[K] G, IsLeviCivitaProduct bracket g conn := by
  refine ⟨leviCivitaProduct bracket g (g.toDual hg),
    isLeviCivitaProduct_leviCivitaProduct bracket g (g.toDual hg) (fun _ _ ↦ rfl), ?_⟩
  intro conn hconn
  exact hconn.eq_of_separatingLeft hg.1 nsmul_two_injective_of_invertible
    (isLeviCivitaProduct_leviCivitaProduct bracket g (g.toDual hg) (fun _ _ ↦ rfl))
end PseudoRiemannianFiniteDim

/-! ### 3. Symplectic Lie Algebras, Chu's Theorem, and Symplectic Left-Symmetric Algebras -/

section SymplecticLieAndChu
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (bracket : G →ₗ[R] G →ₗ[R] G) (ω : LinearMap.BilinForm R G)

/-- A bilinear form `ω` satisfies the *symplectic $2$-cocycle* condition for `bracket` if
`ω [u, v] w + ω [v, w] u + ω [w, u] v = 0` for all `u, v, w : G`. -/
def IsSymplecticCocycle : Prop :=
  ∀ u v w : G, cyclicSum (fun x y z ↦ ω (bracket x y) z) u v w = 0

/-- Definitional unfolding of `LinearMap.IsSymplecticCocycle`. -/
theorem isSymplecticCocycle_def :
    IsSymplecticCocycle bracket ω =
      ∀ u v w : G, cyclicSum (fun x y z ↦ ω (bracket x y) z) u v w = 0 := rfl

@[simp, grind =] theorem isSymplecticCocycle_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} :
    IsSymplecticCocycle bracket ω ↔
      ∀ u v w : G, ω (bracket u v) w + ω (bracket v w) u + ω (bracket w u) v = 0 := Iff.rfl

/-- A *symplectic Lie algebra* consists of a Lie bracket `bracket` and a nondegenerate alternating
$2$-cocycle `ω`. -/
def IsSymplecticLieAlgebra : Prop :=
  IsLieBracket bracket ∧ ω.IsAlt ∧ ω.Nondegenerate ∧ IsSymplecticCocycle bracket ω

/-- Definitional unfolding of `LinearMap.IsSymplecticLieAlgebra`. -/
theorem isSymplecticLieAlgebra_def :
    IsSymplecticLieAlgebra bracket ω =
      (IsLieBracket bracket ∧ ω.IsAlt ∧ ω.Nondegenerate ∧
        IsSymplecticCocycle bracket ω) := rfl

/-- Equivalence unfolding of `LinearMap.IsSymplecticLieAlgebra`. -/
theorem isSymplecticLieAlgebra_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} :
    IsSymplecticLieAlgebra bracket ω ↔
      IsLieBracket bracket ∧ ω.IsAlt ∧ ω.Nondegenerate ∧
        IsSymplecticCocycle bracket ω := Iff.rfl

/-- An `R`-bilinear product `mul` is a *Chu product* for `(bracket, ω)` if
`ω (mul u v) w = -ω v (bracket u w)` for all `u, v, w : G`. -/
def IsChuProduct (mul : G →ₗ[R] G →ₗ[R] G) : Prop :=
  ∀ u v w : G, ω (mul u v) w = -ω v (bracket u w)

/-- Definitional unfolding of `LinearMap.IsChuProduct`. -/
theorem isChuProduct_def (mul : G →ₗ[R] G →ₗ[R] G) :
    IsChuProduct bracket ω mul = ∀ u v w : G, ω (mul u v) w = -ω v (bracket u w) := rfl

@[simp, grind =] theorem isChuProduct_iff {bracket : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} {mul : G →ₗ[R] G →ₗ[R] G} :
    IsChuProduct bracket ω mul ↔ ∀ u v w : G, ω (mul u v) w = -ω v (bracket u w) := Iff.rfl

variable {bracket ω}

/-- Uniqueness of the Chu product when `ω` is left-separating. -/
theorem IsChuProduct.eq_of_separatingLeft (hωsep : ω.SeparatingLeft)
    {mul₁ mul₂ : G →ₗ[R] G →ₗ[R] G} (h₁ : IsChuProduct bracket ω mul₁)
    (h₂ : IsChuProduct bracket ω mul₂) : mul₁ = mul₂ := by
  ext u v
  refine sub_eq_zero.mp (hωsep (mul₁ u v - mul₂ u v) fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, h₁ u v w, h₂ u v w, sub_self]

/-- **Chu's theorem (part 1 — Lie-admissibility)**: for an alternating bracket and an alternating
left-separating $2$-cocycle `ω`, any Chu product satisfies `commBracket mul = bracket`. -/
theorem IsChuProduct.commBracket_eq (hself : ∀ u : G, bracket u u = 0) (hωa : ω.IsAlt)
    (hωsep : ω.SeparatingLeft) (hωc : IsSymplecticCocycle bracket ω)
    {mul : G →ₗ[R] G →ₗ[R] G} (hchu : IsChuProduct bracket ω mul) :
    commBracket mul = bracket := by
  ext u v
  refine sub_eq_zero.mp (hωsep (commBracket mul u v - bracket u v) fun w ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, commBracket_apply]
  rw [hchu u v w, hchu v u w]
  have h1 : -ω v (bracket u w) = ω (bracket u w) v := hωa.neg_eq v (bracket u w)
  have h2 : ω u (bracket v w) = -ω (bracket v w) u := (hωa.neg_eq (bracket v w) u).symm
  have h3 : ω (bracket u w) v = -ω (bracket w u) v := by
    rw [bracket_skew_of_self hself w u, map_neg, LinearMap.neg_apply]
  rw [h1, sub_neg_eq_add, h2, h3]
  have hsum :
      -ω (bracket w u) v + -ω (bracket v w) u - ω (bracket u v) w =
        -(ω (bracket u v) w + ω (bracket v w) u + ω (bracket w u) v) := by abel
  rw [hsum, isSymplecticCocycle_iff.mp hωc u v w, neg_zero]

/-- **Chu's theorem (part 2 — left-symmetry)**: for a Lie bracket `bracket` and an alternating
left-separating $2$-cocycle `ω`, any Chu product `mul` is left-symmetric. -/
theorem IsChuProduct.isLeftSymmetric (hlie : IsLieBracket bracket) (hωa : ω.IsAlt)
    (hωsep : ω.SeparatingLeft) (hωc : IsSymplecticCocycle bracket ω)
    {mul : G →ₗ[R] G →ₗ[R] G} (hchu : IsChuProduct bracket ω mul) :
    IsLeftSymmetric mul := by
  have hcomm : commBracket mul = bracket := hchu.commBracket_eq hlie.1 hωa hωsep hωc
  rw [isLeftSymmetric_iff_algCurvature_eq_zero]
  intro u v; ext w
  refine hωsep (algCurvature mul u v w) fun z ↦ ?_
  have hcurv :
      algCurvature mul u v w = mul u (mul v w) - mul v (mul u w) - mul (bracket u v) w := by
    rw [algCurvature_apply, ← hcomm, commBracket_apply]
  rw [hcurv, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    hchu u (mul v w) z, hchu v w (bracket u z), hchu v (mul u w) z, hchu u w (bracket v z),
    hchu (bracket u v) w z]
  have hjac :
      bracket u (bracket v z) - bracket v (bracket u z) - bracket (bracket u v) z = 0 := by
    have hj := (isLieBracket_iff.mp hlie).2 u v z
    rw [hlie.skew u z, hlie.skew (bracket u v) z, map_neg] at hj; rw [← hj]; abel
  have hlin :
      ω w (bracket u (bracket v z)) - ω w (bracket v (bracket u z)) -
          ω w (bracket (bracket u v) z) =
        ω w (bracket u (bracket v z) - bracket v (bracket u z) - bracket (bracket u v) z) := by
    simp only [map_sub]
  have hzero :
      - -ω w (bracket v (bracket u z)) - - -ω w (bracket u (bracket v z)) -
          -ω w (bracket (bracket u v) z) =
        -(ω w (bracket u (bracket v z)) - ω w (bracket v (bracket u z)) -
          ω w (bracket (bracket u v) z)) := by abel
  rw [hzero, hlin, hjac, map_zero, neg_zero]

/-- **Coadjoint intertwining for Chu's product**: when `ω` is alternating and `mul` is a Chu
product, `ω (bracket u v) w = -ω v (mul u w)`. -/
theorem IsChuProduct.apply_bracket_eq_neg_apply_mul (hωa : ω.IsAlt)
    {mul : G →ₗ[R] G →ₗ[R] G} (hchu : IsChuProduct bracket ω mul) (u v w : G) :
    ω (bracket u v) w = -ω v (mul u w) := by
  calc
    ω (bracket u v) w = -ω w (bracket u v) := (hωa.neg_eq w (bracket u v)).symm
    _ = ω (mul u w) v := (hchu u w v).symm
    _ = -ω v (mul u w) := (hωa.neg_eq v (mul u w)).symm

/-- Operator form of coadjoint intertwining for Chu's product:
`ω ∘ₗ bracket u = dualLieRepr mul u ∘ₗ ω` as maps `G →ₗ[R] Module.Dual R G`. -/
theorem IsChuProduct.coadjoint_intertwine (hωa : ω.IsAlt) {mul : G →ₗ[R] G →ₗ[R] G}
    (hchu : IsChuProduct bracket ω mul) (u : G) :
    (ω : G →ₗ[R] Module.Dual R G) ∘ₗ bracket u =
      dualLieRepr mul u ∘ₗ (ω : G →ₗ[R] Module.Dual R G) := by
  ext v w
  simp only [LinearMap.comp_apply, dualLieRepr_apply_apply]
  exact hchu.apply_bracket_eq_neg_apply_mul hωa u v w

variable (bracket ω)

/-- The Chu dual functional `w ↦ -ω v (bracket u w)` valued in `Module.Dual R G`. -/
def chuDual : G →ₗ[R] G →ₗ[R] Module.Dual R G where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ -ω v (bracket u w)
          map_add' := fun _ _ ↦ by simp only [map_add, neg_add]
          map_smul' := fun _ _ ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_neg] }
      map_add' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]
      map_smul' := fun _ _ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          smul_eq_mul, RingHom.id_apply, mul_neg] }
  map_add' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]
  map_smul' _ _ := by
    ext v w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      smul_eq_mul, RingHom.id_apply, mul_neg]

@[simp, grind =] theorem chuDual_apply (u v w : G) :
    chuDual bracket ω u v w = -ω v (bracket u w) := rfl

/-- Explicit Chu product from a flat isomorphism `flatEquiv : G ≃ₗ[R] Module.Dual R G`. -/
def chuProduct (flatEquiv : G ≃ₗ[R] Module.Dual R G) : G →ₗ[R] G →ₗ[R] G :=
  (chuDual bracket ω).compr₂ flatEquiv.symm.toLinearMap

/-- Definitional unfolding of `LinearMap.chuProduct`. -/
theorem chuProduct_def (flatEquiv : G ≃ₗ[R] Module.Dual R G) :
    chuProduct bracket ω flatEquiv =
      (chuDual bracket ω).compr₂ flatEquiv.symm.toLinearMap := rfl

@[simp, grind =] theorem chuProduct_apply (flatEquiv : G ≃ₗ[R] Module.Dual R G) (u v : G) :
    chuProduct bracket ω flatEquiv u v = flatEquiv.symm (chuDual bracket ω u v) := rfl

/-- When `flatEquiv` represents `ω`, `chuProduct` satisfies `IsChuProduct bracket ω`. -/
theorem isChuProduct_chuProduct (flatEquiv : G ≃ₗ[R] Module.Dual R G)
    (hflat : ∀ x y : G, flatEquiv x y = ω x y) :
    IsChuProduct bracket ω (chuProduct bracket ω flatEquiv) := by
  intro u v w
  rw [chuProduct_apply, ← hflat, flatEquiv.apply_symm_apply, chuDual_apply]

/-- A bilinear form `B` is *invariant* for `mul` if `B (mul u v) w + B v (mul u w) = 0`. -/
def IsInvariantBilinForm (mul : G →ₗ[R] G →ₗ[R] G) (B : LinearMap.BilinForm R G) : Prop :=
  ∀ u v w : G, B (mul u v) w + B v (mul u w) = 0

/-- Definitional unfolding of `LinearMap.IsInvariantBilinForm`. -/
theorem isInvariantBilinForm_def (mul : G →ₗ[R] G →ₗ[R] G) (B : LinearMap.BilinForm R G) :
    IsInvariantBilinForm mul B = ∀ u v w : G, B (mul u v) w + B v (mul u w) = 0 := rfl

@[simp, grind =] theorem isInvariantBilinForm_iff {mul : G →ₗ[R] G →ₗ[R] G}
    {B : LinearMap.BilinForm R G} :
    IsInvariantBilinForm mul B ↔ ∀ u v w : G, B (mul u v) w + B v (mul u w) = 0 := Iff.rfl

/-- A *symplectic left-symmetric algebra* is a left-symmetric product `mul` with a nondegenerate
alternating invariant bilinear form `ω`. -/
def IsSymplecticLeftSymmetric (mul : G →ₗ[R] G →ₗ[R] G)
    (ω : LinearMap.BilinForm R G) : Prop :=
  IsLeftSymmetric mul ∧ ω.IsAlt ∧ ω.Nondegenerate ∧ IsInvariantBilinForm mul ω

/-- Definitional unfolding of `LinearMap.IsSymplecticLeftSymmetric`. -/
theorem isSymplecticLeftSymmetric_def (mul : G →ₗ[R] G →ₗ[R] G)
    (ω : LinearMap.BilinForm R G) :
    IsSymplecticLeftSymmetric mul ω =
      (IsLeftSymmetric mul ∧ ω.IsAlt ∧ ω.Nondegenerate ∧ IsInvariantBilinForm mul ω) := rfl

/-- Equivalence unfolding of `LinearMap.IsSymplecticLeftSymmetric`. -/
theorem isSymplecticLeftSymmetric_iff {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} :
    IsSymplecticLeftSymmetric mul ω ↔
      IsLeftSymmetric mul ∧ ω.IsAlt ∧ ω.Nondegenerate ∧
        IsInvariantBilinForm mul ω := Iff.rfl

/-- Every symplectic left-symmetric algebra `(mul, ω)` induces a symplectic Lie algebra on its
commutator bracket `commBracket mul`. -/
theorem IsSymplecticLeftSymmetric.isSymplecticLieAlgebra {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω) :
    IsSymplecticLieAlgebra (commBracket mul) ω := by
  refine ⟨h.1.isLieAdmissible.isLieBracket_commBracket, h.2.1, h.2.2.1, ?_⟩
  intro u v w
  simp only [cyclicSum_apply, commBracket_apply, map_sub, LinearMap.sub_apply]
  have h1 : ω (mul u v) w + ω v (mul u w) = 0 := h.2.2.2 u v w
  have h2 : ω (mul v w) u + ω w (mul v u) = 0 := h.2.2.2 v w u
  have h3 : ω (mul w u) v + ω u (mul w v) = 0 := h.2.2.2 w u v
  have hs1 : ω (mul u w) v = -ω v (mul u w) := (h.2.1.neg_eq v (mul u w)).symm
  have hs2 : ω (mul v u) w = -ω w (mul v u) := (h.2.1.neg_eq w (mul v u)).symm
  have hs3 : ω (mul w v) u = -ω u (mul w v) := (h.2.1.neg_eq u (mul w v)).symm
  rw [hs1, hs2, hs3]
  have hrearr :
      ω (mul u v) w - -ω w (mul v u) + (ω (mul v w) u - -ω u (mul w v)) +
          (ω (mul w u) v - -ω v (mul u w)) =
        (ω (mul u v) w + ω v (mul u w)) + (ω (mul v w) u + ω w (mul v u)) +
          (ω (mul w u) v + ω u (mul w v)) := by abel
  rw [hrearr, h1, h2, h3, add_zero, add_zero]

/-- Exact discrepancy between `mul` and the Chu relation of `(commBracket mul, ω)` in a symplectic
left-symmetric algebra: `ω (mul u v) w + ω v (commBracket mul u w) = -ω v (mul w u)`. -/
theorem IsSymplecticLeftSymmetric.apply_mul_add_apply_commBracket {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω) (u v w : G) :
    ω (mul u v) w + ω v (commBracket mul u w) = -ω v (mul w u) := by
  have hinv := h.2.2.2 u v w
  rw [commBracket_apply, map_sub, eq_neg_of_add_eq_zero_left hinv]; abel

/-- In a symplectic left-symmetric algebra `(mul, ω)`, `mul` itself satisfies the Chu identity for
`(commBracket mul, ω)` if and only if `mul = 0`. -/
theorem IsSymplecticLeftSymmetric.isChuProduct {mul : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω) :
    IsChuProduct (commBracket mul) ω mul ↔ mul = 0 := by
  refine ⟨fun hchu ↦ ?_, fun h0 ↦ ?_⟩
  · ext w u
    refine h.2.2.1.2 (mul w u) fun v ↦ ?_
    have h1 := h.apply_mul_add_apply_commBracket u v w
    rw [hchu u v w, neg_add_cancel] at h1
    exact neg_eq_zero.mp h1.symm
  · subst h0; intro u v w; simp [commBracket_apply]

/-- Difference identity between `mul` and any Chu product `a` of `(commBracket mul, ω)`. -/
theorem IsSymplecticLeftSymmetric.apply_sub_chuProduct {mul a : G →ₗ[R] G →ₗ[R] G}
    {ω : LinearMap.BilinForm R G} (h : IsSymplecticLeftSymmetric mul ω)
    (ha : IsChuProduct (commBracket mul) ω a) (u v w : G) :
    ω (mul u v - a u v) w = -ω v (mul w u) := by
  rw [map_sub, LinearMap.sub_apply, ha u v w, sub_neg_eq_add]
  exact h.apply_mul_add_apply_commBracket u v w
end SymplecticLieAndChu

section SymplecticFiniteDim
variable {K G : Type*} [Field K] [AddCommGroup G] [Module K G] [FiniteDimensional K G]

/-- Over a finite-dimensional vector space, every nondegenerate bilinear form `ω` and bracket
`bracket` admit a unique Chu product `mul` (`ω (mul u v) w = -ω v (bracket u w)`). -/
theorem existsUnique_isChuProduct (bracket : G →ₗ[K] G →ₗ[K] G)
    {ω : LinearMap.BilinForm K G} (hω : ω.Nondegenerate) :
    ∃! mul : G →ₗ[K] G →ₗ[K] G, IsChuProduct bracket ω mul := by
  refine ⟨chuProduct bracket ω (ω.toDual hω),
    isChuProduct_chuProduct bracket ω (ω.toDual hω) (fun _ _ ↦ rfl), ?_⟩
  intro mul hmul
  exact hmul.eq_of_separatingLeft hω.1
    (isChuProduct_chuProduct bracket ω (ω.toDual hω) (fun _ _ ↦ rfl))
end SymplecticFiniteDim

/-! ### 4. Bridges to Mathlib `LieAlgebra` -/

/-- The Lie bracket `LieAlgebra.lieBracket R L` of any Mathlib `LieAlgebra R L` satisfies
`LinearMap.IsLieBracket`. -/
theorem _root_.LieAlgebra.isLieBracket_lieBracket (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsLieBracket (LieAlgebra.lieBracket R L) :=
  ⟨LieAlgebra.lieBracket_self R L, fun u v w ↦ LieAlgebra.lieBracket_jacobi R L u v w⟩

section LieAlgebraBridges
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bridge between `LinearMap.IsSymplecticCocycle (LieAlgebra.lieBracket R L) ω` and
`LinearMap.BilinForm.IsLieTwoCocycle ω`. -/
theorem isSymplecticCocycle_lieBracket_iff (ω : LinearMap.BilinForm R L) :
    IsSymplecticCocycle (LieAlgebra.lieBracket R L) ω ↔ ω.IsLieTwoCocycle := by
  simp only [isSymplecticCocycle_iff, LinearMap.BilinForm.isLieTwoCocycle_iff,
    LieAlgebra.lieBracket_apply]

/-- Bridge for `IsSymplecticLieAlgebra` on a Mathlib `LieAlgebra R L`. -/
theorem isSymplecticLieAlgebra_lieBracket_iff (ω : LinearMap.BilinForm R L) :
    IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle := by
  simp only [isSymplecticLieAlgebra_iff, isSymplecticCocycle_lieBracket_iff,
    LieAlgebra.isLieBracket_lieBracket, true_and]

/-- Bridge for `IsPseudoRiemannianLieAlgebra` on a Mathlib `LieAlgebra R L`. -/
theorem isPseudoRiemannianLieAlgebra_lieBracket_iff (g : LinearMap.BilinForm R L) :
    IsPseudoRiemannianLieAlgebra (LieAlgebra.lieBracket R L) g ↔
      g.IsSymm ∧ g.Nondegenerate := by
  simp only [isPseudoRiemannianLieAlgebra_iff, LieAlgebra.isLieBracket_lieBracket, true_and]

/-- Bridge connecting `IsLeviCivitaProduct` on `LieAlgebra.lieBracket R L` with
`LinearMap.BilinForm.two_nsmul_apply_leftMul_eq_koszul`. -/
theorem isLeviCivitaProduct_lieBracket_of_sub_eq_lie {g : LinearMap.BilinForm R L} (hg : g.IsSymm)
    {conn : L →ₗ[R] L →ₗ[R] L} (hlie : ∀ x y : L, conn x y - conn y x = ⁅x, y⁆)
    (hskew : ∀ x y z : L, g (conn x y) z + g y (conn x z) = 0) :
    IsLeviCivitaProduct (LieAlgebra.lieBracket R L) g conn :=
  fun x y z ↦ LinearMap.BilinForm.two_nsmul_apply_leftMul_eq_koszul hg hlie hskew x y z
end LieAlgebraBridges

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Standard complex endomorphism `(x, y) ↦ (-y, x)` on `R × R`. -/
def stdComplexEnd : Module.End R (R × R) where
  toFun p := (-p.2, p.1)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem stdComplexEnd_apply (p : R × R) : stdComplexEnd R p = (-p.2, p.1) := rfl

/-- Standard para-complex involution `(x, y) ↦ (x, -y)` on `R × R`. -/
def stdParaComplexEnd : Module.End R (R × R) where
  toFun p := (p.1, -p.2)
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

@[simp, grind =]
theorem stdParaComplexEnd_apply (p : R × R) : stdParaComplexEnd R p = (p.1, -p.2) := rfl

/-- Standard hyperbolic symmetric form `(x, y), (z, w) ↦ x * w + y * z` on `R × R`. -/
def stdHyperbolicForm : LinearMap.BilinForm R (R × R) where
  toFun p :=
    { toFun := fun q ↦ p.1 * q.2 + p.2 * q.1
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem stdHyperbolicForm_apply (p q : R × R) :
    stdHyperbolicForm R p q = p.1 * q.2 + p.2 * q.1 := rfl

/-- Standard symplectic alternating nondegenerate form `(x, y), (z, w) ↦ x * w - y * z` on
`R × R`. -/
def stdSymplecticForm : LinearMap.BilinForm R (R × R) where
  toFun p :=
    { toFun := fun q ↦ p.1 * q.2 - p.2 * q.1
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem stdSymplecticForm_apply (p q : R × R) :
    stdSymplecticForm R p q = p.1 * q.2 - p.2 * q.1 := rfl

/-- Nonzero abelian symplectic LSA product `(x, y) · (z, w) = (y * w, 0)` on `R × R`. -/
def stdAbelianSympLSAMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun p :=
    { toFun := fun q ↦ (p.2 * q.2, 0)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc]

@[simp, grind =] theorem stdAbelianSympLSAMul_apply (p q : R × R) :
    stdAbelianSympLSAMul R p q = (p.2 * q.2, 0) := rfl

/-- `stdHyperbolicForm R` is symmetric. -/
theorem isSymm_stdHyperbolicForm : (stdHyperbolicForm R).IsSymm :=
  ⟨fun _ _ ↦ by simp only [stdHyperbolicForm_apply]; ring⟩

/-- `stdHyperbolicForm R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_stdHyperbolicForm : (stdHyperbolicForm R).Nondegenerate :=
  ⟨fun p hp ↦ Prod.ext (by simpa using hp (0, 1)) (by simpa using hp (1, 0)),
   fun q hq ↦ Prod.ext (by simpa using hq (0, 1)) (by simpa using hq (1, 0))⟩

/-- `stdSymplecticForm R` is alternating. -/
theorem isAlt_stdSymplecticForm : (stdSymplecticForm R).IsAlt :=
  fun _ ↦ by simp only [stdSymplecticForm_apply]; ring

/-- `stdSymplecticForm R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_stdSymplecticForm : (stdSymplecticForm R).Nondegenerate :=
  ⟨fun p hp ↦ Prod.ext (by simpa using hp (0, 1)) (neg_eq_zero.mp (by simpa using hp (1, 0))),
   fun q hq ↦ Prod.ext (neg_eq_zero.mp (by simpa using hq (0, 1))) (by simpa using hq (1, 0))⟩

/-- Positive and negative `[Nontrivial]` witnesses for complex, para-complex, and complex-product
structures on `(R × R, 0)`. -/
theorem stdComplexProductWitness [Nontrivial R] :
    IsAbelianComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdComplexEnd R) ∧
      IsAbelianParaComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdParaComplexEnd R) ∧
      IsComplexProductLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdComplexEnd R) (stdParaComplexEnd R) ∧
      ¬ IsComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 ∧
      ¬ IsParaComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 := by
  have hJ2 : stdComplexEnd R ∘ₗ stdComplexEnd R = -LinearMap.id :=
    LinearMap.ext fun p ↦ by ext <;> simp
  have hK2 : stdParaComplexEnd R ∘ₗ stdParaComplexEnd R = LinearMap.id :=
    LinearMap.ext fun p ↦ by ext <;> simp
  have hKJ :
      stdParaComplexEnd R ∘ₗ stdComplexEnd R = -(stdComplexEnd R ∘ₗ stdParaComplexEnd R) :=
    LinearMap.ext fun p ↦ by ext <;> simp
  have hJ : IsAbelianComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
      (stdComplexEnd R) := isComplexLieStructure_of_abelian hJ2 (fun _ _ ↦ rfl)
  have hK : IsAbelianParaComplexLieStructure (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
      (stdParaComplexEnd R) :=
    isParaComplexLieStructure_of_abelian hK2
      ⟨(eigenspaceEquivOfAnticomm hJ2 hKJ).symm⟩ (fun _ _ ↦ by simp)
  refine ⟨hJ, hK, ⟨hJ.1, hK.1, hKJ⟩, ?_, ?_⟩
  · intro h
    have h0 := congrArg Prod.fst (LinearMap.congr_fun h.1 (1, 0))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.id_apply,
      Prod.fst_zero, Prod.fst_neg] at h0
    exact one_ne_zero (neg_eq_zero.mp h0.symm)
  · intro h
    have h0 := congrArg Prod.fst (LinearMap.congr_fun h.1 (1, 0))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.id_apply, Prod.fst_zero] at h0
    exact zero_ne_one h0

/-- Positive and negative `[Nontrivial]` witnesses for `IsLieBracket`,
`IsPseudoRiemannianLieAlgebra`, `IsLeviCivitaProduct`, and `IsFlatPseudoRiemannianLieAlgebra`. -/
theorem stdPseudoRiemannianWitness [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    IsFlatPseudoRiemannianLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdHyperbolicForm R) 0 ∧
      ¬ IsPseudoRiemannianLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 ∧
      ¬ IsLieBracket (nonAssocLeftSymmMul R) ∧
      ¬ IsLeviCivitaProduct (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdHyperbolicForm R) (nonAssocLeftSymmMul R) := by
  refine ⟨⟨⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, isSymm_stdHyperbolicForm R,
      nondegenerate_stdHyperbolicForm R⟩, fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩,
    fun h ↦ LinearMap.BilinForm.not_nondegenerate_zero R (R × R) h.2.2, ?_, ?_⟩
  · intro h
    have hself := congrArg Prod.snd (h.1 (1, 1))
    simp only [nonAssocLeftSymmMul_apply, mul_one, Prod.snd_zero] at hself
    exact one_ne_zero hself
  · intro h
    have hlc := h (1, 0) (0, 1) (1, 0)
    simp only [nonAssocLeftSymmMul_apply, stdHyperbolicForm_apply, LinearMap.zero_apply,
      koszulForm_apply, mul_one, mul_zero, add_zero, zero_add] at hlc
    exact h2 (by simpa [two_nsmul, two_mul] using hlc)

/-- Positive and negative `[Nontrivial]` witnesses for `IsSymplecticLeftSymmetric`,
`IsSymplecticLieAlgebra`, `IsSymplecticCocycle`, `IsChuProduct`, and `IsInvariantBilinForm`. -/
theorem stdSymplecticLeftSymmetricWitness [Nontrivial R] :
    stdAbelianSympLSAMul R ≠ 0 ∧
      IsSymplecticLeftSymmetric (stdAbelianSympLSAMul R) (stdSymplecticForm R) ∧
      IsSymplecticLieAlgebra (commBracket (stdAbelianSympLSAMul R)) (stdSymplecticForm R) ∧
      IsChuProduct (commBracket (stdAbelianSympLSAMul R)) (stdSymplecticForm R) 0 ∧
      ¬ IsChuProduct (commBracket (stdAbelianSympLSAMul R)) (stdSymplecticForm R)
        (stdAbelianSympLSAMul R) ∧
      ¬ IsSymplecticLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)) 0 ∧
      ¬ IsSymplecticLeftSymmetric (nonAssocLeftSymmMul R) (stdSymplecticForm R) := by
  have hne : stdAbelianSympLSAMul R ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (0, 1)) (0, 1))
    simp only [stdAbelianSympLSAMul_apply, mul_one, LinearMap.zero_apply, Prod.fst_zero] at h1
    exact one_ne_zero h1
  have hslsa : IsSymplecticLeftSymmetric (stdAbelianSympLSAMul R) (stdSymplecticForm R) := by
    refine ⟨fun u v w ↦ by ext <;> simp [mulAssociator_apply], isAlt_stdSymplecticForm R,
      nondegenerate_stdSymplecticForm R, fun u v w ↦ ?_⟩
    simp only [stdAbelianSympLSAMul_apply, stdSymplecticForm_apply]; ring
  have hcomm0 : commBracket (stdAbelianSympLSAMul R) = 0 :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by ext <;> simp [commBracket_apply, mul_comm]
  refine ⟨hne, hslsa, hslsa.isSymplecticLieAlgebra, fun u v w ↦ by simp [hcomm0],
    fun hchu ↦ hne (hslsa.isChuProduct.mp hchu),
    fun h ↦ LinearMap.BilinForm.not_nondegenerate_zero R (R × R) h.2.2.1, fun h ↦ ?_⟩
  have hinv := h.2.2.2 (1, 0) (1, 0) (0, 1)
  simp only [nonAssocLeftSymmMul_apply, stdSymplecticForm_apply, mul_zero, mul_one, sub_zero,
    zero_add] at hinv
  exact one_ne_zero hinv
end Witnesses

end LinearMap
