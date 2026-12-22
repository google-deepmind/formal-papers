module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.Normal

/-!
# The Bose--Mesner Algebra and Primitive Idempotent Bases

The Bose--Mesner algebra $\mathcal{A} = \mathrm{span}_{\mathbb{C}}\{A_i\}$ of an association
scheme, its faithful regular representation via intersection matrices $L_i$, and the existence,
Hermiticity, positivity, reality, and pointed uniqueness of primitive idempotent bases.

## Main declarations

* `IsAssociationScheme.boseMesnerSubmodule`, `boseMesnerSubalgebra`, `boseMesnerStarSubalgebra`,
  `boseMesnerBasis`, `finrank_boseMesnerSubmodule`, `boseMesnerSubalgebra_comm_iff`
* `AssociationScheme.intersectionMatrix`, `IsAssociationScheme.intersectionMatrix_i₀`,
  `intersectionMatrix_mul`, `intersectionAlgHom`, `injective_intersectionAlgHom`
* `IsAssociationScheme.IsPrimitiveIdempotentBasis`,
  `AssociationScheme.linearIndependent_of_orthogonal_idempotents`,
  `IsPrimitiveIdempotentBasis.toBasis`, `card_eq`, `isCommAssociationScheme`, `existsUnique_equiv`
* `IsCommAssociationScheme.exists_primitiveIdempotentBasis`, `exists_starAlgEquiv_pi`,
  `isHermitian_of_isIdempotentElem`, `posSemidef_of_isIdempotentElem`,
  `IsSymmAssociationScheme.isSymm_of_mem_boseMesnerSubmodule`,
  `im_apply_eq_zero_of_isIdempotentElem`
* `AssociationScheme.completeSchemeIdempotent`, `cycleFourSchemeIdempotent`,
  `isPrimitiveIdempotentBasis_completeSchemeIdempotent`,
  `isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent`,
  `exists_idempotent_nonreal_directedThreeCycleAdj`, `exists_not_isPrimitiveIdempotentBasis`
-/

@[expose] public section

open scoped Matrix ComplexOrder
open AssociationScheme

section BoseMesnerAlgebra
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}
namespace IsAssociationScheme

/-- The Bose--Mesner subspace $\mathcal{A} = \mathrm{span}_{\mathbb{C}}\{A_i \mid i \in I\}$. -/
def boseMesnerSubmodule (_hA : IsAssociationScheme i₀ A) : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ (Set.range A)

/-- Definitional unfolding of `IsAssociationScheme.boseMesnerSubmodule`. -/
lemma boseMesnerSubmodule_def (hA : IsAssociationScheme i₀ A) :
    hA.boseMesnerSubmodule = Submodule.span ℂ (Set.range A) := rfl

/-- Membership in `boseMesnerSubmodule` is a $\mathbb{C}$-linear combination of `A`. -/
@[simp, grind =] lemma mem_boseMesnerSubmodule_iff (hA : IsAssociationScheme i₀ A)
    {M : Matrix X X ℂ} : M ∈ hA.boseMesnerSubmodule ↔ ∃ c : I → ℂ, M = ∑ i, c i • A i := by
  rw [boseMesnerSubmodule_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ ↦ eq_comm

/-- Each adjacency matrix `A i` belongs to the Bose--Mesner subspace. -/
lemma apply_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) (i : I) :
    A i ∈ hA.boseMesnerSubmodule := Submodule.subset_span ⟨i, rfl⟩

/-- The identity matrix $I_X = A_{i_0}$ lies in the Bose--Mesner subspace. -/
lemma one_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) :
    (1 : Matrix X X ℂ) ∈ hA.boseMesnerSubmodule :=
  hA.apply_i₀ ▸ hA.apply_mem_boseMesnerSubmodule i₀

/-- The all-ones matrix $J_X = \sum_i A_i$ lies in the Bose--Mesner subspace. -/
lemma allOnes_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) :
    allOnes X ℂ ∈ hA.boseMesnerSubmodule :=
  hA.mem_boseMesnerSubmodule_iff.mpr ⟨fun _ ↦ 1, by simp [hA.sum_eq_allOnes]⟩

/-- The Bose--Mesner subspace is closed under matrix multiplication. -/
lemma mul_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) {M N : Matrix X X ℂ}
    (hM : M ∈ hA.boseMesnerSubmodule) (hN : N ∈ hA.boseMesnerSubmodule) :
    M * N ∈ hA.boseMesnerSubmodule := by
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hM
  obtain ⟨d, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hN
  rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hA.mul_eq_sum_intersectionNumber i j]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (hA.apply_mem_boseMesnerSubmodule k)))

/-- The Bose--Mesner subspace is closed under transpose. -/
lemma transpose_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hA.boseMesnerSubmodule) : Mᵀ ∈ hA.boseMesnerSubmodule := by
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hM; rw [Matrix.transpose_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [Matrix.transpose_smul, hA.transpose_eq i]
    exact Submodule.smul_mem _ _ (hA.apply_mem_boseMesnerSubmodule _)

/-- The Bose--Mesner subspace is closed under conjugate transpose. -/
lemma conjTranspose_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hA.boseMesnerSubmodule) : Mᴴ ∈ hA.boseMesnerSubmodule := by
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hM; rw [Matrix.conjTranspose_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [Matrix.conjTranspose_smul, hA.conjTranspose_eq i]
    exact Submodule.smul_mem _ _ (hA.apply_mem_boseMesnerSubmodule _)

/-- The Bose--Mesner subspace is closed under entrywise Hadamard multiplication. -/
lemma hadamard_mem_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) {M N : Matrix X X ℂ}
    (hM : M ∈ hA.boseMesnerSubmodule) (hN : N ∈ hA.boseMesnerSubmodule) :
    Matrix.hadamard M N ∈ hA.boseMesnerSubmodule := by
  classical
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hM
  obtain ⟨d, rfl⟩ := hA.mem_boseMesnerSubmodule_iff.mp hN
  refine hA.mem_boseMesnerSubmodule_iff.mpr ⟨fun i ↦ c i * d i, Matrix.ext fun x y ↦ ?_⟩
  obtain ⟨k, hk, _⟩ := hA.existsUnique_apply_eq_one x y
  have hz : ∀ m ≠ k, A m x y = 0 := fun m hm ↦
    apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes hk hm
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp),
    Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp),
    Finset.sum_eq_single k (fun m _ hm ↦ by simp [hz m hm]) (by simp), hk]; ring

/-- The Bose--Mesner unital $\mathbb{C}$-subalgebra in $\mathrm{Mat}_{X \times X}(\mathbb{C})$. -/
def boseMesnerSubalgebra (hA : IsAssociationScheme i₀ A) : Subalgebra ℂ (Matrix X X ℂ) where
  __ := hA.boseMesnerSubmodule
  one_mem' := hA.one_mem_boseMesnerSubmodule
  mul_mem' hM hN := hA.mul_mem_boseMesnerSubmodule hM hN
  algebraMap_mem' r := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      Submodule.smul_mem hA.boseMesnerSubmodule r hA.one_mem_boseMesnerSubmodule

/-- Definitional unfolding of `IsAssociationScheme.boseMesnerSubalgebra`. -/
lemma boseMesnerSubalgebra_def (hA : IsAssociationScheme i₀ A) :
    hA.boseMesnerSubalgebra.toSubmodule = hA.boseMesnerSubmodule := rfl

/-- Membership characterization for `IsAssociationScheme.boseMesnerSubalgebra`. -/
@[simp, grind =] lemma mem_boseMesnerSubalgebra_iff (hA : IsAssociationScheme i₀ A)
    {M : Matrix X X ℂ} : M ∈ hA.boseMesnerSubalgebra ↔ ∃ c : I → ℂ, M = ∑ i, c i • A i :=
  hA.mem_boseMesnerSubmodule_iff

/-- The Bose--Mesner unital $\mathbb{C}$-$*$-subalgebra of
$\mathrm{Mat}_{X \times X}(\mathbb{C})$. -/
def boseMesnerStarSubalgebra (hA : IsAssociationScheme i₀ A) :
    StarSubalgebra ℂ (Matrix X X ℂ) where
  __ := hA.boseMesnerSubalgebra
  star_mem' hM := hA.conjTranspose_mem_boseMesnerSubmodule hM

/-- Definitional unfolding of `IsAssociationScheme.boseMesnerStarSubalgebra`. -/
lemma boseMesnerStarSubalgebra_def (hA : IsAssociationScheme i₀ A) :
    hA.boseMesnerStarSubalgebra.toSubalgebra = hA.boseMesnerSubalgebra := rfl

/-- Membership characterization for `IsAssociationScheme.boseMesnerStarSubalgebra`. -/
@[simp, grind =] lemma mem_boseMesnerStarSubalgebra_iff (hA : IsAssociationScheme i₀ A)
    {M : Matrix X X ℂ} : M ∈ hA.boseMesnerStarSubalgebra ↔ ∃ c : I → ℂ, M = ∑ i, c i • A i :=
  hA.mem_boseMesnerSubmodule_iff

/-- The canonical $\mathbb{C}$-basis $(A_i)_{i \in I}$ of `boseMesnerSubmodule`. -/
noncomputable def boseMesnerBasis (hA : IsAssociationScheme i₀ A) :
    Module.Basis I ℂ hA.boseMesnerSubmodule := Module.Basis.span hA.linearIndependent

/-- Underlying matrix of the `i`-th canonical basis vector of `boseMesnerSubmodule`. -/
@[simp, grind =] lemma coe_boseMesnerBasis (hA : IsAssociationScheme i₀ A) (i : I) :
    (hA.boseMesnerBasis i : Matrix X X ℂ) = A i :=
  congr_arg Subtype.val (Module.Basis.span_apply hA.linearIndependent i)

/-- The Bose--Mesner algebra has complex dimension $|I|$. -/
@[simp] lemma finrank_boseMesnerSubmodule (hA : IsAssociationScheme i₀ A) :
    Module.finrank ℂ hA.boseMesnerSubmodule = Fintype.card I :=
  Module.finrank_eq_card_basis hA.boseMesnerBasis

/-- The Bose--Mesner algebra is commutative if and only if the scheme is commutative. -/
theorem boseMesnerSubalgebra_comm_iff (hA : IsAssociationScheme i₀ A) :
    (∀ M ∈ hA.boseMesnerSubalgebra, ∀ N ∈ hA.boseMesnerSubalgebra, M * N = N * M) ↔
      IsCommAssociationScheme i₀ A := by
  refine ⟨fun hcomm ↦ ⟨hA, fun i j ↦ hcomm _ (hA.apply_mem_boseMesnerSubmodule i)
      _ (hA.apply_mem_boseMesnerSubmodule j)⟩, fun hcomm M hM N hN ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerSubalgebra_iff.mp hM
  obtain ⟨d, rfl⟩ := hA.mem_boseMesnerSubalgebra_iff.mp hN
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (c i), hcomm.mul_comm i j]

end IsAssociationScheme
end BoseMesnerAlgebra

section IntersectionRepresentation
namespace AssociationScheme

/-- The $i$-th intersection matrix $L_i \in \mathrm{Mat}_{I \times I}(\mathbb{C})$, defined by
$(L_i)_{k, r} = p_{ir}^k$. -/
noncomputable def intersectionMatrix {X I : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (i : I) : Matrix I I ℂ :=
  Matrix.of fun k r ↦ (intersectionNumber A i r k : ℂ)

/-- Definitional unfolding of `AssociationScheme.intersectionMatrix`. -/
lemma intersectionMatrix_def {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (i : I) :
    intersectionMatrix A i = Matrix.of fun k r ↦ (intersectionNumber A i r k : ℂ) := rfl

/-- Entrywise evaluation of `AssociationScheme.intersectionMatrix`. -/
@[simp, grind =] lemma intersectionMatrix_apply {X I : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (i k r : I) :
    intersectionMatrix A i k r = (intersectionNumber A i r k : ℂ) := rfl
end AssociationScheme

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}
namespace IsAssociationScheme

/-- The diagonal intersection matrix equals the identity matrix: $L_{i_0} = I_I$. -/
lemma intersectionMatrix_i₀ [DecidableEq I] (hA : IsAssociationScheme i₀ A) :
    intersectionMatrix A i₀ = 1 := by
  ext k r; by_cases hrk : r = k
  · subst hrk; simp [hA.intersectionNumber_i₀_left]
  · simp [hA.intersectionNumber_i₀_left, hrk, Ne.symm hrk]

/-- Multiplicative law for intersection matrices: $L_i L_j = \sum_{s \in I} p_{ij}^s L_s$. -/
theorem intersectionMatrix_mul (hA : IsAssociationScheme i₀ A) (i j : I) :
    intersectionMatrix A i * intersectionMatrix A j =
      ∑ s, (intersectionNumber A i j s : ℂ) • intersectionMatrix A s := by
  ext k r
  have hlhs : (A i * A j) * A r =
      ∑ u, (∑ s, (intersectionNumber A i j s : ℂ) * (intersectionNumber A s r u : ℂ)) • A u := by
    rw [hA.mul_eq_sum_intersectionNumber i j, Finset.sum_mul]
    simp_rw [Matrix.smul_mul, hA.mul_eq_sum_intersectionNumber, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_smul.symm
  have hrhs : A i * (A j * A r) =
      ∑ u, (∑ m, (intersectionNumber A j r m : ℂ) * (intersectionNumber A i m u : ℂ)) • A u := by
    rw [hA.mul_eq_sum_intersectionNumber j r, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, hA.mul_eq_sum_intersectionNumber, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_smul.symm
  have hlin := Fintype.linearIndependent_iff.mp hA.linearIndependent
    (fun u ↦ (∑ s, (intersectionNumber A i j s : ℂ) * (intersectionNumber A s r u : ℂ)) -
      (∑ m, (intersectionNumber A j r m : ℂ) * (intersectionNumber A i m u : ℂ)))
    (by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hlhs.symm.trans ((Matrix.mul_assoc _ _ _).trans hrhs))) k
  have heq : (∑ m, (intersectionNumber A i m k : ℂ) * (intersectionNumber A j r m : ℂ)) =
      ∑ s, (intersectionNumber A i j s : ℂ) * (intersectionNumber A s r k : ℂ) := by
    rw [sub_eq_zero.mp hlin]; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  simpa [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, intersectionMatrix_apply,
    smul_eq_mul] using heq

private lemma constr_intersectionMatrix_adj (hA : IsAssociationScheme i₀ A) (i : I) :
    hA.boseMesnerBasis.constr ℂ (intersectionMatrix A)
      ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ = intersectionMatrix A i := by
  have hb : (⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ : hA.boseMesnerSubmodule) =
      hA.boseMesnerBasis i := Subtype.ext (hA.coe_boseMesnerBasis i).symm
  rw [hb, Module.Basis.constr_basis]

/-- The regular representation $\Phi : \mathcal{A} \to \mathrm{Mat}_{I \times I}(\mathbb{C})$
sending $A_i \mapsto L_i$. -/
noncomputable def intersectionAlgHom [DecidableEq I] (hA : IsAssociationScheme i₀ A) :
    hA.boseMesnerSubalgebra →ₐ[ℂ] Matrix I I ℂ where
  toFun M := hA.boseMesnerBasis.constr ℂ (intersectionMatrix A) ⟨M.val, M.property⟩
  map_one' := by
    have h1 : (⟨(1 : Matrix X X ℂ), hA.one_mem_boseMesnerSubmodule⟩ : hA.boseMesnerSubmodule) =
        ⟨A i₀, hA.apply_mem_boseMesnerSubmodule i₀⟩ := Subtype.ext hA.apply_i₀.symm
    change hA.boseMesnerBasis.constr ℂ (intersectionMatrix A) ⟨1, _⟩ = 1
    rw [h1, constr_intersectionMatrix_adj hA, hA.intersectionMatrix_i₀]
  map_mul' M N := by
    obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubalgebra_iff.mp M.property
    obtain ⟨d, hd⟩ := hA.mem_boseMesnerSubalgebra_iff.mp N.property
    have hM : (⟨M.val, M.property⟩ : hA.boseMesnerSubmodule) =
        ∑ i, c i • ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ := Subtype.ext (by simpa using hc)
    have hN : (⟨N.val, N.property⟩ : hA.boseMesnerSubmodule) =
        ∑ j, d j • ⟨A j, hA.apply_mem_boseMesnerSubmodule j⟩ := Subtype.ext (by simpa using hd)
    have hprod : (⟨M.val * N.val, hA.mul_mem_boseMesnerSubmodule M.property N.property⟩ :
        hA.boseMesnerSubmodule) = ∑ i, ∑ j, (c i * d j) •
          ∑ s, (intersectionNumber A i j s : ℂ) •
            (⟨A s, hA.apply_mem_boseMesnerSubmodule s⟩ : hA.boseMesnerSubmodule) := by
      apply Subtype.ext; change M.val * N.val = _
      rw [hc, hd, Finset.sum_mul]
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hA.mul_eq_sum_intersectionNumber, Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (d j)]
    change hA.boseMesnerBasis.constr ℂ (intersectionMatrix A) ⟨M.val * N.val, _⟩ = _
    rw [hprod, hM, hN, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_smul, constr_intersectionMatrix_adj hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_sum, constr_intersectionMatrix_adj hA]
    simp_rw [map_smul, constr_intersectionMatrix_adj hA]
    rw [← hA.intersectionMatrix_mul i j, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  map_zero' := (hA.boseMesnerBasis.constr ℂ (intersectionMatrix A)).map_zero
  map_add' M N :=
    (hA.boseMesnerBasis.constr ℂ
        (intersectionMatrix A)).map_add ⟨M.val, M.property⟩ ⟨N.val, N.property⟩
  commutes' r := by
    have h1 : (⟨algebraMap ℂ (Matrix X X ℂ) r,
        hA.boseMesnerSubalgebra.algebraMap_mem r⟩ : hA.boseMesnerSubmodule) =
        r • ⟨A i₀, hA.apply_mem_boseMesnerSubmodule i₀⟩ :=
      Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one, hA.apply_i₀])
    change hA.boseMesnerBasis.constr ℂ (intersectionMatrix A)
      ⟨algebraMap ℂ (Matrix X X ℂ) r, _⟩ = _
    rw [h1, map_smul, constr_intersectionMatrix_adj hA, hA.intersectionMatrix_i₀,
      Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `IsAssociationScheme.intersectionAlgHom` on a basis adjacency matrix $A_i$. -/
@[simp] lemma intersectionAlgHom_apply_adj [DecidableEq I] (hA : IsAssociationScheme i₀ A) (i : I) :
    hA.intersectionAlgHom ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ = intersectionMatrix A i :=
  constr_intersectionMatrix_adj hA i

/-- The intersection-matrix representation
$\Phi : \mathcal{A} \to \mathrm{Mat}_{I \times I}(\mathbb{C})$ is injective. -/
theorem injective_intersectionAlgHom [DecidableEq I] (hA : IsAssociationScheme i₀ A) :
    Function.Injective hA.intersectionAlgHom := by
  rw [injective_iff_map_eq_zero]; intro M hM
  obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubalgebra_iff.mp M.property
  have hmap : hA.intersectionAlgHom M = ∑ i, c i • intersectionMatrix A i := by
    have hMeq : (⟨M.val, M.property⟩ : hA.boseMesnerSubmodule) =
        ∑ i, c i • ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ := Subtype.ext (by simpa using hc)
    change hA.boseMesnerBasis.constr ℂ (intersectionMatrix A) ⟨M.val, M.property⟩ = _
    rw [hMeq, map_sum]; simp_rw [map_smul, constr_intersectionMatrix_adj hA]
  have hcoeff : ∀ k, c k = 0 := fun k ↦ by
    have heval := congr_fun (congr_fun (hmap.symm.trans hM) k) i₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, intersectionMatrix_apply,
      hA.intersectionNumber_i₀_right, smul_eq_mul] at heval
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)] at heval
    simpa using heval
  exact Subtype.ext (by rw [hc]; simp [hcoeff])

end IsAssociationScheme
end IntersectionRepresentation

section PrimitiveIdempotents
namespace AssociationScheme

/-- Any family of nonzero pairwise orthogonal idempotents in $\mathrm{Mat}_{X \times X}(\mathbb{C})$
is $\mathbb{C}$-linearly independent. -/
theorem linearIndependent_of_orthogonal_idempotents {X J : Type*} [Fintype X] [DecidableEq J]
    {E : J → Matrix X X ℂ}
    (hne : ∀ j, E j ≠ 0) (hmul : ∀ j l, E j * E l = if j = l then E j else 0) :
    LinearIndependent ℂ E := by
  rw [linearIndependent_iff']; intro s c hc l hl
  have hprod : (∑ j ∈ s, c j • E j) * E l = 0 := by rw [hc, Matrix.zero_mul]
  rw [Finset.sum_mul] at hprod; simp_rw [Matrix.smul_mul, hmul] at hprod
  rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl]) (fun h ↦ absurd hl h)] at hprod
  simp only [↓reduceIte, smul_eq_zero] at hprod
  exact hprod.resolve_right (hne l)
end AssociationScheme

section PrimitiveIdempotentPred
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {i₀ : I} {A : I → Matrix X X ℂ}
namespace IsAssociationScheme

/-- A family $(E_j)_{j \in J}$ with distinguished index $j_0 \in J$ is a *primitive idempotent
basis* for the association scheme $(A_i)_{i \in I}$ if each $E_j$ is a nonzero Hermitian matrix in
$\mathcal{A}$, $(E_j)_{j \in J}$ spans $\mathcal{A}$, $E_j E_\ell = \delta_{j, \ell} E_j$,
$\sum_j E_j = I_X$, and $E_{j_0} = |X|^{-1} J_X$. -/
def IsPrimitiveIdempotentBasis (_hA : IsAssociationScheme i₀ A) [DecidableEq J] (j₀ : J)
    (E : J → Matrix X X ℂ) : Prop :=
  (∀ j, E j ∈ _hA.boseMesnerSubmodule) ∧
  Submodule.span ℂ (Set.range E) = _hA.boseMesnerSubmodule ∧
  (∀ j, E j ≠ 0) ∧ (∀ j, (E j).IsHermitian) ∧
  (∀ j l, E j * E l = if j = l then E j else 0) ∧
  ∑ j, E j = 1 ∧ E j₀ = ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ

/-- Unfolding characterization of `IsAssociationScheme.IsPrimitiveIdempotentBasis`. -/
@[simp, grind =] lemma isPrimitiveIdempotentBasis_iff (hA : IsAssociationScheme i₀ A)
    [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ} :
    hA.IsPrimitiveIdempotentBasis j₀ E ↔
      (∀ j, E j ∈ hA.boseMesnerSubmodule) ∧
      Submodule.span ℂ (Set.range E) = hA.boseMesnerSubmodule ∧
      (∀ j, E j ≠ 0) ∧ (∀ j, (E j).IsHermitian) ∧
      (∀ j l, E j * E l = if j = l then E j else 0) ∧
      ∑ j, E j = 1 ∧ E j₀ = ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ := Iff.rfl

namespace IsPrimitiveIdempotentBasis
variable {hA : IsAssociationScheme i₀ A} [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}

/-- Each primitive idempotent $E_j$ lies in the Bose--Mesner subspace. -/
lemma mem_boseMesner (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    E j ∈ hA.boseMesnerSubmodule := hE.1 j

/-- The primitive idempotents span the Bose--Mesner subspace. -/
lemma span_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    Submodule.span ℂ (Set.range E) = hA.boseMesnerSubmodule := hE.2.1

/-- Every primitive idempotent $E_j$ is nonzero. -/
lemma ne_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) : E j ≠ 0 := hE.2.2.1 j

/-- Every primitive idempotent $E_j$ is Hermitian. -/
lemma isHermitian (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) : (E j).IsHermitian :=
  hE.2.2.2.1 j

/-- Pairwise orthogonality and idempotence: $E_j E_\ell = \delta_{j, \ell} E_j$. -/
lemma mul_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j l : J) :
    E j * E l = if j = l then E j else 0 := hE.2.2.2.2.1 j l

/-- Idempotence $E_j E_j = E_j$. -/
lemma mul_self (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    E j * E j = E j := by simpa using hE.mul_eq j j

/-- Orthogonality $E_j E_\ell = 0$ for $j \ne \ell$. -/
lemma mul_eq_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E) {j l : J} (hjl : j ≠ l) :
    E j * E l = 0 := by simpa [hjl] using hE.mul_eq j l

/-- Resolution of the identity: $\sum_j E_j = 1$. -/
lemma sum_eq_one (hE : hA.IsPrimitiveIdempotentBasis j₀ E) : ∑ j, E j = 1 := hE.2.2.2.2.2.1

/-- Distinguished trivial idempotent $E_{j_0} = |X|^{-1} J_X$. -/
lemma apply_j₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    E j₀ = ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ := hE.2.2.2.2.2.2

/-- Every primitive idempotent $E_j$ is positive semidefinite ($E_j = E_j^* E_j \succeq 0$). -/
lemma posSemidef (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) : (E j).PosSemidef := by
  have heq : E j = (E j)ᴴ * E j := by rw [(hE.isHermitian j).eq, hE.mul_self j]
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (E j)

/-- A primitive idempotent basis is $\mathbb{C}$-linearly independent. -/
lemma linearIndependent (hE : hA.IsPrimitiveIdempotentBasis j₀ E) : LinearIndependent ℂ E :=
  linearIndependent_of_orthogonal_idempotents hE.ne_zero hE.mul_eq

/-- The indexing map $j \mapsto E_j$ is injective. -/
lemma injective (hE : hA.IsPrimitiveIdempotentBasis j₀ E) : Function.Injective E :=
  hE.linearIndependent.injective

/-- The `Module.Basis` of `hA.boseMesnerSubmodule` formed by the primitive idempotents $E_j$. -/
noncomputable def toBasis (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    Module.Basis J ℂ hA.boseMesnerSubmodule :=
  Module.Basis.mk
    (v := fun j : J ↦ (⟨E j, hE.mem_boseMesner j⟩ : hA.boseMesnerSubmodule))
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.mp hE.linearIndependent c
        (by simpa using congr_arg Subtype.val hc))
    (by
      rintro ⟨M, hM⟩ _
      rw [← hE.span_eq, Submodule.mem_span_range_iff_exists_fun] at hM
      obtain ⟨c, hc⟩ := hM
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, Subtype.ext (by simpa using hc)⟩)

/-- Underlying matrix of the `j`-th primitive idempotent basis vector. -/
@[simp, grind =] lemma coe_toBasis (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (hE.toBasis j : Matrix X X ℂ) = E j := by simp [toBasis]

/-- Any primitive idempotent basis has index cardinality $|J| = |I|$. -/
theorem card_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E) : Fintype.card J = Fintype.card I := by
  rw [← Module.finrank_eq_card_basis hE.toBasis, hA.finrank_boseMesnerSubmodule]

/-- Existence of a primitive idempotent basis forces the association scheme to be commutative. -/
theorem isCommAssociationScheme (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    IsCommAssociationScheme i₀ A := by
  rw [← hA.boseMesnerSubalgebra_comm_iff]; intro M hM N hN
  have hM' : M ∈ Submodule.span ℂ (Set.range E) := hE.span_eq.symm ▸ hM
  have hN' : N ∈ Submodule.span ℂ (Set.range E) := hE.span_eq.symm ▸ hN
  rw [Submodule.mem_span_range_iff_exists_fun] at hM' hN'
  obtain ⟨c, rfl⟩ := hM'; obtain ⟨d, rfl⟩ := hN'
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm (c j), hE.mul_eq j l, hE.mul_eq l j]
    by_cases hjl : j = l <;> simp [hjl, Ne.symm]

/-- Reindexing a primitive idempotent basis along a pointed equivalence. -/
lemma reindex {K : Type*} [Fintype K] [DecidableEq K] (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k₀ : K} (e : K ≃ J) (he : e k₀ = j₀) : hA.IsPrimitiveIdempotentBasis k₀ (E ∘ e) :=
  ⟨fun k ↦ hE.mem_boseMesner (e k),
    by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hE.span_eq],
    fun k ↦ hE.ne_zero (e k), fun k ↦ hE.isHermitian (e k),
    fun k₁ k₂ ↦ by simp only [Function.comp_apply, hE.mul_eq]; by_cases h : k₁ = k₂ <;> simp [h],
    by simpa [Function.comp_apply] using (Equiv.sum_comp e E).trans hE.sum_eq_one,
    by simp [Function.comp_apply, he, hE.apply_j₀]⟩

private lemma unique_row_of_card_le {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (P : J₁ → J₂ → Prop) [DecidablePred fun p : J₁ × J₂ ↦ P p.1 p.2]
    (hS : (Finset.univ.filter fun p : J₁ × J₂ ↦ P p.1 p.2).card ≤ Fintype.card J₁)
    (hrow : ∀ j, ∃ l, P j l) : ∀ j, ∃! l, P j l := by
  classical
  let S : Finset (J₁ × J₂) := Finset.univ.filter fun p ↦ P p.1 p.2
  have hsum : S.card = ∑ j : J₁, (Finset.univ.filter fun l : J₂ ↦ P j l).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.fst) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢; exact hp.2 ▸ hp.1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)
      (fun l hl ↦ ⟨(j, l), by simp [S, (Finset.mem_filter.mp hl).2], rfl⟩)
  have hge : ∀ j, 1 ≤ (Finset.univ.filter fun l : J₂ ↦ P j l).card := fun j ↦
    Finset.card_pos.mpr (let ⟨l, hl⟩ := hrow j; ⟨l, by simp [hl]⟩)
  have h1 : ∀ j, (Finset.univ.filter fun l : J₂ ↦ P j l).card = 1 := fun j ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun x _ ↦ hge x)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hge j) (Ne.symm hne)⟩
    have hle : ∑ j : J₁, (Finset.univ.filter fun l : J₂ ↦ P j l).card ≤ Fintype.card J₁ :=
      hsum ▸ hS
    simp at hlt; omega
  intro j; obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (h1 j)
  have hm : ∀ l', P j l' ↔ l' = l := fun l' ↦ by simpa using Finset.ext_iff.mp hl l'
  exact ⟨l, (hm l).mpr rfl, fun l' hl' ↦ (hm l').mp hl'⟩

/-- Uniqueness of primitive idempotent bases up to a unique pointed bijection. -/
theorem existsUnique_equiv {J₂ : Type*} [Fintype J₂] [DecidableEq J₂] {j₂ : J₂}
    {E₂ : J₂ → Matrix X X ℂ} (hE₁ : hA.IsPrimitiveIdempotentBasis j₀ E)
    (hE₂ : hA.IsPrimitiveIdempotentBasis j₂ E₂) :
    ∃! σ : J ≃ J₂, (∀ j, E j = E₂ (σ j)) ∧ σ j₀ = j₂ := by
  classical
  have hBMcomm := hA.boseMesnerSubalgebra_comm_iff.mpr hE₁.isCommAssociationScheme
  let Q : J × J₂ → Matrix X X ℂ := fun p ↦ E p.1 * E₂ p.2
  have hQmem : ∀ p, Q p ∈ hA.boseMesnerSubmodule := fun p ↦
    hA.mul_mem_boseMesnerSubmodule (hE₁.mem_boseMesner p.1) (hE₂.mem_boseMesner p.2)
  have hQmul : ∀ p q, Q p * Q q = if p = q then Q p else 0 := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
    have hsw := hBMcomm _ (hE₂.mem_boseMesner b₁) _ (hE₁.mem_boseMesner a₂)
    calc Q (a₁, b₁) * Q (a₂, b₂)
        = (E a₁ * E a₂) * (E₂ b₁ * E₂ b₂) := by
          dsimp [Q]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E₂ b₁), hsw,
            Matrix.mul_assoc, Matrix.mul_assoc]
      _ = if (a₁, b₁) = (a₂, b₂) then Q (a₁, b₁) else 0 := by
          rw [hE₁.mul_eq a₁ a₂, hE₂.mul_eq b₁ b₂]
          by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Q, ha, hb]
  let S : Finset (J × J₂) := Finset.univ.filter fun p ↦ Q p ≠ 0
  have hS_ind : LinearIndependent ℂ (fun p : S ↦
      (⟨Q p.val, hQmem p.val⟩ : hA.boseMesnerSubmodule)) := by
    have hli := linearIndependent_of_orthogonal_idempotents
      (E := fun p : S ↦ Q p.val) (fun p ↦ (Finset.mem_filter.mp p.property).2)
      (fun p q ↦ by
        rw [hQmul p.val q.val]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq, Subtype.coe_ne_coe.mpr hpq])
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp hli c (by simpa using congr_arg Subtype.val hc)
  have hScard_le : S.card ≤ Fintype.card J := by
    have hle := hS_ind.fintype_card_le_finrank
    rwa [Fintype.card_coe, hA.finrank_boseMesnerSubmodule, ← hE₁.card_eq] at hle
  have hrow : ∀ j : J, ∃ l : J₂, Q (j, l) ≠ 0 := fun j ↦ by
    by_contra! hall; exact hE₁.ne_zero j (by
      rw [← Matrix.mul_one (E j), ← hE₂.sum_eq_one, Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ ↦ hall l)
  have hcol : ∀ l : J₂, ∃ j : J, Q (j, l) ≠ 0 := fun l ↦ by
    by_contra! hall; exact hE₂.ne_zero l (by
      rw [← Matrix.one_mul (E₂ l), ← hE₁.sum_eq_one, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ ↦ hall j)
  have huniq_row := unique_row_of_card_le (fun j l ↦ Q (j, l) ≠ 0) hScard_le hrow
  have hSswap : (Finset.univ.filter fun p : J₂ × J ↦ Q (p.2, p.1) ≠ 0).card ≤ Fintype.card J₂ := by
    have heq : (Finset.univ.filter fun p : J₂ × J ↦ Q (p.2, p.1) ≠ 0).card = S.card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun _ hp ↦ by simpa [S] using (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h ↦ Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by simpa using (Finset.mem_filter.mp hp).2, rfl⟩)
    rw [heq, hE₂.card_eq, ← hE₁.card_eq]; exact hScard_le
  have huniq_col := unique_row_of_card_le (fun l j ↦ Q (j, l) ≠ 0) hSswap hcol
  let σ : J ≃ J₂ :=
    { toFun := fun j ↦ (huniq_row j).choose
      invFun := fun l ↦ (huniq_col l).choose
      left_inv := fun j ↦
        ((huniq_col (huniq_row j).choose).choose_spec.2 j (huniq_row j).choose_spec.1).symm
      right_inv := fun l ↦
        ((huniq_row (huniq_col l).choose).choose_spec.2 l (huniq_col l).choose_spec.1).symm }
  have hEq : ∀ j, E j = E₂ (σ j) := fun j ↦ by
    have h1 : E j = Q (j, σ j) := by
      rw [← Matrix.mul_one (E j), ← hE₂.sum_eq_one, Finset.mul_sum]
      exact Finset.sum_eq_single (σ j)
        (fun l _ hne ↦ by_contra fun hq ↦ hne ((huniq_row j).choose_spec.2 l hq)) (by simp)
    have h2 : E₂ (σ j) = Q (j, σ j) := by
      rw [← Matrix.one_mul (E₂ (σ j)), ← hE₁.sum_eq_one, Finset.sum_mul]
      exact Finset.sum_eq_single j
        (fun j' _ hne ↦ by_contra fun hq ↦
          hne (((huniq_col (σ j)).choose_spec.2 j' hq).trans
            ((huniq_col (σ j)).choose_spec.2 j (huniq_row j).choose_spec.1).symm)) (by simp)
    exact h1.trans h2.symm
  have hσ₀ : σ j₀ = j₂ := hE₂.injective ((hEq j₀).symm.trans (hE₁.apply_j₀.trans hE₂.apply_j₀.symm))
  exact ⟨σ, ⟨hEq, hσ₀⟩, fun τ ⟨hτ, _⟩ ↦ Equiv.ext fun j ↦ hE₂.injective ((hτ j).symm.trans (hEq j))⟩

end IsPrimitiveIdempotentBasis
end IsAssociationScheme
end PrimitiveIdempotentPred

section ExistenceAndHermiticity
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}

omit [Fintype I] in
private lemma proj_mem_subalgebra_of_unitary_diag
    (s : Finset (I → ℂ)) (v₀ : I → ℂ) (v_at : X → I → ℂ) [∀ y, Decidable (v_at y = v₀)]
    (hmem : ∀ y, v_at y ∈ s) (U : Matrix X X ℂ) (hU : U ∈ Matrix.unitaryGroup X ℂ)
    (M : I → Matrix X X ℂ) (hdiag : ∀ i, star U * M i * U = Matrix.diagonal (fun y ↦ v_at y i))
    (S : Subalgebra ℂ (Matrix X X ℂ)) (hMS : ∀ i, M i ∈ S) :
    U * Matrix.diagonal (fun y ↦ if v_at y = v₀ then (1 : ℂ) else 0) * star U ∈ S := by
  classical
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hM_eq : ∀ i, M i = U * Matrix.diagonal (fun y ↦ v_at y i) * star U := fun i ↦ by
    rw [← hdiag i]; simp only [Matrix.mul_assoc, hmul_star, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hmul_star, Matrix.one_mul]
  have hsep : ∀ w ∈ s.erase v₀, ∃ i : I, v₀ i ≠ w i := fun w hw ↦ by
    by_contra! hall; exact (Finset.mem_erase.mp hw).1.symm (funext hall)
  choose idx hidx using hsep
  let L : List {w // w ∈ s.erase v₀} := (s.erase v₀).attach.toList
  let fac : {w // w ∈ s.erase v₀} → Matrix X X ℂ := fun p ↦
    ((v₀ (idx p.val p.property) - p.val (idx p.val p.property))⁻¹) •
      (M (idx p.val p.property) - p.val (idx p.val p.property) • (1 : Matrix X X ℂ))
  let dFac : {w // w ∈ s.erase v₀} → X → ℂ := fun p y ↦
    (v₀ (idx p.val p.property) -
        p.val (idx p.val p.property))⁻¹ * (v_at y (idx p.val p.property) -
            p.val (idx p.val p.property))
  have hfac_eq : ∀ p, fac p = U * Matrix.diagonal (dFac p) * star U := fun p ↦ by
    have h1 : (1 : Matrix X X ℂ) = U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * star U := by
      simp [hmul_star]
    dsimp [fac, dFac]; rw [hM_eq (idx p.val p.property)]; conv_lhs => rw [h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
  have hlist_mem : ∀ l : List {w // w ∈ s.erase v₀}, (l.map fac).prod ∈ S := by
    intro l; induction l with
    | nil => exact S.one_mem
    | cons a t ih =>
      exact S.mul_mem (S.smul_mem (S.sub_mem (hMS _) (S.smul_mem S.one_mem _)) _) ih
  have hlist_eq : ∀ l : List {w // w ∈ s.erase v₀},
      (l.map fac).prod =
        U * Matrix.diagonal (fun y ↦ (l.map (fun p ↦ dFac p y)).prod) * star U := by
    intro l; induction l with
    | nil => simp [hmul_star]
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih, hfac_eq a, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hstar_mul, Matrix.one_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
  have hdiag_eq : (fun y ↦ (L.map (fun p ↦ dFac p y)).prod) =
      (fun y ↦ if v_at y = v₀ then (1 : ℂ) else 0) := funext fun y ↦ by
    by_cases hy : v_at y = v₀
    · simp only [hy, ↓reduceIte]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
      dsimp [dFac]; rw [hy]; exact inv_mul_cancel₀ (sub_ne_zero.mpr (hidx p.val p.property))
    · simp only [hy, ↓reduceIte]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨⟨v_at y, Finset.mem_erase.mpr ⟨hy, hmem y⟩⟩,
        Finset.mem_toList.mpr (Finset.mem_attach _ _), by simp [dFac]⟩)
  exact ((hlist_eq L).trans (by rw [hdiag_eq])) ▸ hlist_mem L

/-- Every commutative association scheme admits a primitive idempotent basis indexed by `I`
with distinguished index `i₀`. -/
theorem IsCommAssociationScheme.exists_primitiveIdempotentBasis [DecidableEq I]
    (hcomm : IsCommAssociationScheme i₀ A) :
    ∃ E : I → Matrix X X ℂ, hcomm.1.IsPrimitiveIdempotentBasis i₀ E := by
  classical
  have hA := hcomm.1
  have hnorm : ∀ i : I, IsStarNormal (A i) := fun i ↦
    ⟨by rw [Matrix.star_eq_conjTranspose, hA.conjTranspose_eq i]; exact hcomm.mul_comm _ _⟩
  obtain ⟨U, hU, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal A hnorm
      (fun i j _ ↦ hcomm.mul_comm i j)
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let v : X → (I → ℂ) := fun y i ↦ d i y
  let S : Finset (I → ℂ) := Finset.univ.image v
  let ind : S → X → ℂ := fun w y ↦ if v y = w.val then 1 else 0
  let P : S → Matrix X X ℂ := fun w ↦ U * Matrix.diagonal (ind w) * star U
  have hP_mem : ∀ w : S, P w ∈ hA.boseMesnerSubmodule := fun w ↦
    proj_mem_subalgebra_of_unitary_diag S w.val v
      (fun y ↦ Finset.mem_image_of_mem v (Finset.mem_univ y)) U hU A hd
      hA.boseMesnerSubalgebra fun i ↦ hA.apply_mem_boseMesnerSubmodule i
  have hP_ne : ∀ w : S, P w ≠ 0 := fun ⟨w, hw⟩ h0 ↦ by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hw
    have hconj : star U * P ⟨w, hw⟩ * U = Matrix.diagonal (ind ⟨w, hw⟩) := by
      dsimp [P]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hstar_mul, Matrix.one_mul,
        Matrix.mul_assoc, hstar_mul, Matrix.mul_one]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hconj
    simpa [ind, hy] using congr_fun (congr_fun hconj y) y
  have hP_herm : ∀ w : S, (P w).IsHermitian := fun w ↦ by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    dsimp [P]; simp only [star_mul, star_star, Matrix.mul_assoc]
    congr 2; rw [Matrix.star_eq_conjTranspose]; ext x y
    by_cases hxy : x = y
    · subst hxy; dsimp [ind]; by_cases h : v x = w.val <;> simp [h]
    · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
  have hP_mul : ∀ w₁ w₂ : S, P w₁ * P w₂ = if w₁ = w₂ then P w₁ else 0 := fun w₁ w₂ ↦ by
    have hmid : P w₁ * P w₂ =
        U * (Matrix.diagonal (ind w₁) * Matrix.diagonal (ind w₂)) * star U := by
      dsimp [P]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hstar_mul, Matrix.one_mul]
    rw [hmid, Matrix.diagonal_mul_diagonal]
    by_cases h12 : w₁ = w₂
    · subst h12; simp only [↓reduceIte, P]; congr 2; congr 1; ext y; dsimp [ind]; split_ifs <;> simp
    · simp only [h12, ↓reduceIte]
      have h0 : Matrix.diagonal (fun y : X ↦ ind w₁ y * ind w₂ y) = 0 := by
        ext x y; by_cases hxy : x = y
        · subst hxy; dsimp [ind]; by_cases h1 : v x = w₁.val <;> simp [h1, h12]
        · simp [hxy]
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hP_sum : ∑ w : S, P w = 1 := by
    have hdiag_sum : ∑ w : S, Matrix.diagonal (ind w) = 1 := by
      ext x y; by_cases hxy : x = y
      · subst hxy; simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single ⟨v x, Finset.mem_image_of_mem v (Finset.mem_univ x)⟩
          (fun w _ hw ↦ by simp [ind, show v x ≠ w.val from fun h ↦ hw (Subtype.ext h.symm)])
          (by simp)]; simp [ind]
      · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    calc ∑ w : S, P w = U * (∑ w : S, Matrix.diagonal (ind w)) * star U := by
          simp only [P, Finset.mul_sum, Finset.sum_mul]
      _ = 1 := by rw [hdiag_sum, Matrix.mul_one, hmul_star]
  have hP_span : Submodule.span ℂ (Set.range P) = hA.boseMesnerSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦ hw ▸ hP_mem w)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_)
    rw [← hi]
    have hdiag_i : Matrix.diagonal (d i) = ∑ w : S, w.val i • Matrix.diagonal (ind w) := by
      ext x y; by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ⟨v x, Finset.mem_image_of_mem v (Finset.mem_univ x)⟩
          (fun w _ hw ↦ by simp [ind, show v x ≠ w.val from fun h ↦ hw (Subtype.ext h.symm)])
          (by simp)]; simp [ind, v]
      · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.sum_apply]
    have hAi : A i = ∑ w : S, w.val i • P w := by
      calc A i = U * (star U * A i * U) * star U := by
            simp only [Matrix.mul_assoc, hmul_star, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hmul_star, Matrix.one_mul]
        _ = U * Matrix.diagonal (d i) * star U := by rw [hd i]
        _ = ∑ w : S, w.val i • P w := by
            rw [hdiag_i]; simp only [P, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
              Matrix.smul_mul]
    rw [hAi]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  let e0 : Matrix X X ℂ := ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have he0_sq : e0 * e0 = e0 := by
    ext x y; simp only [e0, Matrix.smul_apply, Matrix.mul_apply, allOnes_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]; field_simp [hcard_ne]
  have he0_trace : e0.trace = 1 := by
    simp only [e0, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hcard_ne
  have he0_span : e0 ∈ Submodule.span ℂ (Set.range P) :=
    hP_span.symm ▸ Submodule.smul_mem _ _ hA.allOnes_mem_boseMesnerSubmodule
  rw [Submodule.mem_span_range_iff_exists_fun] at he0_span
  obtain ⟨c0, hc0⟩ := he0_span
  have hc0_idem : ∀ w : S, c0 w = 0 ∨ c0 w = 1 := fun w ↦ by
    have hmul := congr_arg (· * P w) (hc0.symm ▸ he0_sq)
    have hR : (∑ u : S, c0 u • P u) * P w = c0 w • P w := by
      rw [Finset.sum_mul]; simp_rw [Matrix.smul_mul, hP_mul]
      rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (by simp)]; simp
    have hL : (∑ u : S, c0 u • P u) * (∑ u : S, c0 u • P u) * P w = (c0 w * c0 w) • P w := by
      rw [Matrix.mul_assoc, hR, Matrix.mul_smul, hR, smul_smul]
    have hzero : (c0 w * c0 w - c0 w) • P w = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hL.symm.trans (hmul.trans hR)
    have hsc : c0 w * c0 w - c0 w = 0 := (smul_eq_zero.mp hzero).resolve_right (hP_ne w)
    exact (mul_eq_zero.mp (by linear_combination hsc : c0 w * (c0 w - 1) = 0)).imp_right
      sub_eq_zero.mp
  have hP_trace : ∀ w : S, (P w).trace = ((Finset.univ.filter fun y : X ↦ v y = w.val).card : ℂ) :=
    fun w ↦ by
      have htr : (P w).trace = (Matrix.diagonal (ind w)).trace := by
        dsimp [P]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hstar_mul, Matrix.one_mul]
      rw [htr, Matrix.trace_diagonal]; simp [ind]
  let T : Finset S := Finset.univ.filter fun w : S ↦ c0 w = 1
  have hsum_T : (∑ w ∈ T, (Finset.univ.filter fun y : X ↦ v y = w.val).card : ℕ) = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_sum, Nat.cast_one, ← he0_trace, ← hc0, Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, hP_trace, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2, one_mul]
    · intro w _ hnot
      have h0 := (hc0_idem w).resolve_right fun h1 ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩)
      simp [h0]
  have hT_le : T.card ≤ 1 := by
    calc T.card = ∑ _w ∈ T, 1 := by simp
      _ ≤ ∑ w ∈ T, (Finset.univ.filter fun y : X ↦ v y = w.val).card :=
        Finset.sum_le_sum fun ⟨w, hw⟩ _ ↦
          let ⟨y, _, hy⟩ := Finset.mem_image.mp hw
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      _ = 1 := hsum_T
  have hT_ne : T.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum_T
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp (le_antisymm hT_le (Finset.card_pos.mpr hT_ne))
  have he0_eq : P w₀ = e0 := by
    rw [← hc0, Finset.sum_eq_single w₀]
    · simp [(Finset.mem_filter.mp (hw₀ ▸ Finset.mem_singleton_self w₀)).2]
    · intro w _ hne
      simp [(hc0_idem w).resolve_right fun h1 ↦
        hne (Finset.mem_singleton.mp (hw₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩))]
    · simp
  have hP_basis : hA.IsPrimitiveIdempotentBasis w₀ P :=
    ⟨hP_mem, hP_span, hP_ne, hP_herm, hP_mul, hP_sum, he0_eq⟩
  let e1 : I ≃ S := Fintype.equivOfCardEq hP_basis.card_eq.symm
  exact ⟨P ∘ (e1.trans (Equiv.swap (e1 i₀) w₀)), hP_basis.reindex _ (by simp)⟩

/-- For a commutative association scheme, the Bose--Mesner $*$-subalgebra is $*$-isomorphic to
$\mathbb{C}^I$ via a $*$-algebra equivalence sending $|X|^{-1} J_X$ to `Pi.single i₀ 1`. -/
theorem IsCommAssociationScheme.exists_starAlgEquiv_pi [DecidableEq I]
    (hcomm : IsCommAssociationScheme i₀ A) :
    ∃ Ψ : hcomm.1.boseMesnerStarSubalgebra ≃⋆ₐ[ℂ] (I → ℂ),
      Ψ ⟨((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ,
        Submodule.smul_mem _ _ hcomm.1.allOnes_mem_boseMesnerSubmodule⟩ = Pi.single i₀ 1 := by
  have hA := hcomm.1; obtain ⟨E, hE⟩ := hcomm.exists_primitiveIdempotentBasis
  let bE := hE.toBasis
  have hval : ∀ M : hA.boseMesnerStarSubalgebra,
      (M : Matrix X X ℂ) = ∑ i, bE.repr ⟨M.val, M.property⟩ i • E i := fun M ↦ by
    have hs : (M : Matrix X X ℂ) =
        (∑ i, bE.repr ⟨M.val, M.property⟩ i • bE i : hA.boseMesnerSubmodule) :=
      congr_arg Subtype.val (bE.sum_repr ⟨M.val, M.property⟩).symm
    exact hs.trans (by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [SetLike.val_smul, hE.coe_toBasis i])
  have hcoeff : ∀ (M : hA.boseMesnerStarSubalgebra) (c : I → ℂ),
      (M : Matrix X X ℂ) = ∑ i, c i • E i → ∀ i, bE.repr ⟨M.val, M.property⟩ i = c i :=
          fun M c hc i ↦ by
    have hdiff : ∑ j, (bE.repr ⟨M.val, M.property⟩ j - c j) • E j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr ((hval M).symm.trans hc)
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hdiff i)
  let Ψ : hA.boseMesnerStarSubalgebra ≃⋆ₐ[ℂ] (I → ℂ) :=
    { toFun := fun M i ↦ bE.repr ⟨M.val, M.property⟩ i
      invFun := fun f ↦ ⟨∑ i, f i • E i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hE.mem_boseMesner i)⟩
      left_inv := fun M ↦ Subtype.ext (hval M).symm
      right_inv := fun f ↦ funext fun i ↦ hcoeff _ f rfl i
      map_mul' := fun M N ↦ funext fun i ↦ by
        refine hcoeff (M * N)
            (fun j ↦ bE.repr ⟨M.val, M.property⟩ j * bE.repr ⟨N.val, N.property⟩ j) ?_ i
        change (M : Matrix X X ℂ) * (N : Matrix X X ℂ) = _; conv_lhs => rw [hval M, hval N]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hE.mul_eq]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj]) (by simp)]
        simp [smul_smul]
      map_add' := fun M N ↦ funext fun i ↦ by
        change bE.repr (⟨M.val, M.property⟩ + ⟨N.val, N.property⟩) i =
            bE.repr ⟨M.val, M.property⟩ i + bE.repr ⟨N.val, N.property⟩ i
        rw [map_add, add_apply]
      map_smul' := fun r M ↦ funext fun i ↦ by
        change bE.repr (r • ⟨M.val, M.property⟩) i = r * bE.repr ⟨M.val, M.property⟩ i
        rw [map_smul, smul_apply, smul_eq_mul]
      map_star' := fun M ↦ funext fun i ↦ by
        refine hcoeff (star M) (fun j ↦ star (bE.repr ⟨M.val, M.property⟩ j)) ?_ i
        change (M : Matrix X X ℂ)ᴴ = _; conv_lhs => rw [hval M]
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.conjTranspose_smul, (hE.isHermitian j).eq] }
  refine ⟨Ψ, funext fun i ↦ hcoeff _ (Pi.single i₀ (1 : ℂ)) ?_ i⟩
  change ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ = ∑ j, (Pi.single i₀ (1 : ℂ) : I → ℂ) j • E j
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp [hE.apply_j₀]

/-- Every idempotent $M \in \mathcal{A}$ ($M^2 = M$) of a commutative scheme is Hermitian. -/
theorem IsCommAssociationScheme.isHermitian_of_isIdempotentElem
    (hcomm : IsCommAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hcomm.1.boseMesnerSubmodule) (hidem : M * M = M) : M.IsHermitian := by
  classical
  obtain ⟨Ψ, _⟩ := hcomm.exists_starAlgEquiv_pi
  let M' : hcomm.1.boseMesnerStarSubalgebra := ⟨M, hM⟩
  have hsq : Ψ M' * Ψ M' = Ψ M' := by rw [← map_mul]; exact congr_arg Ψ (Subtype.ext hidem)
  have hstar : star (Ψ M') = Ψ M' := funext fun i ↦ by
    have hi : Ψ M' i * Ψ M' i = Ψ M' i := congr_fun hsq i
    rcases mul_eq_zero.mp (by linear_combination hi : Ψ M' i * (Ψ M' i - 1) = 0) with h0 | h1
    · simp [h0]
    · simp [sub_eq_zero.mp h1]
  exact congr_arg Subtype.val (Ψ.injective ((map_star Ψ M').trans hstar))

/-- Every idempotent $M \in \mathcal{A}$ ($M^2 = M$) of a commutative scheme is PSD. -/
theorem IsCommAssociationScheme.posSemidef_of_isIdempotentElem
    (hcomm : IsCommAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hcomm.1.boseMesnerSubmodule) (hidem : M * M = M) : M.PosSemidef := by
  rw [show M = Mᴴ * M by rw [(hcomm.isHermitian_of_isIdempotentElem hM hidem).eq, hidem]]
  exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Every matrix in the Bose--Mesner algebra of a symmetric association scheme is symmetric. -/
theorem IsSymmAssociationScheme.isSymm_of_mem_boseMesnerSubmodule
    (hsym : IsSymmAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hsym.1.boseMesnerSubmodule) : M.IsSymm := by
  obtain ⟨c, rfl⟩ := hsym.1.mem_boseMesnerSubmodule_iff.mp hM
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hsym.isSymm i).eq]

/-- Every idempotent in the Bose--Mesner algebra of a symmetric scheme has real entries. -/
theorem IsSymmAssociationScheme.im_apply_eq_zero_of_isIdempotentElem
    (hsym : IsSymmAssociationScheme i₀ A) {M : Matrix X X ℂ}
    (hM : M ∈ hsym.1.boseMesnerSubmodule) (hidem : M * M = M) (x y : X) : (M x y).im = 0 := by
  have hherm := hsym.isCommAssociationScheme.isHermitian_of_isIdempotentElem hM hidem
  have htr := hsym.isSymm_of_mem_boseMesnerSubmodule hM
  exact Complex.conj_eq_iff_im.mp ((congr_fun (congr_fun hherm.eq y) x).trans (htr.apply x y))

end ExistenceAndHermiticity
end PrimitiveIdempotents

section ConcreteWitnesses
namespace AssociationScheme

/-- Primitive idempotents of the $1$-class complete scheme: $E_0 = |X|^{-1} J_X$ and
$E_1 = I_X - |X|^{-1} J_X$. -/
noncomputable def completeSchemeIdempotent (X : Type*) [Fintype X] [DecidableEq X]
    (j : Fin 2) : Matrix X X ℂ :=
  if j = 0 then ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
  else 1 - ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ

/-- Definitional unfolding of `AssociationScheme.completeSchemeIdempotent`. -/
lemma completeSchemeIdempotent_def (X : Type*) [Fintype X] [DecidableEq X] (j : Fin 2) :
    completeSchemeIdempotent X j =
      if j = 0 then ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ
      else 1 - ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ := rfl

/-- The `0`-th primitive idempotent of the complete scheme is $|X|^{-1} J_X$. -/
@[simp, grind =] lemma completeSchemeIdempotent_zero (X : Type*) [Fintype X] [DecidableEq X] :
    completeSchemeIdempotent X 0 = ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ := rfl

/-- The `1`-st primitive idempotent of the complete scheme is $I_X - |X|^{-1} J_X$. -/
@[simp, grind =] lemma completeSchemeIdempotent_one (X : Type*) [Fintype X] [DecidableEq X] :
    completeSchemeIdempotent X 1 = 1 - ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ := rfl

/-- `completeSchemeIdempotent X` is a primitive idempotent basis of `completeSchemeAdj X`. -/
theorem isPrimitiveIdempotentBasis_completeSchemeIdempotent (X : Type*) [Fintype X]
    [DecidableEq X] [Nontrivial X] :
    (isSymmAssociationScheme_completeSchemeAdj X).1.IsPrimitiveIdempotentBasis
      (0 : Fin 2) (completeSchemeIdempotent X) := by
  have hA := (isSymmAssociationScheme_completeSchemeAdj X).1
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr inferInstance).ne'
  have he0_sq : (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) *
      (((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ) = ((Fintype.card X : ℂ)⁻¹) • allOnes X ℂ := by
    ext x y; simp only [Matrix.smul_apply, Matrix.mul_apply, allOnes_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]; field_simp [hcard_ne]
  have hmem : ∀ j : Fin 2, completeSchemeIdempotent X j ∈ hA.boseMesnerSubmodule := fun j ↦ by
    fin_cases j
    · exact Submodule.smul_mem _ _ hA.allOnes_mem_boseMesnerSubmodule
    · exact Submodule.sub_mem _ hA.one_mem_boseMesnerSubmodule
        (Submodule.smul_mem _ _ hA.allOnes_mem_boseMesnerSubmodule)
  refine ⟨hmem, ?_, ?_, ?_, ?_, by simp [Fin.sum_univ_two], rfl⟩
  · refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hmem j)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_)
    rw [← hi]; fin_cases i
    · rw [Fin.zero_eta, show completeSchemeAdj X 0 =
        completeSchemeIdempotent X 0 + completeSchemeIdempotent X 1 by simp]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Fin.mk_one, show completeSchemeAdj X 1 = ((Fintype.card X : ℂ) - 1) •
        completeSchemeIdempotent X 0 + (-1 : ℂ) • completeSchemeIdempotent X 1 by
        ext x y; simp only [completeSchemeAdj_one, completeSchemeIdempotent_zero,
          completeSchemeIdempotent_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          allOnes_apply, smul_eq_mul]; field_simp [hcard_ne]; ring]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X; intro j h0; fin_cases j
    · simpa [inv_eq_zero, hcard_ne] using congr_fun (congr_fun h0 x) x
    · simpa [Matrix.one_apply_ne hxy, inv_eq_zero, hcard_ne] using congr_fun (congr_fun h0 x) y
  · intro j; fin_cases j
    · rw [Matrix.IsHermitian, Fin.zero_eta, completeSchemeIdempotent_zero,
        Matrix.conjTranspose_smul, conjTranspose_allOnes]; congr 1; simp
    · rw [Matrix.IsHermitian, Fin.mk_one, completeSchemeIdempotent_one, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, conjTranspose_allOnes]; congr 2; simp
  · intro j l; fin_cases j <;> fin_cases l
    · simpa using he0_sq
    · simp only [Fin.zero_eta, Fin.mk_one, completeSchemeIdempotent_zero,
        completeSchemeIdempotent_one, Matrix.mul_sub, Matrix.mul_one, he0_sq, sub_self,
        Fin.reduceEq, ↓reduceIte]
    · simp only [Fin.zero_eta, Fin.mk_one, completeSchemeIdempotent_zero,
        completeSchemeIdempotent_one, Matrix.sub_mul, Matrix.one_mul, he0_sq, sub_self,
        Fin.reduceEq, ↓reduceIte]
    · simp only [Fin.mk_one, completeSchemeIdempotent_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, he0_sq, ↓reduceIte]; abel

/-- Primitive idempotents of the $2$-class Hamming scheme $H(2, 2)$ (`cycleFourSchemeAdj`). -/
noncomputable def cycleFourSchemeIdempotent (j : Fin 3) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  match j with
  | 0 => ((4 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 + cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2)
  | 1 => ((2 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 - cycleFourSchemeAdj 2)
  | 2 => ((4 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 - cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2)

/-- Definitional unfolding of `AssociationScheme.cycleFourSchemeIdempotent`. -/
lemma cycleFourSchemeIdempotent_def (j : Fin 3) :
    cycleFourSchemeIdempotent j =
      match j with
      | 0 => ((4 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 + cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2)
      | 1 => ((2 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 - cycleFourSchemeAdj 2)
      | 2 => ((4 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 - cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2) :=
  rfl

/-- Evaluation of `cycleFourSchemeIdempotent` at `0`. -/
@[simp, grind =] lemma cycleFourSchemeIdempotent_zero :
    cycleFourSchemeIdempotent 0 =
      ((4 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 + cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2) := rfl

/-- Evaluation of `cycleFourSchemeIdempotent` at `1`. -/
@[simp, grind =] lemma cycleFourSchemeIdempotent_one :
    cycleFourSchemeIdempotent 1 =
      ((2 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 - cycleFourSchemeAdj 2) := rfl

/-- Evaluation of `cycleFourSchemeIdempotent` at `2`. -/
@[simp, grind =] lemma cycleFourSchemeIdempotent_two :
    cycleFourSchemeIdempotent 2 =
      ((4 : ℂ)⁻¹) • (cycleFourSchemeAdj 0 - cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2) := rfl

private lemma cycleFourSchemeAdj_mul_relations :
    cycleFourSchemeAdj 0 = 1 ∧
    cycleFourSchemeAdj 0 + cycleFourSchemeAdj 1 + cycleFourSchemeAdj 2 = allOnes (Bool × Bool) ℂ ∧
    cycleFourSchemeAdj 1 * cycleFourSchemeAdj 1 =
      (2 : ℂ) • cycleFourSchemeAdj 0 + (2 : ℂ) • cycleFourSchemeAdj 2 ∧
    cycleFourSchemeAdj 1 * cycleFourSchemeAdj 2 = cycleFourSchemeAdj 1 ∧
    cycleFourSchemeAdj 2 * cycleFourSchemeAdj 1 = cycleFourSchemeAdj 1 ∧
    cycleFourSchemeAdj 2 * cycleFourSchemeAdj 2 = cycleFourSchemeAdj 0 := by
  have hA := isSymmAssociationScheme_cycleFourSchemeAdj.1
  have hval : ∀ i x y, cycleFourSchemeAdj i x y = if cycleFourClass x y = i then 1 else 0 :=
    fun i x y ↦ by rw [cycleFourSchemeAdj_def]; by_cases h : cycleFourClass x y = i <;> simp [h]
  refine ⟨hA.apply_i₀, by simpa [Fin.sum_univ_three] using hA.sum_eq_allOnes, ?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hval,
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hcls : ∀ p q : Bool × Bool, ∀ i : Fin 3,
        (if cycleFourClass p q = i then (1 : ℂ) else 0) =
          if (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else 1) = i.val then 1 else 0 := by
      intro p q i
      have hiff : cycleFourClass p q = i ↔
          (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else 1) = i.val := by
        revert p q i; decide
      by_cases h : cycleFourClass p q = i
      · simp only [h, ↓reduceIte, hiff.mp h]
      · simp only [h, ↓reduceIte, mt hiff.mpr h]
    simp only [hcls]
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num

/-- `cycleFourSchemeIdempotent` is a primitive idempotent basis of `cycleFourSchemeAdj`. -/
theorem isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent :
    isSymmAssociationScheme_cycleFourSchemeAdj.1.IsPrimitiveIdempotentBasis
      (0 : Fin 3) cycleFourSchemeIdempotent := by
  have hS := isSymmAssociationScheme_cycleFourSchemeAdj; have hA := hS.1
  obtain ⟨hA0, hsum, h11, h12, h21, h22⟩ := cycleFourSchemeAdj_mul_relations
  have hmem : ∀ j : Fin 3, cycleFourSchemeIdempotent j ∈ hA.boseMesnerSubmodule := fun j ↦ by
    have h0 := hA.apply_mem_boseMesnerSubmodule 0; have h1 := hA.apply_mem_boseMesnerSubmodule 1
    have h2 := hA.apply_mem_boseMesnerSubmodule 2
    fin_cases j
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2)
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h0 h2)
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ h0 h1) h2)
  have hspan : Submodule.span ℂ (Set.range cycleFourSchemeIdempotent) =
      hA.boseMesnerSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hmem j)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_)
    have h0mem : cycleFourSchemeIdempotent 0 ∈
        Submodule.span ℂ (Set.range cycleFourSchemeIdempotent) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1mem : cycleFourSchemeIdempotent 1 ∈
        Submodule.span ℂ (Set.range cycleFourSchemeIdempotent) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h2mem : cycleFourSchemeIdempotent 2 ∈
        Submodule.span ℂ (Set.range cycleFourSchemeIdempotent) :=
      Submodule.subset_span ⟨2, rfl⟩
    rw [← hi]; fin_cases i
    · have h0eq : cycleFourSchemeAdj 0 = cycleFourSchemeIdempotent 0 +
          cycleFourSchemeIdempotent 1 + cycleFourSchemeIdempotent 2 := by
        ext x y
        simp only [cycleFourSchemeIdempotent_zero, cycleFourSchemeIdempotent_one,
          cycleFourSchemeIdempotent_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      simpa only [Fin.zero_eta, h0eq, SetLike.mem_coe] using
        Submodule.add_mem _ (Submodule.add_mem _ h0mem h1mem) h2mem
    · have h1eq : cycleFourSchemeAdj 1 = (2 : ℂ) • cycleFourSchemeIdempotent 0 +
          (-2 : ℂ) • cycleFourSchemeIdempotent 2 := by
        ext x y
        simp only [cycleFourSchemeIdempotent_zero, cycleFourSchemeIdempotent_two, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      simpa only [Fin.mk_one, h1eq, SetLike.mem_coe] using
        Submodule.add_mem _ (Submodule.smul_mem _ _ h0mem) (Submodule.smul_mem _ _ h2mem)
    · have h2eq : cycleFourSchemeAdj 2 = cycleFourSchemeIdempotent 0 +
          (-1 : ℂ) • cycleFourSchemeIdempotent 1 + cycleFourSchemeIdempotent 2 := by
        ext x y
        simp only [cycleFourSchemeIdempotent_zero, cycleFourSchemeIdempotent_one,
          cycleFourSchemeIdempotent_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      simpa only [Fin.reduceFinMk, h2eq, SetLike.mem_coe] using
        Submodule.add_mem _ (Submodule.add_mem _ h0mem (Submodule.smul_mem _ _ h1mem)) h2mem
  have hval : ∀ i x y, cycleFourSchemeAdj i x y = if cycleFourClass x y = i then 1 else 0 :=
    fun i x y ↦ by rw [cycleFourSchemeAdj_def]; by_cases h : cycleFourClass x y = i <;> simp [h]
  have hne : ∀ j : Fin 3, cycleFourSchemeIdempotent j ≠ 0 := fun j h0 ↦ by
    have heval := congr_fun (congr_fun h0 (false, false)) (false, false)
    have hc0 : cycleFourClass (false, false) (false, false) = 0 := by decide
    fin_cases j <;> simp [hval, hc0] at heval
  have hherm : ∀ j : Fin 3, (cycleFourSchemeIdempotent j).IsHermitian := fun j ↦ by
    have hconj : ∀ i, (cycleFourSchemeAdj i)ᴴ = cycleFourSchemeAdj i := fun i ↦
      ((hA.isZeroOneMatrix i).conjTranspose_eq_transpose).trans (hS.isSymm i).eq
    fin_cases j <;> simp only [Matrix.IsHermitian, cycleFourSchemeIdempotent_def,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hconj] <;> simp
  have hmul : ∀ j l : Fin 3, cycleFourSchemeIdempotent j * cycleFourSchemeIdempotent l =
      if j = l then cycleFourSchemeIdempotent j else 0 := fun j l ↦ by
    fin_cases j <;> fin_cases l <;>
    · simp only [cycleFourSchemeIdempotent_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h11, h12, h21, h22, hA0, Matrix.one_mul,
        Matrix.mul_one, Fin.mk.injEq, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
        Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
  have hsumE : ∑ j : Fin 3, cycleFourSchemeIdempotent j = 1 := by
    rw [Fin.sum_univ_three, ← hA0]; ext x y
    simp only [cycleFourSchemeIdempotent_zero, cycleFourSchemeIdempotent_one,
      cycleFourSchemeIdempotent_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  exact ⟨hmem, hspan, hne, hherm, hmul, hsumE,
    by rw [cycleFourSchemeIdempotent_zero, hsum]; norm_num⟩

/-- In `directedThreeCycleAdj`, there exists a Hermitian idempotent in the Bose--Mesner algebra
that is not symmetric, witnessing sharpness of `im_apply_eq_zero_of_isIdempotentElem`. -/
theorem exists_idempotent_nonreal_directedThreeCycleAdj :
    ∃ M ∈ isCommAssociationScheme_directedThreeCycleAdj.1.boseMesnerSubmodule,
      M * M = M ∧ M.IsHermitian ∧ ¬ M.IsSymm := by
  have hcomm := isCommAssociationScheme_directedThreeCycleAdj
  obtain ⟨E, hE⟩ := hcomm.exists_primitiveIdempotentBasis
  by_contra! hall
  refine not_isSymmAssociationScheme_directedThreeCycleAdj ⟨hcomm.1, fun i ↦ ?_⟩
  have hmem : directedThreeCycleAdj i ∈ Submodule.span ℂ (Set.range E) :=
    hE.span_eq.symm ▸ hcomm.1.apply_mem_boseMesnerSubmodule i
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
  rw [← hc, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_smul, (hall (E j) (hE.mem_boseMesner j) (hE.mul_self j)
      (hE.isHermitian j)).eq]

/-- Negative witness: on `completeSchemeAdj (Fin 2)`, the adjacency family itself is not a
primitive idempotent basis (since $A_0 = I_2 \ne \frac{1}{2} J_2$). -/
theorem exists_not_isPrimitiveIdempotentBasis :
    ¬ (isSymmAssociationScheme_completeSchemeAdj (Fin 2)).1.IsPrimitiveIdempotentBasis
      (0 : Fin 2) (completeSchemeAdj (Fin 2)) := fun hE ↦ by
  simpa using congr_fun (congr_fun hE.apply_j₀ 0) 1

end AssociationScheme
end ConcreteWitnesses
