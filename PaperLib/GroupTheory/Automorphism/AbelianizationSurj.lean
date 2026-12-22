module

public import PaperLib.GroupTheory.Automorphism.SpecialAut
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.Algebra.Module.Equiv.IntLinear

/-!
# Surjectivity of Free-Group Abelianization onto $\mathrm{GL}_n(\mathbb{Z})$

This module proves Nielsen's surjectivity theorem for the abelianization homomorphism
$\mathrm{ab} : \mathrm{Aut}(F_n) \to \mathrm{GL}_n(\mathbb{Z})$ on finite-rank free groups
$F_n = \mathrm{FreeGroup}(\mathrm{Fin}\,n)$, together with the canonical abelianization
isomorphism and subgroup transport over `TauCeti`'s exponent-sum homomorphism `FreeGroup.expSum`
(`TauCeti.GroupTheory.FreeGroup.Abelianization.Basic`):

- **Surjectivity onto $\mathrm{GL}_n(\mathbb{Z})$**: `FreeGroup.abGLHom_surjective` lifts every
  element of $\mathrm{GL}_n(\mathbb{Z})$ to $\mathrm{Aut}(F_n)$ by combining
  `FreeGroup.specialAutToSL_surjective` with the determinant-$(-1)$ sign-inversion automorphism
  `TauCeti.FreeGroup.invertAut`.
- **Canonical abelianization isomorphism**: `FreeGroup.abelianizationEquivPi` identifies
  $F_n^{\mathrm{ab}}$ with $\mathrm{Multiplicative}(\mathrm{Fin}\,n \to \mathbb{Z})$ by lifting
  `FreeGroup.expSum`, with explicit inverse given by products of generator powers.
- **Equivariance**: `FreeGroup.glMulAutPi`, `FreeGroup.abelianizationEquivPi_map_aut`, and
  `FreeGroup.abelianizationEquivPi_conj_aut` intertwine `MulEquiv.abelianizationCongr` with
  matrix-vector multiplication via `FreeGroup.abMatrix` and `FreeGroup.abGLHom`.
- **Subgroup preimage transport**: `FreeGroup.comap_map_expSum_of_commutator_le`,
  `FreeGroup.map_comap_expSum`, `FreeGroup.exists_aut_map_comap_expSum`, and
  `FreeGroup.exists_aut_map_comap_addSubgroup` transport preimages of subgroups of
  $\mathrm{Multiplicative}(\mathrm{Fin}\,n \to \mathbb{Z})$ (and additive subgroups of
  $\mathrm{Fin}\,n \to \mathbb{Z}$) under automorphisms lifting elements of
  $\mathrm{GL}_n(\mathbb{Z})$.

All results are proved under standard Lean axioms.

## References

* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FreeGroup

/-! ### Surjectivity of $\mathrm{ab} : \mathrm{Aut}(F_n) \to \mathrm{GL}_n(\mathbb{Z})$ -/

section Surjectivity

/-- The abelianization matrix of a coordinate inversion `TauCeti.FreeGroup.invertAut i` has unit
determinant `-1` in $\mathbb{Z}^\times$. -/
@[simp]
theorem det_abGLHom_invertAut {n : ℕ} (i : Fin n) :
    Matrix.GeneralLinearGroup.det (abGLHom n (TauCeti.FreeGroup.invertAut i)) = -1 := by
  ext
  change (abMatrix (TauCeti.FreeGroup.invertAut i)).det = (-1 : ℤ)
  exact det_abMatrix_invertAut i

/-- Nielsen's theorem: the abelianization homomorphism
`abGLHom n : MulAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ` is surjective
for every rank `n : ℕ`. -/
theorem abGLHom_surjective (n : ℕ) : Function.Surjective (abGLHom n) := by
  intro A
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    exact Units.ext (Matrix.ext fun i _ ↦ i.elim0)
  | succ m =>
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with hdet | hdet
    · have hA : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).det = 1 := by
        simpa [Matrix.GeneralLinearGroup.det] using congrArg Units.val hdet
      obtain ⟨φ, hφ⟩ := specialAutToSL_surjective (m + 1) ⟨(A : Matrix _ _ ℤ), hA⟩
      refine ⟨φ.val, Units.ext ?_⟩
      simpa [coe_abGLHom, coe_specialAutToSL] using congrArg Subtype.val hφ
    · let f : MulAut (FreeGroup (Fin (m + 1))) :=
        TauCeti.FreeGroup.invertAut (0 : Fin (m + 1))
      let B : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ := A * (abGLHom (m + 1) f)⁻¹
      have hBdetU : Matrix.GeneralLinearGroup.det B = 1 := by
        simp [B, f, hdet]
      have hBdet : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).det = 1 := by
        simpa [Matrix.GeneralLinearGroup.det] using congrArg Units.val hBdetU
      obtain ⟨φ, hφ⟩ := specialAutToSL_surjective (m + 1) ⟨(B : Matrix _ _ ℤ), hBdet⟩
      refine ⟨φ.val * f, ?_⟩
      have hφGL : abGLHom (m + 1) φ.val = B := Units.ext <| by
        simpa [coe_abGLHom, coe_specialAutToSL] using congrArg Subtype.val hφ
      rw [MonoidHom.map_mul, hφGL]
      simp [B]

/-- Concrete rank-2 witness that `abGLHom 2` attains determinant `-1` in $\mathbb{Z}^\times$. -/
theorem exists_abGLHom_det_eq_neg_one :
    ∃ φ : MulAut (FreeGroup (Fin 2)),
      Matrix.GeneralLinearGroup.det (abGLHom 2 φ) = -1 :=
  ⟨TauCeti.FreeGroup.invertAut (0 : Fin 2), det_abGLHom_invertAut 0⟩

end Surjectivity

/-! ### Canonical Abelianization Isomorphism $F_n^{\mathrm{ab}} \simeq \mathbb{Z}^n$ -/

section AbelianizationEquiv

private def piToAbHom (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* Group.Abelianization (FreeGroup (Fin n)) where
  toFun x := ∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd x i)
  map_one' := by
    simp
  map_mul' x y := by
    simp [zpow_add, Finset.prod_mul_distrib]

private lemma piToAbHom_comp_lift_expSum (n : ℕ) :
    (piToAbHom n).comp (Group.Abelianization.lift (expSum (ι := Fin n))) = MonoidHom.id _ := by
  apply Group.Abelianization.hom_ext
  apply FreeGroup.ext_hom
  intro j
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Group.Abelianization.lift_apply_of]
  change ∏ i : Fin n, Group.Abelianization.of (of i) ^ (expSum (of j)).toAdd i =
    Group.Abelianization.of (of j)
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro h
    exact (h (Finset.mem_univ j)).elim

private lemma lift_expSum_comp_piToAbHom (n : ℕ) (x : Multiplicative (Fin n → ℤ)) :
    Group.Abelianization.lift (expSum (ι := Fin n)) (piToAbHom n x) = x := by
  apply Multiplicative.toAdd.injective
  funext j
  change Multiplicative.toAdd
      (Group.Abelianization.lift (expSum (ι := Fin n))
        (∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd x i))) j =
    Multiplicative.toAdd x j
  rw [map_prod, toAdd_prod, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- Canonical abelianization isomorphism
`Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ)` induced by
`FreeGroup.expSum`. -/
noncomputable def abelianizationEquivPi (n : ℕ) :
    Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ) where
  toFun := Group.Abelianization.lift (expSum (ι := Fin n))
  invFun := piToAbHom n
  left_inv x := by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun (piToAbHom_comp_lift_expSum n) x
  right_inv := lift_expSum_comp_piToAbHom n
  map_mul' := (Group.Abelianization.lift (expSum (ι := Fin n))).map_mul

/-- Evaluation of `abelianizationEquivPi` on `Group.Abelianization.of w` via `FreeGroup.expSum`. -/
@[simp]
theorem abelianizationEquivPi_of (n : ℕ) (w : FreeGroup (Fin n)) :
    abelianizationEquivPi n (Group.Abelianization.of w) = expSum w := by
  change Group.Abelianization.lift (expSum (ι := Fin n)) (Group.Abelianization.of w) = _
  rw [Group.Abelianization.lift_apply_of]

/-- Coordinatewise evaluation of `abelianizationEquivPi n (Group.Abelianization.of w)`. -/
theorem abelianizationEquivPi_of_toAdd (n : ℕ) (w : FreeGroup (Fin n)) (i : Fin n) :
    Multiplicative.toAdd (abelianizationEquivPi n (Group.Abelianization.of w)) i =
      (expSum w).toAdd i := by
  rw [abelianizationEquivPi_of]

/-- Evaluation of `abelianizationEquivPi` on a free generator `of i`. -/
theorem abelianizationEquivPi_of_of (n : ℕ) (i : Fin n) :
    abelianizationEquivPi n (Group.Abelianization.of (of i)) =
      Multiplicative.ofAdd (Pi.single i (1 : ℤ)) := by
  rw [abelianizationEquivPi_of, expSum_of]

/-- Explicit product formula for the inverse of `abelianizationEquivPi`. -/
theorem abelianizationEquivPi_symm_apply (n : ℕ) (x : Multiplicative (Fin n → ℤ)) :
    (abelianizationEquivPi n).symm x =
      ∏ i : Fin n, Group.Abelianization.of (of i) ^ (Multiplicative.toAdd x i) := by
  rfl

/-- Evaluation of `(abelianizationEquivPi n).symm` on a single-coordinate vector. -/
@[simp]
theorem abelianizationEquivPi_symm_ofAdd_single (n : ℕ) (i : Fin n) (k : ℤ) :
    (abelianizationEquivPi n).symm (Multiplicative.ofAdd (Pi.single i k)) =
      Group.Abelianization.of (of i) ^ k := by
  rw [abelianizationEquivPi_symm_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact (h (Finset.mem_univ i)).elim

end AbelianizationEquiv

/-! ### Equivariance with $\mathrm{GL}_n(\mathbb{Z})$ and Matrix-Vector Multiplication -/

section Equivariance

/-- Multiplicative automorphism of `Multiplicative (Fin n → ℤ)` induced by left multiplication
with an invertible integer matrix `γ : Matrix.GeneralLinearGroup (Fin n) ℤ`. -/
def glMulAutPi {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    MulAut (Multiplicative (Fin n → ℤ)) :=
  (TauCeti.mulAutMultiplicativeEquivIntLinearEquiv (Fin n → ℤ)).symm
    (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv

/-- Formula for applying `glMulAutPi γ`. -/
@[simp]
theorem glMulAutPi_apply {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Multiplicative (Fin n → ℤ)) :
    glMulAutPi γ x =
      Multiplicative.ofAdd ((γ : Matrix (Fin n) (Fin n) ℤ).mulVec (Multiplicative.toAdd x)) := by
  simp [glMulAutPi]

/-- Additive coordinates of `glMulAutPi γ x` are given by `Matrix.mulVec`. -/
theorem toAdd_glMulAutPi {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Multiplicative (Fin n → ℤ)) :
    Multiplicative.toAdd (glMulAutPi γ x) =
      (γ : Matrix (Fin n) (Fin n) ℤ).mulVec (Multiplicative.toAdd x) := by
  rw [glMulAutPi_apply, toAdd_ofAdd]

/-- Compatibility of `glMulAutPi` with `Matrix.mulVecLin`. -/
theorem toAdd_glMulAutPi_eq_mulVecLin {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Multiplicative (Fin n → ℤ)) :
    Multiplicative.toAdd (glMulAutPi γ x) =
      Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) ℤ) (Multiplicative.toAdd x) :=
  toAdd_glMulAutPi γ x

/-- Inverse of `glMulAutPi γ` is `glMulAutPi γ⁻¹`. -/
@[simp]
theorem glMulAutPi_symm {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (glMulAutPi γ).symm = glMulAutPi γ⁻¹ := by
  ext x i
  simp [glMulAutPi, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]

/-- `glMulAutPi 1` is the identity automorphism. -/
@[simp]
theorem glMulAutPi_one (n : ℕ) :
    glMulAutPi (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) = 1 := by
  ext x i
  simp

/-- `glMulAutPi` is multiplicative in `γ`. -/
@[simp]
theorem glMulAutPi_mul {n : ℕ} (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    glMulAutPi (γ₁ * γ₂) = glMulAutPi γ₁ * glMulAutPi γ₂ := by
  ext x i
  simp [Matrix.mulVec_mulVec]

/-- Equivariance of `abelianizationEquivPi` with respect to `MulEquiv.abelianizationCongr` and
`abMatrix`: the induced automorphism on $F_n^{\mathrm{ab}} \simeq \mathbb{Z}^n$ acts by left
multiplication with `abMatrix φ`. -/
theorem abelianizationEquivPi_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (x : Group.Abelianization (FreeGroup (Fin n))) :
    abelianizationEquivPi n (φ.abelianizationCongr x) =
      Multiplicative.ofAdd
        ((abMatrix φ).mulVec (Multiplicative.toAdd (abelianizationEquivPi n x))) := by
  refine QuotientGroup.induction_on x fun w ↦ ?_
  change abelianizationEquivPi n (φ.abelianizationCongr (Group.Abelianization.of w)) =
    Multiplicative.ofAdd
      ((abMatrix φ).mulVec
        (Multiplicative.toAdd (abelianizationEquivPi n (Group.Abelianization.of w))))
  rw [Group.abelianizationCongr_of, abelianizationEquivPi_of, abelianizationEquivPi_of]
  apply Multiplicative.toAdd.injective
  funext i
  rw [toAdd_ofAdd, expSum_aut_apply]
  rfl

/-- Additive-coordinate form of `abelianizationEquivPi_map_aut`. -/
theorem toAdd_abelianizationEquivPi_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (x : Group.Abelianization (FreeGroup (Fin n))) :
    Multiplicative.toAdd (abelianizationEquivPi n (φ.abelianizationCongr x)) =
      (abMatrix φ).mulVec (Multiplicative.toAdd (abelianizationEquivPi n x)) := by
  rw [abelianizationEquivPi_map_aut, toAdd_ofAdd]

/-- Equivariance of `abelianizationEquivPi` expressed via `glMulAutPi (abGLHom n φ)`. -/
theorem abelianizationEquivPi_map_aut_eq_glMulAutPi {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (x : Group.Abelianization (FreeGroup (Fin n))) :
    abelianizationEquivPi n (φ.abelianizationCongr x) =
      glMulAutPi (abGLHom n φ) (abelianizationEquivPi n x) := by
  rw [abelianizationEquivPi_map_aut, glMulAutPi_apply, coe_abGLHom]

/-- Conjugating `φ.abelianizationCongr` by `abelianizationEquivPi n` recovers
`glMulAutPi (abGLHom n φ)`. -/
theorem abelianizationEquivPi_conj_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    (abelianizationEquivPi n).symm.trans
        (φ.abelianizationCongr.trans (abelianizationEquivPi n)) =
      glMulAutPi (abGLHom n φ) := by
  apply MulEquiv.ext
  intro x
  simp only [MulEquiv.trans_apply]
  rw [abelianizationEquivPi_map_aut_eq_glMulAutPi, MulEquiv.apply_symm_apply]

end Equivariance

/-! ### Subgroup Preimage Transport Along `FreeGroup.expSum` -/

section SubgroupTransport

/-- Equivariance of `FreeGroup.expSum` with respect to automorphisms of `FreeGroup (Fin n)`. -/
theorem expSum_map_aut {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (w : FreeGroup (Fin n)) :
    expSum (φ w) = glMulAutPi (abGLHom n φ) (expSum w) := by
  rw [← abelianizationEquivPi_of, ← abelianizationEquivPi_of, ← Group.abelianizationCongr_of,
    abelianizationEquivPi_map_aut_eq_glMulAutPi]

/-- Any subgroup of `FreeGroup ι` containing the commutator subgroup is the preimage
under `FreeGroup.expSum` of its image in `Multiplicative (ι → ℤ)`. -/
theorem comap_map_expSum_of_commutator_le {ι : Type*} [DecidableEq ι]
    {H : Subgroup (FreeGroup ι)} (hH : commutator (FreeGroup ι) ≤ H) :
    (H.map (expSum (ι := ι))).comap expSum = H := by
  rw [Subgroup.comap_map_eq_self]
  rwa [ker_expSum]

/-- Transport of subgroup preimages along `FreeGroup.expSum` under any automorphism
`φ : MulAut (FreeGroup (Fin n))`. -/
theorem map_comap_expSum {n : ℕ} (φ : MulAut (FreeGroup (Fin n)))
    (M : Subgroup (Multiplicative (Fin n → ℤ))) :
    (M.comap (expSum (ι := Fin n))).map φ.toMonoidHom =
      (M.map (glMulAutPi (abGLHom n φ)).toMonoidHom).comap expSum := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨expSum u, hu, ?_⟩
    exact (expSum_map_aut φ u).symm
  · rintro ⟨y, hy, hyw⟩
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    change expSum (φ.symm w) ∈ M
    have hstep : glMulAutPi (abGLHom n φ) (expSum (φ.symm w)) = expSum w := by
      rw [← expSum_map_aut φ (φ.symm w), φ.apply_symm_apply]
    have heq : expSum (φ.symm w) = y :=
      (glMulAutPi (abGLHom n φ)).injective (hstep.trans hyw.symm)
    rwa [heq]

/-- Lifting any `γ : GL (Fin n) ℤ` to an automorphism of `FreeGroup (Fin n)` that simultaneously
transports preimages of all subgroups of `Multiplicative (Fin n → ℤ)`. -/
theorem exists_aut_map_comap_expSum {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ∃ φ : MulAut (FreeGroup (Fin n)),
      abGLHom n φ = γ ∧
        ∀ M : Subgroup (Multiplicative (Fin n → ℤ)),
          (M.comap (expSum (ι := Fin n))).map φ.toMonoidHom =
            (M.map (glMulAutPi γ).toMonoidHom).comap expSum := by
  obtain ⟨φ, hφ⟩ := abGLHom_surjective n γ
  refine ⟨φ, hφ, fun M ↦ ?_⟩
  rw [map_comap_expSum, hφ]

/-- Additive-subgroup version of `exists_aut_map_comap_expSum`: any `γ : GL (Fin n) ℤ` lifts to
an automorphism of `FreeGroup (Fin n)` transporting preimages of additive subgroups of
`Fin n → ℤ` according to `Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) ℤ)`. -/
theorem exists_aut_map_comap_addSubgroup {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ∃ φ : MulAut (FreeGroup (Fin n)),
      abGLHom n φ = γ ∧
        ∀ L : AddSubgroup (Fin n → ℤ),
          (L.toSubgroup.comap (expSum (ι := Fin n))).map φ.toMonoidHom =
            (L.map
              (Matrix.mulVecLin (γ : Matrix (Fin n) (Fin n) ℤ)).toAddMonoidHom).toSubgroup.comap
                expSum := by
  obtain ⟨φ, hφ, hmap⟩ := exists_aut_map_comap_expSum γ
  refine ⟨φ, hφ, fun L ↦ ?_⟩
  rw [hmap L.toSubgroup]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (toAdd_glMulAutPi_eq_mulVecLin γ a).symm⟩
  · rintro ⟨a, ha, hax⟩
    refine ⟨Multiplicative.ofAdd a, ha, Multiplicative.toAdd.injective ?_⟩
    rw [MulEquiv.coe_toMonoidHom, toAdd_glMulAutPi, toAdd_ofAdd]
    exact hax

end SubgroupTransport

end FreeGroup
