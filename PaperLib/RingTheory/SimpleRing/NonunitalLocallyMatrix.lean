module

public import PaperLib.Analysis.OperatorAlgebraClassification.GlimmSupernatural
public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import PaperLib.RingTheory.SimpleRing.GlimmClassification
public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.NumberTheory.Supernatural

import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Non-Unital Locally Matrix Algebras, Countable-Rank Realization, and Corners

This module extends the structure theory of locally matrix algebras over a field `F` to
possibly non-unital associative `F`-algebras:

1. **Non-unital locally matrix algebras** (`Algebra.IsNonUnitalLocallyMatrix`): every finite
   subset of `A` lies in a non-unital `F`-subalgebra isomorphic to `Matrix (Fin n) (Fin n) F`
   (`0 < n`), agreeing with `Algebra.IsLocallyMatrix` in the unital setting.
2. **Idempotent corners and finitely supported matrix algebras**: every nonzero idempotent corner
   `he.Corner` of a non-unital locally matrix algebra is unital locally matrix
   (`Algebra.IsNonUnitalLocallyMatrix.isLocallyMatrix_corner`), and for any unital locally matrix
   algebra `A` and nonempty index type `Λ`, `Matrix.FinSuppMatrix Λ A` is non-unital locally
   matrix (`Algebra.IsLocallyMatrix.isNonUnitalLocallyMatrix_finSuppMatrix`).
3. **Full countable-rank Glimm classification and Steinitz realization**: Glimm's classification
   extends to `Module.rank F A ≤ Cardinal.aleph0` (covering finite matrix algebras as well as
   `ℵ₀`-dimensional ones, `Algebra.isLocallyMatrix_algEquiv_of_rank_le_aleph0`), and every
   supernatural number `s : TauCeti.Supernatural` is realized as the Steinitz number of an
   explicit block-diagonal matrix direct limit `Algebra.steinitzLocallyMatrixAlgebra F s` of
   countable dimension (`Algebra.IsLocallyMatrix.exists_of_steinitzNumber`), illustrated by the
   dyadic CAR algebra `Algebra.dyadicLocallyMatrixAlgebra F`.

## Main declarations

* `Algebra.IsNonUnitalLocallyMatrix`, `Algebra.isNonUnitalLocallyMatrix_def`,
  `Algebra.isNonUnitalLocallyMatrix_iff`,
  `Algebra.isNonUnitalLocallyMatrix_of_nonUnitalAlgEquiv`,
  `Algebra.IsNonUnitalLocallyMatrix.nontrivial`,
  `Algebra.IsNonUnitalLocallyMatrix.exists_nonzero_isIdempotentElem`,
  `Algebra.IsNonUnitalLocallyMatrix.exists_common_nonUnitalMatrixSubalgebra`,
  `Algebra.IsLocallyMatrix.isNonUnitalLocallyMatrix`,
  `Algebra.IsNonUnitalLocallyMatrix.isLocallyMatrix_of_ring`,
  `Algebra.IsNonUnitalLocallyMatrix.isLocallyMatrix_corner`
* `Algebra.IsLocallyMatrix.isNonUnitalLocallyMatrix_finSuppMatrix`,
  `Matrix.FinSuppMatrix.rank_le_aleph0`
* `Algebra.isLocallyMatrix_algEquiv_of_rank_le_aleph0`,
  `Algebra.IsLocallyMatrix.algEquiv_matrix_of_rank_lt_aleph0`,
  `Algebra.IsLocallyMatrix.algEquiv_matrix_of_steinitzNumber_ofNat`,
  `Algebra.steinitzLocallyMatrixAlgebra`,
  `Algebra.isLocallyMatrix_steinitzLocallyMatrixAlgebra`,
  `Algebra.rank_steinitzLocallyMatrixAlgebra_le_aleph0`,
  `Algebra.rank_steinitzLocallyMatrixAlgebra_eq_aleph0`,
  `Algebra.steinitzNumber_steinitzLocallyMatrixAlgebra`,
  `Algebra.IsLocallyMatrix.exists_of_steinitzNumber`,
  `Algebra.dyadicLocallyMatrixAlgebra`,
  `Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra`,
  `Algebra.rank_dyadicLocallyMatrixAlgebra_eq_aleph0`,
  `Algebra.steinitzNumber_dyadicLocallyMatrixAlgebra`

## References

* Oksana Bezushchak, *Spectra of locally matrix algebras*, arXiv:2011.08264 (2020) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix NonUnitalAlgEquiv

universe u v w

namespace Algebra

/-! ### 1. Non-Unital Locally Matrix Algebras -/

section NonUnitalDefs
variable (F A : Type*) [Field F] [NonUnitalRing A] [Module F A]

/-- An associative (possibly non-unital) `F`-algebra `A` is **locally matrix** over `F` if every
finite subset of `A` is contained in a non-unital `F`-subalgebra `B` isomorphic as a non-unital
`F`-algebra to `Matrix (Fin n) (Fin n) F` for some `n > 0`. -/
@[expose] def IsNonUnitalLocallyMatrix : Prop :=
  ∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : NonUnitalSubalgebra F A),
    (S : Set A) ⊆ B ∧ Nonempty (B ≃ₙₐ[F] Matrix (Fin n) (Fin n) F)

/-- Definitional unfolding of `Algebra.IsNonUnitalLocallyMatrix`. -/
theorem isNonUnitalLocallyMatrix_def :
    IsNonUnitalLocallyMatrix F A =
      (∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : NonUnitalSubalgebra F A),
        (S : Set A) ⊆ B ∧ Nonempty (B ≃ₙₐ[F] Matrix (Fin n) (Fin n) F)) := rfl

/-- Unfolding equivalence for `Algebra.IsNonUnitalLocallyMatrix`. -/
theorem isNonUnitalLocallyMatrix_iff :
    IsNonUnitalLocallyMatrix F A ↔
      ∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : NonUnitalSubalgebra F A),
        (S : Set A) ⊆ B ∧ Nonempty (B ≃ₙₐ[F] Matrix (Fin n) (Fin n) F) := Iff.rfl

end NonUnitalDefs

section NonUnitalBasic
variable {F : Type*} [Field F]

private noncomputable def nonUnitalSubalgebraEquivMapOfInjective {A C : Type*} [NonUnitalRing A]
    [Module F A] [NonUnitalRing C] [Module F C]
    (B : NonUnitalSubalgebra F A) (f : A →ₙₐ[F] C) (hf : Function.Injective f) :
    B ≃ₙₐ[F] B.map f :=
  let g : B →ₙₐ[F] B.map f :=
    { toFun := fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul f r x.val) }
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  let e : B ≃ B.map f := Equiv.ofBijective g hbij
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := fun x y ↦ g.map_mul x y
    map_add' := fun x y ↦ g.map_add x y
    map_smul' := fun r x ↦ g.map_smul r x }

/-- Being non-unital locally matrix is preserved under non-unital `F`-algebra isomorphisms. -/
theorem isNonUnitalLocallyMatrix_of_nonUnitalAlgEquiv {A C : Type*} [NonUnitalRing A] [Module F A]
    [NonUnitalRing C] [Module F C] (hA : IsNonUnitalLocallyMatrix F A) (e : A ≃ₙₐ[F] C) :
    IsNonUnitalLocallyMatrix F C := by
  classical
  intro S
  obtain ⟨n, hn, B, hS, ⟨φ⟩⟩ := hA (S.image e.symm)
  refine ⟨n, hn, B.map e.toNonUnitalAlgHom, fun c hc ↦ ?_,
    ⟨(nonUnitalSubalgebraEquivMapOfInjective B e.toNonUnitalAlgHom
      e.toRingEquiv.injective).symm.trans φ⟩⟩
  exact ⟨e.symm c, hS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc))),
    e.apply_symm_apply c⟩

/-- Every unital locally matrix `F`-algebra is non-unital locally matrix over `F`. -/
theorem IsLocallyMatrix.isNonUnitalLocallyMatrix {A : Type*} [Ring A] [Algebra F A]
    (hA : IsLocallyMatrix F A) : IsNonUnitalLocallyMatrix F A := by
  intro S
  obtain ⟨n, hn, B, hS, ⟨φ⟩⟩ := hA S
  let ψ : B.toNonUnitalSubalgebra ≃ₙₐ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun x ↦ φ ⟨x.val, x.property⟩
      invFun := fun M ↦ ⟨(φ.symm M).val, (φ.symm M).property⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val
          (φ.symm_apply_apply ⟨x.val, x.property⟩))
      right_inv := fun M ↦ φ.apply_symm_apply M
      map_mul' := fun x y ↦ φ.map_mul ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      map_add' := fun x y ↦ φ.map_add ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      map_smul' := fun r x ↦ map_smul φ r ⟨x.val, x.property⟩ }
  exact ⟨n, hn, B.toNonUnitalSubalgebra, hS, ⟨ψ⟩⟩

/-- For a unital associative `F`-algebra, `Algebra.IsNonUnitalLocallyMatrix` implies
`Algebra.IsLocallyMatrix`. -/
theorem IsNonUnitalLocallyMatrix.isLocallyMatrix_of_ring {A : Type*} [Ring A] [Algebra F A]
    (hA : IsNonUnitalLocallyMatrix F A) : IsLocallyMatrix F A :=
  isLocallyMatrix_of_nonunital F hA

/-- Every non-unital locally matrix algebra over a field is nontrivial. -/
theorem IsNonUnitalLocallyMatrix.nontrivial {A : Type*} [NonUnitalRing A] [Module F A]
    (hA : IsNonUnitalLocallyMatrix F A) :
    Nontrivial A := by
  obtain ⟨n, hn, B, _, ⟨φ⟩⟩ := hA ∅
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨⟨(φ.symm 1 : A), 0, fun h0 ↦ one_ne_zero (α := Matrix (Fin n) (Fin n) F) ?_⟩⟩
  have hB0 : φ.symm 1 = 0 := Subtype.ext h0
  simpa using congrArg φ hB0

/-- Every non-unital locally matrix algebra contains a nonzero idempotent. -/
theorem IsNonUnitalLocallyMatrix.exists_nonzero_isIdempotentElem {A : Type*} [NonUnitalRing A]
    [Module F A] (hA : IsNonUnitalLocallyMatrix F A) :
    ∃ e : A, e ≠ 0 ∧ IsIdempotentElem e := by
  obtain ⟨n, hn, B, _, ⟨φ⟩⟩ := hA ∅
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let eB : B := φ.symm 1
  have hφ1 : φ eB = 1 := φ.apply_symm_apply 1
  have heB_idem : eB * eB = eB := by
    apply φ.toRingEquiv.injective
    change φ (eB * eB) = φ eB
    rw [map_mul, hφ1, mul_one]
  refine ⟨eB.val, fun h0 ↦ one_ne_zero (α := Matrix (Fin n) (Fin n) F) ?_,
    congrArg Subtype.val heB_idem⟩
  have hB0 : eB = 0 := Subtype.ext h0
  simpa [hφ1] using congrArg φ hB0

private theorem nonUnitalSubalgebra_le_of_matrix_units {A : Type*} [NonUnitalRing A] [Module F A]
    {n : ℕ} (B₁ B₂ : NonUnitalSubalgebra F A) (e₁ : B₁ ≃ₙₐ[F] Matrix (Fin n) (Fin n) F)
    (hgen : ∀ i j : Fin n, (e₁.symm (Matrix.single i j 1) : A) ∈ B₂) :
    B₁ ≤ B₂ := by
  intro x hx
  have hM : e₁ ⟨x, hx⟩ = ∑ i : Fin n, ∑ j : Fin n,
      (e₁ ⟨x, hx⟩) i j • Matrix.single i j (1 : F) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (e₁ ⟨x, hx⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext a b; simp [Matrix.single_apply]
  have h2 : (⟨x, hx⟩ : B₁) = e₁.symm (e₁ ⟨x, hx⟩) := (e₁.symm_apply_apply ⟨x, hx⟩).symm
  rw [hM] at h2
  have hval := congrArg (NonUnitalSubalgebraClass.subtype B₁) h2
  change x = NonUnitalSubalgebraClass.subtype B₁ (e₁.symm _) at hval
  have hmap : NonUnitalSubalgebraClass.subtype B₁
      (e₁.symm (∑ i : Fin n, ∑ j : Fin n, (e₁ ⟨x, hx⟩) i j • Matrix.single i j (1 : F))) =
      ∑ i : Fin n, ∑ j : Fin n,
        (e₁ ⟨x, hx⟩) i j • (e₁.symm (Matrix.single i j 1) : A) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]; rfl
  rw [hval, hmap]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ SMulMemClass.smul_mem _ (hgen i j)

/-- Any two non-unital matrix subalgebras of a non-unital locally matrix algebra `A` lie inside
a common larger non-unital matrix subalgebra `B₃ ≃ₙₐ[F] Matrix (Fin m) (Fin m) F`. -/
theorem IsNonUnitalLocallyMatrix.exists_common_nonUnitalMatrixSubalgebra {A : Type*}
    [NonUnitalRing A] [Module F A]
    (hA : IsNonUnitalLocallyMatrix F A) {n₁ n₂ : ℕ}
    (B₁ : NonUnitalSubalgebra F A) (e₁ : B₁ ≃ₙₐ[F] Matrix (Fin n₁) (Fin n₁) F)
    (B₂ : NonUnitalSubalgebra F A) (e₂ : B₂ ≃ₙₐ[F] Matrix (Fin n₂) (Fin n₂) F) :
    ∃ (m : ℕ) (_ : 0 < m) (B₃ : NonUnitalSubalgebra F A)
      (_ : B₃ ≃ₙₐ[F] Matrix (Fin m) (Fin m) F), B₁ ≤ B₃ ∧ B₂ ≤ B₃ := by
  classical
  let S₁ : Finset A := Finset.univ.image fun p : Fin n₁ × Fin n₁ ↦
    (e₁.symm (Matrix.single p.1 p.2 1) : A)
  let S₂ : Finset A := Finset.univ.image fun p : Fin n₂ × Fin n₂ ↦
    (e₂.symm (Matrix.single p.1 p.2 1) : A)
  obtain ⟨m, hm, B₃, hS, ⟨e₃⟩⟩ := hA (S₁ ∪ S₂)
  refine ⟨m, hm, B₃, e₃, nonUnitalSubalgebra_le_of_matrix_units B₁ B₃ e₁ fun i j ↦ ?_,
    nonUnitalSubalgebra_le_of_matrix_units B₂ B₃ e₂ fun i j ↦ ?_⟩
  · exact hS (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
  · exact hS (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))

end NonUnitalBasic

/-! ### 2. Corners of Non-Unital Locally Matrix Algebras -/

section NonUnitalCorner
variable {F : Type*} [Field F]

private noncomputable def cornerMatrixAlgEquiv {n : ℕ} {P : Matrix (Fin n) (Fin n) F}
    (hP : IsIdempotentElem P) :
    hP.Corner ≃ₐ[F] Matrix (Fin P.rank) (Fin P.rank) F := by
  classical
  let V := LinearMap.range P.mulVecLin
  let b : Module.Basis (Fin P.rank) F V :=
    (Module.finBasis F V).reindex (finCongr P.finrank_range_mulVecLin)
  have hP_fix : ∀ v : V, P *ᵥ (v : Fin n → F) = v.val := by
    rintro ⟨_, x, rfl⟩
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [Matrix.mulVec_mulVec, hP.eq]
  let proj : (Fin n → F) →ₗ[F] V :=
    { toFun := fun x ↦ ⟨P *ᵥ x, x, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add P x y)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul P c x) }
  let toEnd : hP.Corner →ₐ[F] Module.End F V :=
    { toFun := fun M ↦
        { toFun := fun v ↦ ⟨M.val *ᵥ v.val, by
            have hPM : P * M.val = M.val := hP.mul_corner_val M
            change M.val *ᵥ v.val ∈ LinearMap.range P.mulVecLin
            exact ⟨M.val *ᵥ v.val, by
              change P *ᵥ (M.val *ᵥ v.val) = M.val *ᵥ v.val
              rw [Matrix.mulVec_mulVec, hPM]⟩⟩
          map_add' := fun v w ↦ Subtype.ext (Matrix.mulVec_add M.val v.val w.val)
          map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul M.val c v.val) }
      map_one' := LinearMap.ext fun v ↦ Subtype.ext (hP_fix v)
      map_mul' := fun M N ↦ LinearMap.ext fun v ↦ Subtype.ext (by
        change (M.val * N.val) *ᵥ v.val = M.val *ᵥ (N.val *ᵥ v.val)
        exact (Matrix.mulVec_mulVec v.val M.val N.val).symm)
      map_zero' := LinearMap.ext fun v ↦ Subtype.ext (Matrix.zero_mulVec v.val)
      map_add' := fun M N ↦ LinearMap.ext fun v ↦ Subtype.ext (Matrix.add_mulVec M.val N.val v.val)
      commutes' := fun c ↦ LinearMap.ext fun v ↦ Subtype.ext (by
        change (c • P) *ᵥ v.val = c • v.val
        rw [Matrix.smul_mulVec, hP_fix v]) }
  let ofEnd : Module.End F V → hP.Corner := fun f ↦
    let f' : (Fin n → F) →ₗ[F] (Fin n → F) := V.subtype ∘ₗ f ∘ₗ proj
    let M : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' f'
    ⟨M, (Subsemigroup.mem_corner_iff hP).mpr ⟨by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul]
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, M, LinearMap.mulVecLin_toMatrix']
      exact hP_fix (f (proj x)), by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul]
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, M, LinearMap.mulVecLin_toMatrix']
      have hproj : proj (P *ᵥ x) = proj x := Subtype.ext (by
        change P *ᵥ (P *ᵥ x) = P *ᵥ x
        rw [Matrix.mulVec_mulVec, hP.eq])
      exact congrArg (fun v : V ↦ (f v).val) hproj⟩⟩
  have hleft : ∀ M : hP.Corner, ofEnd (toEnd M) = M := by
    intro M
    refine Subtype.ext (Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_))
    simp only [ofEnd, toEnd, Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix',
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk, proj]
    change M.val *ᵥ (P *ᵥ x) = M.val *ᵥ x
    rw [Matrix.mulVec_mulVec, hP.corner_val_mul M]
  have hright : ∀ f : Module.End F V, toEnd (ofEnd f) = f := by
    intro f; refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change (LinearMap.toMatrix' (V.subtype ∘ₗ f ∘ₗ proj)) *ᵥ v.val = (f v).val
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    exact congrArg (fun w : V ↦ (f w).val) (Subtype.ext (hP_fix v))
  let eEnd : hP.Corner ≃ₐ[F] Module.End F V :=
    { toFun := toEnd
      invFun := ofEnd
      left_inv := hleft
      right_inv := hright
      map_mul' := toEnd.map_mul
      map_add' := toEnd.map_add
      map_smul' := fun r M ↦ map_smul toEnd r M }
  exact eEnd.trans (LinearMap.toMatrixAlgEquiv b)

/-- Every nonzero idempotent corner `he.Corner` of a non-unital locally matrix `F`-algebra `A` is
a unital locally matrix `F`-algebra. -/
theorem IsNonUnitalLocallyMatrix.isLocallyMatrix_corner {A : Type*} [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hA : IsNonUnitalLocallyMatrix F A) {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    IsLocallyMatrix F he.Corner := by
  classical
  intro S
  obtain ⟨n, hn, B, hSB, ⟨φ⟩⟩ := hA (insert e (S.image Subtype.val))
  have heB : e ∈ B := hSB (Finset.mem_coe.mpr (Finset.mem_insert_self e _))
  let eB : B := ⟨e, heB⟩
  have heB_idem : IsIdempotentElem eB := Subtype.ext he.eq
  let P : Matrix (Fin n) (Fin n) F := φ eB
  have hP : IsIdempotentElem P := by
    rw [IsIdempotentElem, ← map_mul]
    exact congrArg φ heB_idem
  have hP0 : P ≠ 0 := fun h0 ↦ he0 (congrArg Subtype.val (φ.toRingEquiv.injective
    (h0.trans (map_zero φ).symm)))
  have hr_pos : 0 < P.rank := by
    by_contra hr0
    have hr0' : P.rank = 0 := Nat.eq_zero_of_not_pos hr0
    have hker : LinearMap.range P.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (P.finrank_range_mulVecLin.trans hr0')
    apply hP0; ext i j
    have hmem : P *ᵥ Pi.single j (1 : F) ∈ LinearMap.range P.mulVecLin := ⟨_, rfl⟩
    rw [hker, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congrFun hmem i
  let cornerHom : heB_idem.Corner →ₐ[F] he.Corner :=
    { toFun := fun x ↦ ⟨x.val.val, (Subsemigroup.mem_corner_iff he).mpr
        ⟨congrArg Subtype.val (heB_idem.mul_corner_val x),
         congrArg Subtype.val (heB_idem.corner_val_mul x)⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun r ↦ Subtype.ext (by
        change r • e = (algebraMap F he.Corner r).val
        rw [IsIdempotentElem.Corner.val_algebraMap]) }
  have hcornerHom_inj : Function.Injective cornerHom := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : he.Corner ↦ z.val) hxy))
  let φ_corner : heB_idem.Corner ≃ₐ[F] hP.Corner :=
    { toFun := fun x ↦ ⟨φ x.val, (Subsemigroup.mem_corner_iff hP).mpr
        ⟨by rw [← map_mul]; exact congrArg φ (heB_idem.mul_corner_val x),
         by rw [← map_mul]; exact congrArg φ (heB_idem.corner_val_mul x)⟩⟩
      invFun := fun M ↦ ⟨φ.symm M.val, (Subsemigroup.mem_corner_iff heB_idem).mpr
        ⟨φ.toRingEquiv.injective (by
          change φ (eB * φ.symm M.val) = φ (φ.symm M.val)
          have h1 : φ (φ.symm M.val) = M.val := φ.apply_symm_apply M.val
          rw [map_mul, h1]; exact hP.mul_corner_val M),
         φ.toRingEquiv.injective (by
          change φ (φ.symm M.val * eB) = φ (φ.symm M.val)
          have h1 : φ (φ.symm M.val) = M.val := φ.apply_symm_apply M.val
          rw [map_mul, h1]; exact hP.corner_val_mul M)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (φ.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (φ.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _)
      map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.val) }
  let e_fin : cornerHom.range ≃ₐ[F] Matrix (Fin P.rank) (Fin P.rank) F :=
    (AlgEquiv.ofInjective cornerHom hcornerHom_inj).symm.trans
      (φ_corner.trans (cornerMatrixAlgEquiv hP))
  refine ⟨P.rank, hr_pos, cornerHom.range, fun s hs ↦ ?_, ⟨e_fin⟩⟩
  have hsB : s.val ∈ B := hSB (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hs))))
  have hs_corner : (⟨s.val, hsB⟩ : B) ∈ Subsemigroup.corner eB :=
    (Subsemigroup.mem_corner_iff heB_idem).mpr
      ⟨Subtype.ext (he.mul_corner_val s), Subtype.ext (he.corner_val_mul s)⟩
  exact ⟨⟨⟨s.val, hsB⟩, hs_corner⟩, Subtype.ext rfl⟩

end NonUnitalCorner

/-! ### 3. Locally Matrix Structure and Countable Rank on `Matrix.FinSuppMatrix` -/

section FinSuppMatrixLocallyMatrix
variable {F : Type*} [Field F]

private noncomputable def matrixSubtypeEquiv {Λ A : Type*} [Ring A] [Algebra F A]
    {I : Finset Λ} {B : Subalgebra F A} {k : ℕ}
    (φ : B ≃ₐ[F] Matrix (Fin k) (Fin k) F) :
    Matrix I I B ≃ₙₐ[F] Matrix (Fin (I.card * k)) (Fin (I.card * k)) F := by
  classical
  let eI : I ≃ Fin I.card := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
  let eProd : I × Fin k ≃ Fin (I.card * k) :=
    (Equiv.prodCongr eI (Equiv.refl (Fin k))).trans finProdFinEquiv
  let b1 : Matrix I I B ≃ₐ[F] Matrix I I (Matrix (Fin k) (Fin k) F) := φ.mapMatrix
  let b2 : Matrix I I (Matrix (Fin k) (Fin k) F) ≃ₐ[F] Matrix (I × Fin k) (I × Fin k) F :=
    { toFun := fun M p q ↦ M p.1 q.1 p.2 q.2
      invFun := fun N i j a b ↦ N (i, a) (j, b)
      left_inv := fun M ↦ by ext i j a b; rfl
      right_inv := fun N ↦ by ext p q; rfl
      map_mul' := fun M₁ M₂ ↦ by
        ext p q
        change ((M₁ * M₂) p.1 q.1) p.2 q.2 =
          (Matrix.of (fun (r s : I × Fin k) ↦ M₁ r.1 s.1 r.2 s.2) *
            Matrix.of (fun (r s : I × Fin k) ↦ M₂ r.1 s.1 r.2 s.2)) p q
        rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e_alg : Matrix I I B ≃ₐ[F] Matrix (Fin (I.card * k)) (Fin (I.card * k)) F :=
    b1.trans (b2.trans (Matrix.reindexAlgEquiv F F eProd))
  exact { toRingEquiv := e_alg.toRingEquiv, map_smul' := fun r M ↦ map_smul e_alg r M }

/-- If `A` is a unital locally matrix `F`-algebra and `Λ` is nonempty, then the algebra
`Matrix.FinSuppMatrix Λ A` of finitely supported `Λ × Λ` matrices over `A` is non-unital locally
matrix over `F`. -/
theorem IsLocallyMatrix.isNonUnitalLocallyMatrix_finSuppMatrix {Λ A : Type*} [Nonempty Λ]
    [Ring A] [Algebra F A] (hA : IsLocallyMatrix F A) :
    IsNonUnitalLocallyMatrix F (Matrix.FinSuppMatrix Λ A) := by
  classical
  intro S
  obtain ⟨i₀⟩ := ‹Nonempty Λ›
  let I : Finset Λ := insert i₀ (S.biUnion fun M ↦ M.rowSupport ∪ M.colSupport)
  have hI_pos : 0 < I.card := Finset.card_pos.mpr ⟨i₀, Finset.mem_insert_self _ _⟩
  let E : Finset A := S.biUnion fun M ↦
    M.toFinsupp.support.image fun p ↦ M.entry p.1 p.2
  obtain ⟨k, hk, B, hEB, ⟨φ⟩⟩ := hA E
  let ofFun : Matrix I I B → Matrix.FinSuppMatrix Λ A := fun M ↦
    ∑ i : I, ∑ j : I, Matrix.FinSuppMatrix.single i.val j.val ((M i j : B) : A)
  have hof_entry : ∀ (M : Matrix I I B) (a b : Λ),
      (ofFun M).entry a b =
        if ha : a ∈ I then if hb : b ∈ I then ((M ⟨a, ha⟩ ⟨b, hb⟩ : B) : A) else 0 else 0 := by
    intro M a b
    dsimp only [ofFun]
    rw [Matrix.FinSuppMatrix.entry_sum]
    simp_rw [Matrix.FinSuppMatrix.entry_sum, Matrix.FinSuppMatrix.entry_single]
    by_cases ha : a ∈ I
    · by_cases hb : b ∈ I
      · simp only [ha, hb, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨a, ha⟩ : I)
          (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by
            simp [show i.val ≠ a from fun h ↦ hia (Subtype.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single (⟨b, hb⟩ : I)
          (fun j _ hjb ↦ by simp [show j.val ≠ b from fun h ↦ hjb (Subtype.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      · simp only [ha, hb, ↓reduceDIte]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hjne : j.val ≠ b := fun h ↦ hb (h ▸ j.property)
          simp [hjne]
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hine : i.val ≠ a := fun h ↦ ha (h ▸ i.property)
        simp [hine]
  have hof_col : ∀ M : Matrix I I B, (ofFun M).colSupport ⊆ I := by
    intro M b hb
    obtain ⟨a, ha⟩ := Matrix.FinSuppMatrix.mem_colSupport_iff.mp hb
    by_contra hbI
    exact ha (by rw [hof_entry]; by_cases haI : a ∈ I <;> simp [haI, hbI])
  let ofHom : Matrix I I B →ₙₐ[F] Matrix.FinSuppMatrix Λ A :=
    { toFun := ofFun
      map_zero' := by ext a b; rw [hof_entry]; simp
      map_add' := fun M N ↦ by
        ext a b
        simp only [Matrix.FinSuppMatrix.entry_add, hof_entry]
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb]
      map_mul' := fun M N ↦ by
        ext a b
        rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_colSupport_subset (hof_col M), hof_entry]
        by_cases ha : a ∈ I
        · by_cases hb : b ∈ I
          · simp only [ha, hb, ↓reduceDIte]
            change B.val ((M * N) ⟨a, ha⟩ ⟨b, hb⟩) =
              ∑ c ∈ I, (ofFun M).entry a c * (ofFun N).entry c b
            rw [Matrix.mul_apply, map_sum, ← Finset.sum_coe_sort I]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp [hof_entry, ha, hb, c.property]
          · simp only [ha, hb, ↓reduceDIte]
            refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
            by_cases hc : c ∈ I <;> simp [hof_entry, hb, hc]
        · simp only [ha, ↓reduceDIte]
          refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
          simp [hof_entry, ha]
      map_smul' := fun r M ↦ by
        ext a b
        simp only [Matrix.FinSuppMatrix.entry_smul, hof_entry]
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] }
  have hof_inj : Function.Injective ofHom := by
    intro M₁ M₂ hM
    ext i j
    have h := congrArg (fun X : Matrix.FinSuppMatrix Λ A ↦ X.entry i.val j.val) hM
    change (ofFun M₁).entry i.val j.val = (ofFun M₂).entry i.val j.val at h
    rw [hof_entry, hof_entry] at h
    simp only [i.property, j.property, ↓reduceDIte] at h
    exact h
  let Rng : NonUnitalSubalgebra F (Matrix.FinSuppMatrix Λ A) :=
    { carrier := Set.range ofHom
      mul_mem' := by rintro _ _ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩; exact ⟨M₁ * M₂, map_mul ofHom M₁ M₂⟩
      add_mem' := by rintro _ _ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩; exact ⟨M₁ + M₂, map_add ofHom M₁ M₂⟩
      zero_mem' := ⟨0, map_zero ofHom⟩
      smul_mem' := by rintro r _ ⟨M, rfl⟩; exact ⟨r • M, map_smul ofHom r M⟩ }
  have hS_sub : (S : Set (Matrix.FinSuppMatrix Λ A)) ⊆ Rng := by
    intro M hM
    have hMS : M ∈ S := Finset.mem_coe.mp hM
    let N : Matrix I I B := Matrix.of fun i j ↦ ⟨M.entry i.val j.val, by
      by_cases h0 : M.entry i.val j.val = 0
      · rw [h0]; exact zero_mem B
      · refine hEB (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨M, hMS, ?_⟩))
        exact Finset.mem_image.mpr ⟨(i.val, j.val), Finsupp.mem_support_iff.mpr h0, rfl⟩⟩
    refine ⟨N, ?_⟩
    ext a b
    change (ofFun N).entry a b = M.entry a b
    rw [hof_entry]
    by_cases ha : a ∈ I
    · by_cases hb : b ∈ I
      · simp [ha, hb, N]
      · simp only [ha, hb, ↓reduceDIte]
        refine (Matrix.FinSuppMatrix.entry_eq_zero_of_notMem_colSupport (fun hc ↦ hb ?_) a).symm
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨M, hMS, Finset.mem_union_right _ hc⟩)
    · simp only [ha, ↓reduceDIte]
      refine (Matrix.FinSuppMatrix.entry_eq_zero_of_notMem_rowSupport (fun hr ↦ ha ?_) b).symm
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨M, hMS, Finset.mem_union_left _ hr⟩)
  let g : Matrix I I B →ₙₐ[F] Rng :=
    { toFun := fun M ↦ ⟨ofHom M, M, rfl⟩
      map_zero' := Subtype.ext (map_zero ofHom)
      map_add' := fun M N ↦ Subtype.ext (map_add ofHom M N)
      map_mul' := fun M N ↦ Subtype.ext (map_mul ofHom M N)
      map_smul' := fun r M ↦ Subtype.ext (map_smul ofHom r M) }
  have hbij : Function.Bijective g := by
    refine ⟨fun M₁ M₂ h ↦ hof_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, M, rfl⟩
    exact ⟨M, rfl⟩
  let e : Matrix I I B ≃ Rng := Equiv.ofBijective g hbij
  have he_mul : ∀ x y, e (x * y) = e x * e y := fun _ _ ↦ map_mul g _ _
  have he_add : ∀ x y, e (x + y) = e x + e y := fun _ _ ↦ map_add g _ _
  have he_smul : ∀ (r : F) x, e (r • x) = r • e x := fun _ _ ↦ map_smul g _ _
  let eqRng : Rng ≃ₙₐ[F] Matrix I I B :=
    { toFun := e.symm
      invFun := e
      left_inv := e.right_inv
      right_inv := e.left_inv
      map_mul' := fun x y ↦ e.injective
        (by rw [e.apply_symm_apply, he_mul, e.apply_symm_apply, e.apply_symm_apply])
      map_add' := fun x y ↦ e.injective
        (by rw [e.apply_symm_apply, he_add, e.apply_symm_apply, e.apply_symm_apply])
      map_smul' := fun r x ↦ e.injective
        (by rw [e.apply_symm_apply, he_smul, e.apply_symm_apply]) }
  exact ⟨I.card * k, Nat.mul_pos hI_pos hk, Rng, hS_sub,
    ⟨eqRng.trans (matrixSubtypeEquiv φ)⟩⟩

end FinSuppMatrixLocallyMatrix

end Algebra

namespace Matrix.FinSuppMatrix

/-- If `Λ` is countable and `Module.rank F A ≤ ℵ₀`, then `Matrix.FinSuppMatrix Λ A` also has
dimension at most `ℵ₀` over `F`. -/
theorem rank_le_aleph0 {F : Type u} {Λ : Type w} {A : Type v}
    [Field F] [Countable Λ] [AddCommGroup A] [Module F A]
    (hA : Module.rank F A ≤ Cardinal.aleph0) :
    Module.rank F (FinSuppMatrix Λ A) ≤ Cardinal.aleph0 := by
  let e : FinSuppMatrix Λ A ≃ₗ[F] ((Λ × Λ) →₀ A) :=
    { toFun := toFinsupp
      invFun := mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.rank_eq, rank_finsupp]
  have h1 : Cardinal.lift.{v} (Cardinal.mk (Λ × Λ)) ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α := Λ × Λ)))
  have h2 : Cardinal.lift.{w} (Module.rank F A) ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hA
  exact (mul_le_mul' h1 h2).trans_eq Cardinal.aleph0_mul_aleph0

end Matrix.FinSuppMatrix

/-! ### 4. Countable-Rank Glimm Classification and Steinitz Realization -/

namespace Algebra

section FiniteAndCountableGlimm
variable {F : Type*} [Field F]

private theorem steinitzNumber_congr_of_algEquiv {A C : Type*} [Ring A] [Algebra F A]
    [Ring C] [Algebra F C] (e : A ≃ₐ[F] C) :
    steinitzNumber F A = steinitzNumber F C := by
  have hset : matrixDegreeSet F A = matrixDegreeSet F C := by
    ext d; simp only [mem_matrixDegreeSet]
    exact ⟨fun ⟨B, ⟨φ⟩⟩ ↦ ⟨B.map e.toAlgHom,
        ⟨(B.equivMapOfInjective e.toAlgHom e.injective).symm.trans φ⟩⟩,
      fun ⟨B, ⟨φ⟩⟩ ↦ ⟨B.map e.symm.toAlgHom,
        ⟨(B.equivMapOfInjective e.symm.toAlgHom e.symm.injective).symm.trans φ⟩⟩⟩
  rw [steinitzNumber_def, steinitzNumber_def, hset]

/-- Any unital locally matrix `F`-algebra `A` of rank `< ℵ₀` is isomorphic to a full matrix
algebra `Matrix (Fin n) (Fin n) F` for some `0 < n`. -/
theorem IsLocallyMatrix.algEquiv_matrix_of_rank_lt_aleph0 {A : Type*} [Ring A] [Algebra F A]
    (hA : IsLocallyMatrix F A) (hrA : Module.rank F A < Cardinal.aleph0) :
    ∃ (n : ℕ) (_ : 0 < n), Nonempty (A ≃ₐ[F] Matrix (Fin n) (Fin n) F) := by
  classical
  have : Module.Finite F A := Module.rank_lt_aleph0_iff.mp hrA
  let b := Module.finBasis F A
  let S : Finset A := Finset.univ.image b
  obtain ⟨n, hn, B, hSB, ⟨e⟩⟩ := hA S
  have hB_top : B = ⊤ := by
    rw [eq_top_iff]
    intro x
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hx]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
    exact hSB (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨n, hn, ⟨Subalgebra.topEquiv.symm.trans ((Subalgebra.equivOfEq ⊤ B hB_top.symm).trans e)⟩⟩

private theorem matrixSubalgebra_le_of_units {A : Type*} [Ring A] [Algebra F A]
    {n : ℕ} (B₁ B₂ : Subalgebra F A) (e₁ : B₁ ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (hgen : ∀ i j : Fin n, (e₁.symm (Matrix.single i j 1) : A) ∈ B₂) : B₁ ≤ B₂ := by
  intro x hx
  have hM : e₁ ⟨x, hx⟩ = ∑ i : Fin n, ∑ j : Fin n,
      (e₁ ⟨x, hx⟩) i j • Matrix.single i j (1 : F) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (e₁ ⟨x, hx⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext a b; simp [Matrix.single_apply]
  have h2 : (⟨x, hx⟩ : B₁) = e₁.symm (e₁ ⟨x, hx⟩) := (e₁.symm_apply_apply ⟨x, hx⟩).symm
  rw [hM] at h2
  have hval := congrArg B₁.val h2
  have hmap : B₁.val
      (e₁.symm (∑ i : Fin n, ∑ j : Fin n, (e₁ ⟨x, hx⟩) i j • Matrix.single i j (1 : F))) =
      ∑ i : Fin n, ∑ j : Fin n,
        (e₁ ⟨x, hx⟩) i j • (e₁.symm (Matrix.single i j 1) : A) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]; rfl
  change x = B₁.val (e₁.symm _) at hval
  rw [hval, hmap]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (hgen i j) _

/-- Any unital locally matrix `F`-algebra `A` whose Steinitz number equals `ofNat n` (`n : ℕ+`) is
isomorphic to `Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F`. -/
theorem IsLocallyMatrix.algEquiv_matrix_of_steinitzNumber_ofNat {A : Type*} [Ring A] [Algebra F A]
    (hA : IsLocallyMatrix F A) {n : ℕ+} (hst : steinitzNumber F A = TauCeti.Supernatural.ofNat n) :
    Nonempty (A ≃ₐ[F] Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F) := by
  classical
  have hd_dvd : ∀ d ∈ matrixDegreeSet F A, d ∣ n := fun d hd ↦ by
    refine TauCeti.Supernatural.ofNat_le_ofNat_iff.mp ?_
    rw [← hst, steinitzNumber_def]
    exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) d hd
  let S_deg : Finset ℕ := (Finset.Icc 1 (n : ℕ)).filter fun d ↦
    ∃ hd : 0 < d, (⟨d, hd⟩ : ℕ+) ∈ matrixDegreeSet F A
  have hS_ne : S_deg.Nonempty := by
    obtain ⟨d₀, hd₀_pos, B₀, _, ⟨e₀⟩⟩ := hA ∅
    have hd₀_mem : (⟨d₀, hd₀_pos⟩ : ℕ+) ∈ matrixDegreeSet F A := ⟨B₀, ⟨e₀⟩⟩
    have hd₀_le : d₀ ≤ (n : ℕ) :=
      Nat.le_of_dvd n.pos (PNat.dvd_iff.mp (hd_dvd ⟨d₀, hd₀_pos⟩ hd₀_mem))
    exact ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₀_pos, hd₀_le⟩, hd₀_pos, hd₀_mem⟩⟩
  let m := S_deg.max' hS_ne
  have hm_mem : m ∈ S_deg := S_deg.max'_mem hS_ne
  obtain ⟨_, hm_pos, hm_deg⟩ := Finset.mem_filter.mp hm_mem
  have hm_top : ∀ d ∈ matrixDegreeSet F A, d ∣ (⟨m, hm_pos⟩ : ℕ+) := by
    intro d hd
    obtain ⟨k, hk_deg, hm_dvd_k, hd_dvd_k⟩ :=
      IsLocallyMatrix.matrixDegreeSet_directed hA hm_deg hd
    have hk_le_n : (k : ℕ) ≤ (n : ℕ) :=
      Nat.le_of_dvd n.pos (PNat.dvd_iff.mp (hd_dvd k hk_deg))
    have hk_S : (k : ℕ) ∈ S_deg := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨k.pos, hk_le_n⟩, k.pos, hk_deg⟩
    have hk_le_m : (k : ℕ) ≤ m := S_deg.le_max' (k : ℕ) hk_S
    have hm_le_k : m ≤ (k : ℕ) := Nat.le_of_dvd k.pos (PNat.dvd_iff.mp hm_dvd_k)
    have hkm : k = ⟨m, hm_pos⟩ := Subtype.ext (le_antisymm hk_le_m hm_le_k)
    exact hkm ▸ hd_dvd_k
  have hst_m : steinitzNumber F A = TauCeti.Supernatural.ofNat ⟨m, hm_pos⟩ := by
    refine le_antisymm ?_ ?_
    · rw [steinitzNumber_def]
      exact iSup₂_le fun d hd ↦ TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr (hm_top d hd)
    · rw [steinitzNumber_def]
      exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) ⟨m, hm_pos⟩ hm_deg
  have hmn : (⟨m, hm_pos⟩ : ℕ+) = n := TauCeti.Supernatural.ofNat_injective (hst_m.symm.trans hst)
  have hn_deg : n ∈ matrixDegreeSet F A := hmn ▸ hm_deg
  rcases hn_deg with ⟨B, ⟨e⟩⟩
  have hB_top : B = ⊤ := by
    rw [eq_top_iff]
    intro x
    let S_x : Finset A := insert x (Finset.univ.image fun p : Fin (n : ℕ) × Fin (n : ℕ) ↦
      (e.symm (Matrix.single p.1 p.2 1) : A))
    obtain ⟨k, hk, B₁, hS₁, ⟨e₁⟩⟩ := hA S_x
    have hBB₁ : B ≤ B₁ := matrixSubalgebra_le_of_units B B₁ e fun i j ↦
      hS₁ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
    let ι : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F →ₐ[F] Matrix (Fin k) (Fin k) F :=
      e₁.toAlgHom.comp ((Subalgebra.inclusion hBB₁).comp e.symm.toAlgHom)
    obtain ⟨q, _, hmul, _, _⟩ := Matrix.exists_conj_kronecker_one_of_algHom n.pos hk ι
    have hk_le_n : k ≤ (n : ℕ) :=
      Nat.le_of_dvd n.pos (PNat.dvd_iff.mp (hd_dvd ⟨k, hk⟩ ⟨B₁, ⟨e₁⟩⟩))
    have hnk : (n : ℕ) ≤ k := Nat.le_of_dvd hk ⟨q, hmul⟩
    have hk_eq : k = (n : ℕ) := le_antisymm hk_le_n hnk
    have : Module.Finite F B₁ := Module.Finite.equiv e₁.symm.toLinearEquiv
    have : Module.Finite F (Subalgebra.toSubmodule B₁) := this
    have hdimB : Module.finrank F (Subalgebra.toSubmodule B) = (n : ℕ) * (n : ℕ) := by
      rw [Subalgebra.finrank_toSubmodule, (e.toLinearEquiv).finrank_eq,
        Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have hdimB₁ : Module.finrank F (Subalgebra.toSubmodule B₁) = (n : ℕ) * (n : ℕ) := by
      rw [Subalgebra.finrank_toSubmodule, (e₁.toLinearEquiv).finrank_eq,
        Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, hk_eq]
    have hsub_eq : Subalgebra.toSubmodule B = Subalgebra.toSubmodule B₁ :=
      Submodule.eq_of_le_of_finrank_eq hBB₁ (hdimB.trans hdimB₁.symm)
    have hxB₁ : x ∈ B₁ := hS₁ (Finset.mem_coe.mpr (Finset.mem_insert_self x _))
    exact show x ∈ Subalgebra.toSubmodule B from hsub_eq ▸ hxB₁
  exact ⟨Subalgebra.topEquiv.symm.trans ((Subalgebra.equivOfEq ⊤ B hB_top.symm).trans e)⟩

/-- **Countable-rank Glimm classification**: two unital locally matrix `F`-algebras `A` and `B`
with `Module.rank F A ≤ ℵ₀` and `Module.rank F B ≤ ℵ₀` are isomorphic as `F`-algebras if and
only if `Algebra.steinitzNumber F A = Algebra.steinitzNumber F B`. -/
theorem isLocallyMatrix_algEquiv_of_rank_le_aleph0 {A B : Type*} [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (hA : IsLocallyMatrix F A) (hB : IsLocallyMatrix F B)
    (hrA : Module.rank F A ≤ Cardinal.aleph0) (hrB : Module.rank F B ≤ Cardinal.aleph0) :
    Nonempty (A ≃ₐ[F] B) ↔ steinitzNumber F A = steinitzNumber F B := by
  refine ⟨fun ⟨e⟩ ↦ steinitzNumber_congr_of_algEquiv e, fun hst ↦ ?_⟩
  rcases lt_or_eq_of_le hrA with hrA_lt | hrA_eq
  · obtain ⟨n, hn, ⟨eA⟩⟩ := IsLocallyMatrix.algEquiv_matrix_of_rank_lt_aleph0 hA hrA_lt
    have hstA : steinitzNumber F A = TauCeti.Supernatural.ofNat ⟨n, hn⟩ :=
      (steinitzNumber_congr_of_algEquiv eA).trans (steinitzNumber_matrix F hn)
    obtain ⟨eB⟩ := IsLocallyMatrix.algEquiv_matrix_of_steinitzNumber_ofNat hB (hst.symm.trans hstA)
    exact ⟨eA.trans eB.symm⟩
  · have hrB_eq : Module.rank F B = Cardinal.aleph0 := by
      rcases lt_or_eq_of_le hrB with hrB_lt | hrB_eq
      · obtain ⟨n, hn, ⟨eB⟩⟩ := IsLocallyMatrix.algEquiv_matrix_of_rank_lt_aleph0 hB hrB_lt
        have hstB : steinitzNumber F B = TauCeti.Supernatural.ofNat ⟨n, hn⟩ :=
          (steinitzNumber_congr_of_algEquiv eB).trans (steinitzNumber_matrix F hn)
        obtain ⟨eA⟩ := IsLocallyMatrix.algEquiv_matrix_of_steinitzNumber_ofNat hA (hst.trans hstB)
        have : Module.Finite F A := Module.Finite.equiv eA.symm.toLinearEquiv
        exact absurd hrA_eq (Module.rank_lt_aleph0 F A).ne
      · exact hrB_eq
    exact isLocallyMatrix_algEquiv_of_countable_rank hA hB hrA_eq hrB_eq hst

end FiniteAndCountableGlimm

/-! ### 5. Explicit Steinitz Realization -/

section SteinitzRealization

private noncomputable def primeEnum : ℕ → Nat.Primes :=
  Classical.choose (exists_surjective_nat Nat.Primes)

private theorem primeEnum_surjective : Function.Surjective primeEnum :=
  Classical.choose_spec (exists_surjective_nat Nat.Primes)

private noncomputable def primePrefix (n : ℕ) : Finset Nat.Primes :=
  (Finset.range n).image primeEnum

private theorem primePrefix_mono : Monotone primePrefix := by
  intro m n hmn p hp
  rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
  exact Finset.mem_image_of_mem _
    (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn))

private def truncExp (s : TauCeti.Supernatural) (p : Nat.Primes) (n : ℕ) : ℕ :=
  match s p with
  | ⊤ => n
  | (m : ℕ) => min m n

private theorem truncExp_mono (s : TauCeti.Supernatural) (p : Nat.Primes) :
    Monotone (truncExp s p) := by
  intro m n hmn
  dsimp only [truncExp]
  cases h : s p with
  | top => exact hmn
  | coe k => exact min_le_min_left k hmn

private theorem truncExp_le (s : TauCeti.Supernatural) (p : Nat.Primes) (n : ℕ) :
    (truncExp s p n : ℕ∞) ≤ s p := by
  dsimp only [truncExp]
  cases h : s p with
  | top => exact le_top
  | coe k => exact Nat.cast_le.mpr (min_le_left k n)

private noncomputable def seqDegreeVal (s : TauCeti.Supernatural) (n : ℕ) : ℕ :=
  ∏ p ∈ primePrefix n, (p : ℕ) ^ truncExp s p n

private theorem seqDegreeVal_pos (s : TauCeti.Supernatural) (n : ℕ) :
    0 < seqDegreeVal s n :=
  Finset.prod_pos fun p _ ↦ pow_pos p.property.pos _

private noncomputable def seqDegree (s : TauCeti.Supernatural) (n : ℕ) : ℕ+ :=
  ⟨seqDegreeVal s n, seqDegreeVal_pos s n⟩

private theorem seqDegree_dvd_of_le (s : TauCeti.Supernatural) {i j : ℕ} (hij : i ≤ j) :
    (seqDegree s i : ℕ) ∣ (seqDegree s j : ℕ) := by
  classical
  change seqDegreeVal s i ∣ seqDegreeVal s j
  dsimp only [seqDegreeVal]
  have h1 : (∏ p ∈ primePrefix i, (p : ℕ) ^ truncExp s p i) ∣
      (∏ p ∈ primePrefix i, (p : ℕ) ^ truncExp s p j) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ Nat.pow_dvd_pow (p : ℕ) (truncExp_mono s p hij)
  have h2 : (∏ p ∈ primePrefix i, (p : ℕ) ^ truncExp s p j) ∣
      (∏ p ∈ primePrefix j, (p : ℕ) ^ truncExp s p j) := by
    rw [← Finset.prod_sdiff (primePrefix_mono hij)]
    exact dvd_mul_left _ _
  exact h1.trans h2

private theorem ofNat_pow_prime (p : Nat.Primes) (k : ℕ) :
    TauCeti.Supernatural.ofNat ⟨(p : ℕ) ^ k, pow_pos p.property.pos k⟩ =
      TauCeti.Supernatural.primePower p k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, TauCeti.Supernatural.primePower_zero, ← TauCeti.Supernatural.ofNat_one]
    congr 1
  | succ k ih =>
    let a : ℕ+ := ⟨(p : ℕ) ^ k, pow_pos p.property.pos k⟩
    let b : ℕ+ := ⟨(p : ℕ), p.property.pos⟩
    have hmul : (⟨(p : ℕ) ^ (k + 1), pow_pos p.property.pos (k + 1)⟩ : ℕ+) = a * b :=
      Subtype.ext (pow_succ (p : ℕ) k)
    rw [hmul, TauCeti.Supernatural.ofNat_mul, ih, Nat.cast_add, Nat.cast_one,
      TauCeti.Supernatural.primePower_add]
    congr 1
    ext q
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization]
    by_cases hqp : q = p
    · subst hqp
      rw [TauCeti.Supernatural.primePower_apply_self]
      simp [b, q.property.factorization]
    · rw [TauCeti.Supernatural.primePower_apply_of_ne hqp]
      have hne : (q : ℕ) ≠ (p : ℕ) := fun h ↦ hqp (Subtype.ext h)
      simp [b, p.property.factorization, hne.symm]

private theorem ofNat_seqDegree_apply (s : TauCeti.Supernatural) (n : ℕ) (q : Nat.Primes) :
    TauCeti.Supernatural.ofNat (seqDegree s n) q =
      if q ∈ primePrefix n then (truncExp s q n : ℕ∞) else 0 := by
  classical
  have hprod : ∀ T : Finset Nat.Primes,
      TauCeti.Supernatural.ofNat
          ⟨∏ p ∈ T, (p : ℕ) ^ truncExp s p n, Finset.prod_pos fun p _ ↦ pow_pos p.property.pos _⟩ =
        ∏ p ∈ T, TauCeti.Supernatural.primePower p (truncExp s p n) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have h1 : (⟨∏ p ∈ (∅ : Finset Nat.Primes), (p : ℕ) ^ truncExp s p n,
          Finset.prod_pos fun p _ ↦ pow_pos p.property.pos _⟩ : ℕ+) = (1 : ℕ+) :=
        PNat.eq (Finset.prod_empty (f := fun p : Nat.Primes ↦ (p : ℕ) ^ truncExp s p n))
      rw [h1, TauCeti.Supernatural.ofNat_one, Finset.prod_empty]
    | @insert p T hp ih =>
      let a : ℕ+ := ⟨(p : ℕ) ^ truncExp s p n, pow_pos p.property.pos _⟩
      let b : ℕ+ := ⟨∏ x ∈ T,
          (x : ℕ) ^ truncExp s x n, Finset.prod_pos fun x _ ↦ pow_pos x.property.pos _⟩
      have hmul : (⟨∏ x ∈ insert p T, (x : ℕ) ^ truncExp s x n,
          Finset.prod_pos fun x _ ↦ pow_pos x.property.pos _⟩ : ℕ+) = a * b :=
        Subtype.ext (Finset.prod_insert hp)
      rw [hmul, TauCeti.Supernatural.ofNat_mul, ofNat_pow_prime, ih, Finset.prod_insert hp]
  have hseq : TauCeti.Supernatural.ofNat (seqDegree s n) =
      ∏ p ∈ primePrefix n, TauCeti.Supernatural.primePower p (truncExp s p n) :=
    hprod (primePrefix n)
  rw [hseq]
  clear hprod hseq
  induction primePrefix n using Finset.induction with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, TauCeti.Supernatural.mul_apply, ih]
    by_cases hqp : q = p
    · subst hqp
      simp [TauCeti.Supernatural.primePower_apply_self, hp]
    · simp only [Finset.mem_insert, hqp, false_or]
      rw [TauCeti.Supernatural.primePower_apply_of_ne hqp, zero_add]

private theorem ofNat_seqDegree_le (s : TauCeti.Supernatural) (n : ℕ) :
    TauCeti.Supernatural.ofNat (seqDegree s n) ≤ s := fun q ↦ by
  rw [ofNat_seqDegree_apply]
  split_ifs
  · exact truncExp_le s q n
  · exact bot_le

private theorem div_mod_dvd_iff {a b n m : ℕ} (hn : 0 < n) (hnm : n ∣ m) :
    (a / m = b / m ∧ (a % m) / n = (b % m) / n) ↔ a / n = b / n := by
  rcases hnm with ⟨q, rfl⟩
  have hdiv : ∀ x : ℕ, x / (n * q) = (x / n) / q := fun x ↦ (Nat.div_div_eq_div_mul x n q).symm
  have hmod : ∀ x : ℕ, (x % (n * q)) / n = (x / n) % q := by
    intro x
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have h1 : x = n * ((x / n) % q) + x % n + n * q * ((x / n) / q) := by
        have hx1 := (Nat.div_add_mod x n).symm
        have hx2 := (Nat.div_add_mod (x / n) q).symm
        calc x = n * (x / n) + x % n := hx1
          _ = n * (q * ((x / n) / q) + (x / n) % q) + x % n := by nth_rw 1 [hx2]
          _ = n * ((x / n) % q) + x % n + n * q * ((x / n) / q) := by ring
      have hlt : n * ((x / n) % q) + x % n < n * q := by
        have hm1 : (x / n) % q + 1 ≤ q := Nat.mod_lt _ hq
        have hm2 : x % n < n := Nat.mod_lt _ hn
        nlinarith
      have hmod_eq : x % (n * q) = n * ((x / n) % q) + x % n := by
        conv_lhs => rw [h1]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hmod_eq, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt x hn), add_zero]
  rw [hdiv a, hdiv b, hmod a, hmod b]
  constructor
  · rintro ⟨hd, hm⟩
    rw [← Nat.div_add_mod (a / n) q, ← Nat.div_add_mod (b / n) q, hd, hm]
  · intro h; simp [h]

private def blockDiagMap (F : Type*) [Zero F] (n m : ℕ) (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun a b ↦
    if a.val / n = b.val / n then
      M ⟨a.val % n, Nat.mod_lt _ hn⟩ ⟨b.val % n, Nat.mod_lt _ hn⟩
    else 0

private theorem blockDiagMap_self {F : Type*} [Zero F] {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) F) : blockDiagMap F n n hn M = M := by
  ext a b
  simp [blockDiagMap, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

private theorem blockDiagMap_comp {F : Type*} [Zero F] {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ∣ m) (M : Matrix (Fin n) (Fin n) F) :
    blockDiagMap F m k hm (blockDiagMap F n m hn M) = blockDiagMap F n k hn M := by
  ext a b
  simp only [blockDiagMap, Matrix.of_apply]
  by_cases hm_eq : a.val / m = b.val / m
  · simp only [hm_eq, ↓reduceIte]
    by_cases hn_eq : (a.val % m) / n = (b.val % m) / n
    · have hfin : a.val / n = b.val / n := (div_mod_dvd_iff hn hnm).mp ⟨hm_eq, hn_eq⟩
      simp only [hn_eq, hfin, ↓reduceIte]
      simp_rw [Nat.mod_mod_of_dvd _ hnm]
    · have hfin : a.val / n ≠ b.val / n := fun h ↦ hn_eq ((div_mod_dvd_iff hn hnm).mpr h).2
      simp [hn_eq, hfin]
  · have hfin : a.val / n ≠ b.val / n := fun h ↦ hm_eq ((div_mod_dvd_iff hn hnm).mpr h).1
    simp [hm_eq, hfin]

private theorem blockDiagMap_injective {F : Type*} [Zero F] {n m : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    Function.Injective (blockDiagMap F n m hn) := by
  intro M N hMN
  ext i j
  have h := congrFun (congrFun hMN (Fin.castLE hle i)) (Fin.castLE hle j)
  have hi_lt : (Fin.castLE hle i).val < n := i.isLt
  have hj_lt : (Fin.castLE hle j).val < n := j.isLt
  simp only [blockDiagMap, Matrix.of_apply, Nat.div_eq_of_lt hi_lt, Nat.div_eq_of_lt hj_lt,
    ↓reduceIte, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at h
  exact h

private noncomputable def blockDiagAlgHom (F : Type*) [Field F] {n m : ℕ} (hn : 0 < n)
    (hnm : n ∣ m) : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F where
  toFun := blockDiagMap F n m hn
  map_one' := by
    ext a b
    simp only [blockDiagMap, Matrix.of_apply, Matrix.one_apply]
    by_cases hdiv : a.val / n = b.val / n
    · simp only [hdiv, ↓reduceIte, Fin.ext_iff]
      by_cases hmod : a.val % n = b.val % n
      · have hab : a.val = b.val := by
          rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, hdiv, hmod]
        simp [hab]
      · have hab : a.val ≠ b.val := fun h ↦ hmod (congrArg (· % n) h)
        simp [hmod, hab]
    · have hab : a ≠ b := fun h ↦ hdiv (congrArg (fun x : Fin m ↦ x.val / n) h)
      simp [hdiv, hab]
  map_mul' M₁ M₂ := by
    ext a b
    simp only [blockDiagMap, Matrix.of_apply, Matrix.mul_apply]
    by_cases hdiv : a.val / n = b.val / n
    · simp only [hdiv, ↓reduceIte]
      rcases hnm with ⟨k, hmk⟩
      have hq_lt : a.val / n < k := by
        rw [Nat.div_lt_iff_lt_mul hn]
        calc a.val < m := a.isLt
          _ = n * k := hmk
          _ = k * n := Nat.mul_comm n k
      have hblock_bound : ∀ r : Fin n, (a.val / n) * n + r.val < m := fun r ↦ by
        calc (a.val / n) * n + r.val < (a.val / n) * n + n := Nat.add_lt_add_left r.isLt _
          _ = (a.val / n + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n hq_lt
          _ = n * k := Nat.mul_comm k n
          _ = m := hmk.symm
      let f : Fin n → Fin m := fun r ↦ ⟨(a.val / n) * n + r.val, hblock_bound r⟩
      have hsum_eq :
          (∑ x : Fin m,
            (if b.val / n = x.val / n then
              M₁ ⟨a.val % n, Nat.mod_lt _ hn⟩ ⟨x.val % n, Nat.mod_lt _ hn⟩ else 0) *
            (if x.val / n = b.val / n then
              M₂ ⟨x.val % n, Nat.mod_lt _ hn⟩ ⟨b.val % n, Nat.mod_lt _ hn⟩ else 0)) =
          ∑ x : Fin m,
            if x.val / n = a.val / n then
              M₁ ⟨a.val % n, Nat.mod_lt _ hn⟩ ⟨x.val % n, Nat.mod_lt _ hn⟩ *
              M₂ ⟨x.val % n, Nat.mod_lt _ hn⟩ ⟨b.val % n, Nat.mod_lt _ hn⟩
            else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c.val / n = a.val / n
        · simp [hc, hdiv]
        · have hcb : c.val / n ≠ b.val / n := fun h ↦ hc (h.trans hdiv.symm)
          simp [hc, hcb, hcb.symm]
      rw [hsum_eq, ← Finset.sum_filter (p := fun c : Fin m ↦ c.val / n = a.val / n) (s :=
          Finset.univ)]
      refine Finset.sum_nbij' (s := Finset.univ)
        (t := Finset.univ.filter (fun c : Fin m ↦ c.val / n = a.val / n))
        f (fun c ↦ ⟨c.val % n, Nat.mod_lt _ hn⟩)
        (fun r _ ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [f]
          rw [mul_comm (a.val / n) n, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero])
        (fun c _ ↦ Finset.mem_univ _)
        (fun r _ ↦ Fin.ext (by
          dsimp only [f]
          rw [mul_comm (a.val / n) n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))
        (fun c hc ↦ Fin.ext (by
          have hc_eq : c.val / n = a.val / n := (Finset.mem_filter.mp hc).2
          dsimp only [f]
          rw [← hc_eq, mul_comm (c.val / n) n, Nat.div_add_mod]))
        (fun r _ ↦ by
          have hr : (f r).val % n = r.val := by
            dsimp only [f]
            rw [mul_comm (a.val / n) n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          congr 2 <;> exact (Fin.ext hr).symm)
    · simp only [hdiv, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
      by_cases hac : a.val / n = c.val / n
      · have hcb : c.val / n ≠ b.val / n := fun h ↦ hdiv (hac.trans h)
        simp [hcb]
      · simp [hac]
  map_zero' := by ext a b; simp [blockDiagMap]
  map_add' M₁ M₂ := by
    ext a b
    simp only [blockDiagMap, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  commutes' c := by
    ext a b
    simp only [blockDiagMap, Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hdiv : a.val / n = b.val / n
    · simp only [hdiv, ↓reduceIte, Fin.ext_iff]
      by_cases hmod : a.val % n = b.val % n
      · have hab : a.val = b.val := by
          rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, hdiv, hmod]
        simp [hab]
      · have hab : a.val ≠ b.val := fun h ↦ hmod (congrArg (· % n) h)
        simp [hmod, hab]
    · have hab : a ≠ b := fun h ↦ hdiv (congrArg (fun x : Fin m ↦ x.val / n) h)
      simp [hdiv, hab]

private abbrev steinitzFamily (F : Type u) (s : TauCeti.Supernatural) (i : ℕ) : Type u :=
  Matrix (Fin (seqDegree s i : ℕ)) (Fin (seqDegree s i : ℕ)) F

private noncomputable def steinitzSystemMap (F : Type u) [Field F] (s : TauCeti.Supernatural)
    ⦃i j : ℕ⦄ (hij : i ≤ j) :
    steinitzFamily F s i →ₐ[F] steinitzFamily F s j :=
  blockDiagAlgHom F (seqDegree s i).pos (seqDegree_dvd_of_le s hij)

private instance instDirectedSystemSteinitz (F : Type u) [Field F]
    (s : TauCeti.Supernatural) :
    DirectedSystem (steinitzFamily F s) (fun _ _ hij ↦ steinitzSystemMap F s hij) where
  map_self _ M := blockDiagMap_self (seqDegree s _).pos M
  map_map := fun {_ _ _} hij _ M ↦
    blockDiagMap_comp (seqDegree s _).pos (seqDegree s _).pos (seqDegree_dvd_of_le s hij) M

/-- Explicit countable-dimensional unital locally matrix `F`-algebra whose Steinitz number
equals `s`, built as a direct limit of full matrix algebras with block-diagonal embeddings. -/
noncomputable def steinitzLocallyMatrixAlgebra (F : Type u) [Field F]
    (s : TauCeti.Supernatural) : Type u :=
  DirectLimit (steinitzFamily F s) (fun _ _ hij ↦ steinitzSystemMap F s hij)

@[no_expose] noncomputable instance instRingSteinitzLocallyMatrixAlgebra
    (F : Type u) [Field F] (s : TauCeti.Supernatural) :
    Ring (steinitzLocallyMatrixAlgebra F s) :=
  inferInstanceAs (Ring
    (DirectLimit (steinitzFamily F s) (fun _ _ hij ↦ steinitzSystemMap F s hij)))

@[no_expose] noncomputable instance instAlgebraSteinitzLocallyMatrixAlgebra
    (F : Type u) [Field F] (s : TauCeti.Supernatural) :
    Algebra F (steinitzLocallyMatrixAlgebra F s) :=
  inferInstanceAs (Algebra F
    (DirectLimit (steinitzFamily F s) (fun _ _ hij ↦ steinitzSystemMap F s hij)))

private noncomputable def steinitzStageHom (F : Type u) [Field F] (s : TauCeti.Supernatural)
    (i : ℕ) : steinitzFamily F s i →ₐ[F] steinitzLocallyMatrixAlgebra F s :=
  DirectLimit.Algebra.of (steinitzFamily F s) (fun _ _ hij ↦ steinitzSystemMap F s hij) i

private theorem steinitzStageHom_injective (F : Type u) [Field F] (s : TauCeti.Supernatural)
    (i : ℕ) : Function.Injective (steinitzStageHom F s i) :=
  DirectLimit.mk_injective (f := fun _ _ hij ↦ steinitzSystemMap F s hij)
    (fun j k hjk ↦ blockDiagMap_injective (seqDegree s j).pos
      (Nat.le_of_dvd (seqDegree s k).pos (seqDegree_dvd_of_le s hjk))) i

private theorem exists_stage_mem_of_finset {F : Type u} [Field F] {s : TauCeti.Supernatural}
    (T : Finset (steinitzLocallyMatrixAlgebra F s)) :
    ∃ N : ℕ, (T : Set (steinitzLocallyMatrixAlgebra F s)) ⊆ (steinitzStageHom F s N).range := by
  classical
  have hsingle : ∀ x : steinitzLocallyMatrixAlgebra F s,
      ∃ i, x ∈ (steinitzStageHom F s i).range := fun x ↦ by
    obtain ⟨i, M, hM⟩ := DirectLimit.exists_eq_mk
      (f := fun _ _ hij ↦ steinitzSystemMap F s hij) x
    exact ⟨i, M, hM.symm⟩
  have hmono : ∀ {i j : ℕ}, i ≤ j →
      (steinitzStageHom F s i).range ≤ (steinitzStageHom F s j).range := by
    rintro i j hij _ ⟨M, rfl⟩
    refine ⟨steinitzSystemMap F s hij M, ?_⟩
    exact DirectLimit.Algebra.of_f (hij := hij) (x := M)
  choose idx hidx using hsingle
  refine ⟨T.sup idx, fun x hx ↦ ?_⟩
  exact hmono (Finset.le_sup (Finset.mem_coe.mp hx)) (hidx x)

/-- `Algebra.steinitzLocallyMatrixAlgebra F s` is a unital locally matrix `F`-algebra. -/
theorem isLocallyMatrix_steinitzLocallyMatrixAlgebra (F : Type u) [Field F]
    (s : TauCeti.Supernatural) :
    IsLocallyMatrix F (steinitzLocallyMatrixAlgebra F s) := by
  intro T
  obtain ⟨N, hT⟩ := exists_stage_mem_of_finset T
  let φ := steinitzStageHom F s N
  exact ⟨(seqDegree s N : ℕ), (seqDegree s N).pos, φ.range, hT,
    ⟨(AlgEquiv.ofInjective φ (steinitzStageHom_injective F s N)).symm⟩⟩

/-- `Algebra.steinitzLocallyMatrixAlgebra F s` has `F`-dimension at most `ℵ₀`. -/
theorem rank_steinitzLocallyMatrixAlgebra_le_aleph0 (F : Type u) [Field F]
    (s : TauCeti.Supernatural) :
    Module.rank F (steinitzLocallyMatrixAlgebra F s) ≤ Cardinal.aleph0 := by
  let gen : (Σ i : ℕ, Fin (seqDegree s i : ℕ) × Fin (seqDegree s i : ℕ)) →
      steinitzLocallyMatrixAlgebra F s :=
    fun t ↦ steinitzStageHom F s t.1 (Matrix.single t.2.1 t.2.2 (1 : F))
  have hspan : Submodule.span F (Set.range gen) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨i, M, hM_eq⟩ := DirectLimit.exists_eq_mk
      (f := fun _ _ hij ↦ steinitzSystemMap F s hij) x
    have hx_eq : x = steinitzStageHom F s i M := hM_eq
    have hM : M = ∑ a : Fin (seqDegree s i : ℕ), ∑ b : Fin (seqDegree s i : ℕ),
        M a b • Matrix.single a b (1 : F) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ext u v; simp [Matrix.single_apply]
    rw [hx_eq, hM, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, b⟩, rfl⟩)
  have hcard : Cardinal.mk (Set.range gen) ≤ Cardinal.aleph0 := by
    have h1 : Cardinal.mk (Set.range gen) ≤
        Cardinal.lift.{u}
          (Cardinal.mk (Σ i : ℕ, Fin (seqDegree s i : ℕ) × Fin (seqDegree s i : ℕ))) := by
      simpa only [Cardinal.lift_uzero] using (Cardinal.mk_range_le_lift (f := gen))
    have h2 : Cardinal.lift.{u}
          (Cardinal.mk (Σ i : ℕ, Fin (seqDegree s i : ℕ) × Fin (seqDegree s i : ℕ))) ≤
        Cardinal.aleph0 := by
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr
        (Cardinal.mk_le_aleph0 (α := Σ i : ℕ, Fin (seqDegree s i : ℕ) × Fin (seqDegree s i : ℕ)))
    exact h1.trans h2
  calc
    Module.rank F (steinitzLocallyMatrixAlgebra F s)
      = Module.rank F (⊤ : Submodule F (steinitzLocallyMatrixAlgebra F s)) :=
        (Submodule.topEquiv.rank_eq).symm
    _ = Module.rank F (Submodule.span F (Set.range gen)) := by rw [hspan]
    _ ≤ Cardinal.mk (Set.range gen) := rank_span_le _
    _ ≤ Cardinal.aleph0 := hcard

/-- The Steinitz number of `Algebra.steinitzLocallyMatrixAlgebra F s` equals `s`. -/
theorem steinitzNumber_steinitzLocallyMatrixAlgebra (F : Type u) [Field F]
    (s : TauCeti.Supernatural) :
    steinitzNumber F (steinitzLocallyMatrixAlgebra F s) = s := by
  classical
  refine le_antisymm ?_ ?_
  · rw [steinitzNumber_def]
    refine iSup₂_le fun m ⟨B, ⟨e⟩⟩ ↦ ?_
    let S_B : Finset (steinitzLocallyMatrixAlgebra F s) :=
      Finset.univ.image fun p : Fin (m : ℕ) × Fin (m : ℕ) ↦
        (e.symm (Matrix.single p.1 p.2 1) : steinitzLocallyMatrixAlgebra F s)
    obtain ⟨N, hSN⟩ := exists_stage_mem_of_finset S_B
    let φ := steinitzStageHom F s N
    have hB_le : B ≤ φ.range := matrixSubalgebra_le_of_units B φ.range e fun i j ↦
      hSN (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
    let eN : φ.range ≃ₐ[F] Matrix (Fin (seqDegree s N : ℕ)) (Fin (seqDegree s N : ℕ)) F :=
      (AlgEquiv.ofInjective φ (steinitzStageHom_injective F s N)).symm
    let ι : Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F →ₐ[F]
        Matrix (Fin (seqDegree s N : ℕ)) (Fin (seqDegree s N : ℕ)) F :=
      eN.toAlgHom.comp ((Subalgebra.inclusion hB_le).comp e.symm.toAlgHom)
    obtain ⟨q, _, hmul, _, _⟩ :=
      Matrix.exists_conj_kronecker_one_of_algHom m.pos (seqDegree s N).pos ι
    have hdvd : m ∣ seqDegree s N := PNat.dvd_iff.mpr ⟨q, hmul⟩
    exact (TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr hdvd).trans (ofNat_seqDegree_le s N)
  · intro q
    by_cases htop : s q = ⊤
    · rw [htop]
      refine le_of_forall_lt fun c hc ↦ ?_
      rcases c with _ | k
      · exact False.elim (lt_irrefl ⊤ hc)
      · obtain ⟨i₀, hi₀⟩ := primeEnum_surjective q
        let n := max (i₀ + 1) (k + 1)
        have hq_mem : q ∈ primePrefix n :=
          Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr (by omega), hi₀⟩
        have htr : truncExp s q n = n := by
          dsimp only [truncExp]
          rw [htop]
          rfl
        have htrunc : k + 1 ≤ truncExp s q n := by
          rw [htr]
          omega
        have hle_deg : (k : ℕ∞) < TauCeti.Supernatural.ofNat (seqDegree s n) q := by
          rw [ofNat_seqDegree_apply]
          simp only [hq_mem, ↓reduceIte]
          exact Nat.cast_lt.mpr (by omega)
        have hdeg_le : TauCeti.Supernatural.ofNat (seqDegree s n) q ≤
            steinitzNumber F (steinitzLocallyMatrixAlgebra F s) q := by
          let φ := steinitzStageHom F s n
          let eN : φ.range ≃ₐ[F] Matrix (Fin (seqDegree s n : ℕ)) (Fin (seqDegree s n : ℕ)) F :=
            (AlgEquiv.ofInjective φ (steinitzStageHom_injective F s n)).symm
          have hmem : seqDegree s n ∈ matrixDegreeSet F (steinitzLocallyMatrixAlgebra F s) :=
            ⟨φ.range, ⟨eN⟩⟩
          have hsup : TauCeti.Supernatural.ofNat (seqDegree s n) ≤
              steinitzNumber F (steinitzLocallyMatrixAlgebra F s) := by
            rw [steinitzNumber_def]
            exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) (seqDegree s n) hmem
          exact hsup q
        exact hle_deg.trans_le hdeg_le
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      have hsq : s q = (k : ℕ∞) := hk.symm
      rw [hsq]
      obtain ⟨i₀, hi₀⟩ := primeEnum_surjective q
      let n := max (i₀ + 1) k
      have hq_mem : q ∈ primePrefix n :=
        Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr (by omega), hi₀⟩
      have htrunc : truncExp s q n = k := by
        dsimp only [truncExp]
        rw [hsq]
        exact min_eq_left (by omega)
      have hdeg_eq : TauCeti.Supernatural.ofNat (seqDegree s n) q = (k : ℕ∞) := by
        rw [ofNat_seqDegree_apply]
        simp only [hq_mem, ↓reduceIte, htrunc]
      rw [← hdeg_eq]
      let φ := steinitzStageHom F s n
      let eN : φ.range ≃ₐ[F] Matrix (Fin (seqDegree s n : ℕ)) (Fin (seqDegree s n : ℕ)) F :=
        (AlgEquiv.ofInjective φ (steinitzStageHom_injective F s n)).symm
      have hmem : seqDegree s n ∈ matrixDegreeSet F (steinitzLocallyMatrixAlgebra F s) :=
        ⟨φ.range, ⟨eN⟩⟩
      have hsup : TauCeti.Supernatural.ofNat (seqDegree s n) ≤
          steinitzNumber F (steinitzLocallyMatrixAlgebra F s) := by
        rw [steinitzNumber_def]
        exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) (seqDegree s n) hmem
      exact hsup q

/-- When `s` is an infinite Steinitz number (`¬ s.IsNatural`),
`Algebra.steinitzLocallyMatrixAlgebra F s` has exact `F`-dimension `ℵ₀`. -/
theorem rank_steinitzLocallyMatrixAlgebra_eq_aleph0 (F : Type u) [Field F]
    {s : TauCeti.Supernatural} (hs : ¬ s.IsNatural) :
    Module.rank F (steinitzLocallyMatrixAlgebra F s) = Cardinal.aleph0 := by
  refine le_antisymm (rank_steinitzLocallyMatrixAlgebra_le_aleph0 F s) ?_
  by_contra hlt
  have hr_lt : Module.rank F (steinitzLocallyMatrixAlgebra F s) < Cardinal.aleph0 :=
    lt_of_not_ge hlt
  obtain ⟨n, hn, ⟨e⟩⟩ := IsLocallyMatrix.algEquiv_matrix_of_rank_lt_aleph0
    (isLocallyMatrix_steinitzLocallyMatrixAlgebra F s) hr_lt
  have hst : s = TauCeti.Supernatural.ofNat ⟨n, hn⟩ := by
    rw [← steinitzNumber_steinitzLocallyMatrixAlgebra F s,
      steinitzNumber_congr_of_algEquiv e, steinitzNumber_matrix F hn]
  exact hs (hst ▸ TauCeti.Supernatural.isNatural_ofNat ⟨n, hn⟩)

/-- **Bezushchak–Oliynyk realization (`[BezOl]`)**: for any field `F : Type u` and any
supernatural number `s : TauCeti.Supernatural`, there exists a unital locally matrix `F`-algebra
`A : Type u` with `Module.rank F A ≤ ℵ₀` and `Algebra.steinitzNumber F A = s`. -/
theorem IsLocallyMatrix.exists_of_steinitzNumber (F : Type u) [Field F]
    (s : TauCeti.Supernatural) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra F A),
      IsLocallyMatrix F A ∧ Module.rank F A ≤ Cardinal.aleph0 ∧ steinitzNumber F A = s :=
  ⟨steinitzLocallyMatrixAlgebra F s, inferInstance, inferInstance,
    isLocallyMatrix_steinitzLocallyMatrixAlgebra F s,
    rank_steinitzLocallyMatrixAlgebra_le_aleph0 F s,
    steinitzNumber_steinitzLocallyMatrixAlgebra F s⟩

/-- The canonical countable-dimensional dyadic (CAR) unital locally matrix `F`-algebra of
Steinitz number `2^∞`. -/
noncomputable abbrev dyadicLocallyMatrixAlgebra (F : Type u) [Field F] : Type u :=
  steinitzLocallyMatrixAlgebra F TauCeti.Supernatural.dyadicSupernatural

/-- `Algebra.dyadicLocallyMatrixAlgebra F` is unital locally matrix over `F`. -/
theorem isLocallyMatrix_dyadicLocallyMatrixAlgebra (F : Type u) [Field F] :
    IsLocallyMatrix F (dyadicLocallyMatrixAlgebra F) :=
  isLocallyMatrix_steinitzLocallyMatrixAlgebra F TauCeti.Supernatural.dyadicSupernatural

/-- `Algebra.dyadicLocallyMatrixAlgebra F` has `F`-dimension `ℵ₀`. -/
theorem rank_dyadicLocallyMatrixAlgebra_eq_aleph0 (F : Type u) [Field F] :
    Module.rank F (dyadicLocallyMatrixAlgebra F) = Cardinal.aleph0 :=
  rank_steinitzLocallyMatrixAlgebra_eq_aleph0 F
    (TauCeti.Supernatural.dyadicSupernatural_def ▸
      TauCeti.Supernatural.not_isNatural_primePower_top ⟨2, Nat.prime_two⟩)

/-- The Steinitz number of `Algebra.dyadicLocallyMatrixAlgebra F` is `2^∞`. -/
theorem steinitzNumber_dyadicLocallyMatrixAlgebra (F : Type u) [Field F] :
    steinitzNumber F (dyadicLocallyMatrixAlgebra F) = TauCeti.Supernatural.dyadicSupernatural :=
  steinitzNumber_steinitzLocallyMatrixAlgebra F TauCeti.Supernatural.dyadicSupernatural

end SteinitzRealization

end Algebra
