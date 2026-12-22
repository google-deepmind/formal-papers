module

public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CrossedProduct.BrauerClass

import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Algebra.BrauerGroup.Centralizer
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.Centralizer.Simple

/-!
# Schur Index and Albert--Brauer Subfield Embedding over Arbitrary Fields

This module develops the Schur index of central simple algebras and Brauer classes over arbitrary
fields, establishes index reduction and splitting-field degree divisibility, and proves the
Albert--Brauer subfield embedding theorem, the maximal subfield criterion, and the crossed-product
division criterion:

1. **Schur index of central simple algebras and Brauer classes** (`PaperLib.BrauerGroup.index`):
   opposite-algebra invariance, separable splitting fields of degree `index`, well-defined descent
   of the central simple algebra Schur index along Brauer equivalence, evaluation on central
   division algebras, positivity, triviality characterization (`index x = 1 ↔ x = 1`), inversion
   invariance, and divisibility under scalar extension.
2. **Index reduction and Albert--Brauer subfield embedding**:
   `PaperLib.Algebra.index_dvd_finrank_mul_index_baseChange` and
   `PaperLib.BrauerGroup.index_dvd_finrank_mul_index_baseChange`, splitting-field degree
   divisibility, the Albert--Brauer subfield embedding theorem
   `PaperLib.Algebra.nonempty_algHom_centralDivisionRing_iff`, the maximal subfield criterion
   `PaperLib.Algebra.exists_algHom_and_finrank_eq_deg_iff`, the crossed-product division criterion
   `PaperLib.CrossedProduct.forall_isUnit_of_ne_zero_iff_index_eq_finrank`, and the active witness
   `PaperLib.BrauerGroup.index_mk_real_quaternion` on `ℍ[ℝ]`.

## Main definitions

* `PaperLib.BrauerGroup.index`: the Schur index of a Brauer class `x : BrauerGroup K`.

## Main results

* `PaperLib.BrauerGroup.index_eq_of_isBrauerEquivalent`, `PaperLib.BrauerGroup.index_def`,
  `PaperLib.BrauerGroup.index_mk`, `PaperLib.BrauerGroup.index_eq_deg_of_mk_eq_mk_divisionRing`,
  `PaperLib.BrauerGroup.index_pos`, `PaperLib.BrauerGroup.index_ne_zero`,
  `PaperLib.BrauerGroup.index_one`, `PaperLib.BrauerGroup.index_eq_one_iff`,
  `PaperLib.BrauerGroup.index_inv`: core algebraic API for the Schur index on `BrauerGroup K`.
* `PaperLib.Algebra.index_mulOpposite`: opposite-algebra invariance of the Schur index.
* `PaperLib.Algebra.exists_isSplittingField_isSeparable_finrank_eq_index`,
  `PaperLib.BrauerGroup.exists_isSplittingField_isSeparable_finrank_eq_index`,
  `PaperLib.BrauerGroup.exists_isSeparable_finrank_eq_index_and_baseChange_eq_one`: existence of a
  finite separable splitting field of degree equal to the Schur index.
* `PaperLib.Algebra.index_baseChange_dvd`, `PaperLib.BrauerGroup.index_baseChange_dvd`: scalar
  extension divides the Schur index.
* `PaperLib.Algebra.index_dvd_finrank_mul_index_baseChange`,
  `PaperLib.BrauerGroup.index_dvd_finrank_mul_index_baseChange`,
  `PaperLib.Algebra.index_dvd_finrank_of_isSplittingField`,
  `PaperLib.BrauerGroup.index_dvd_finrank_of_baseChange_eq_one`: index reduction and splitting-field
  degree divisibility.
* `PaperLib.Algebra.nonempty_algHom_centralDivisionRing_iff`,
  `PaperLib.Algebra.exists_algHom_and_finrank_eq_deg_iff`: Albert--Brauer subfield embedding theorem
  and maximal subfield criterion for central division algebras.
* `PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg`,
  `PaperLib.CrossedProduct.forall_isUnit_of_ne_zero_iff_index_eq_finrank`: division-ring criteria
  for central simple algebras and crossed-product algebras in terms of the Schur index.
* `PaperLib.BrauerGroup.index_mk_real_quaternion`: active nontrivial witness on `ℍ[ℝ]`.

## References

* R. S. Pierce, *Associative Algebras*, Graduate Texts in Mathematics, vol. 88, Springer-Verlag,
  New York, 1982. DOI: `10.1007/978-1-4757-0163-0`.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics, vol. 101, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9780511607219`.
* D. J. Saltman, *Lectures on Division Algebras*, CBMS Regional Conference Series in Mathematics,
  vol. 94, American Mathematical Society, 1999. DOI: `10.1090/cbms/094`.
* M. M. Schacher, *Subfields of division rings, I*, Journal of Algebra **9** (1968), 451--477.
  DOI: `10.1016/0021-8693(68)90015-x`.
* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs, vol. 28, Oxford University
  Press, 2003. DOI: `10.1093/oso/9780198526735.001.0001`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer-Verlag, New York,
  2002. DOI: `10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib

open Module
open TauCeti
open scoped TensorProduct IsMulCommutative

universe u v w

/-! ### Central simple algebra index under opposite, base change, and separable splitting -/

namespace Algebra

open TauCeti.Algebra

section General

variable (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

private lemma with_matrix_centralDivisionRing {P : Prop}
    (h : ∀ (n : ℕ) [NeZero n] (D : Type v) [DivisionRing D] [_root_.Algebra K D]
      [Algebra.IsCentral K D] [FiniteDimensional K D],
      (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) →
      index K A = deg K D → deg K A = n * index K A → P) : P := by
  obtain ⟨n, hn, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  exact h n D e (index_eq_deg_of_algEquiv_matrix e) (deg_eq_mul_index_of_algEquiv_matrix e)

/-- Passing to the opposite central simple algebra preserves the Schur index. -/
@[simp]
theorem index_mulOpposite : index K Aᵐᵒᵖ = index K A := by
  refine with_matrix_centralDivisionRing K A fun n _ D _ _ _ _ e hidx _ ↦ ?_
  let eOp : Aᵐᵒᵖ ≃ₐ[K] Matrix (Fin n) (Fin n) Dᵐᵒᵖ :=
    (AlgEquiv.op e).trans AlgEquiv.mopMatrix.symm
  rw [index_eq_deg_of_algEquiv_matrix eOp, hidx]
  exact deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K).finrank_eq.symm

/-- Every finite-dimensional central simple `K`-algebra admits a finite separable splitting field
of degree equal to its Schur index. -/
theorem exists_isSplittingField_isSeparable_finrank_eq_index :
    ∃ (L : Type v) (_ : Field L) (_ : _root_.Algebra K L),
      FiniteDimensional K L ∧ _root_.Algebra.IsSeparable K L ∧
        finrank K L = index K A ∧ IsSplittingField K A L := by
  refine with_matrix_centralDivisionRing K A fun n _ D _ _ _ _ e hidx _ ↦ ?_
  obtain ⟨L, hLfield, hLalg, -, hLfin, hLsep, hLdeg, hLsplit⟩ :=
    exists_isSplittingField_isSeparable_finrank_eq_deg K D
  let _ := hLfield
  let _ := hLalg
  refine ⟨L, inferInstance, inferInstance, hLfin, hLsep, ?_, ?_⟩
  · rw [hLdeg, hidx]
  · exact IsSplittingField.of_algEquiv K _ L e.symm (IsSplittingField.matrix K D L hLsplit n)

/-- Scalar extension along any field extension `L/K` divides the Schur index of a central simple
`K`-algebra. -/
theorem index_baseChange_dvd (L : Type w) [Field L] [_root_.Algebra K L] :
    index L (L ⊗[K] A) ∣ index K A := by
  refine with_matrix_centralDivisionRing K A fun n _ D _ _ _ _ e hidx _ ↦ ?_
  let eL : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) (L ⊗[K] D) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) e).trans
      (matrixCoeffBaseChangeAlgEquiv K L (Fin n) D)
  rw [index_eq_of_algEquiv eL, index_matrix, hidx, ← deg_baseChange K L D]
  exact index_dvd_deg L (L ⊗[K] D)

/-- A finite-dimensional central simple `K`-algebra has every nonzero element invertible if and
only if its Schur index equals its degree. -/
theorem forall_isUnit_of_ne_zero_iff_index_eq_deg :
    (∀ x : A, x ≠ 0 → IsUnit x) ↔ index K A = deg K A := by
  refine with_matrix_centralDivisionRing K A fun n _ D _ _ _ _ e _ hdeg ↦ ?_
  have hpos : 0 < index K A := index_pos K A
  constructor
  · intro hunit
    by_contra hne
    have hn_gt : 1 < n := by
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      have hn_ne_one : n ≠ 1 := by
        rintro rfl
        rw [one_mul] at hdeg
        exact hne hdeg.symm
      omega
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, hn_gt⟩
    let M₀ : Matrix (Fin n) (Fin n) D := Matrix.single i₀ i₀ 1
    let M₁ : Matrix (Fin n) (Fin n) D := Matrix.single i₁ i₁ 1
    have hM₀ : M₀ ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 i₀) i₀
      simp [M₀] at this
    have hM₁ : M₁ ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 i₁) i₁
      simp [M₁] at this
    have hmul : M₀ * M₁ = 0 := by
      ext a b
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c = i₀
      · subst hc
        have hne10 : i₁ ≠ i₀ := by simp [i₀, i₁]
        have h1 : M₁ i₀ b = 0 := by simp [M₁, hne10]
        rw [h1, mul_zero]
      · have hne0c : i₀ ≠ c := Ne.symm hc
        have h0 : M₀ a c = 0 := by simp [M₀, hne0c]
        rw [h0, zero_mul]
    have ha₀ : e.symm M₀ ≠ 0 := fun h ↦ hM₀ (by simpa using congrArg e h)
    have ha₁ : e.symm M₁ ≠ 0 := fun h ↦ hM₁ (by simpa using congrArg e h)
    obtain ⟨u, hu⟩ := hunit (e.symm M₀) ha₀
    apply ha₁
    have hprod : (u : A) * e.symm M₁ = 0 := by
      rw [hu, ← map_mul, hmul, map_zero]
    exact u.mul_right_eq_zero.mp hprod
  · intro hidx
    have hn1 : n = 1 := by
      have hmul_eq : 1 * index K A = n * index K A := by
        calc 1 * index K A
            = index K A := one_mul _
          _ = deg K A := hidx
          _ = n * index K A := hdeg
      exact (Nat.eq_of_mul_eq_mul_right hpos hmul_eq).symm
    subst hn1
    let equivD : A ≃ₐ[K] D :=
      (e.trans (Matrix.reindexAlgEquiv K D finOneEquiv)).trans Matrix.uniqueAlgEquiv
    intro x hx
    have hxD : equivD x ≠ 0 := fun h ↦ hx (equivD.injective (h.trans (map_zero equivD).symm))
    have hu : IsUnit (equivD.symm (equivD x)) :=
      (IsUnit.mk0 (equivD x) hxD).map (equivD.symm : D →* A)
    rwa [AlgEquiv.symm_apply_apply] at hu

end General

/-! ### Index reduction and Albert--Brauer subfield embedding -/

section SubfieldEmbedding

private lemma smul_algebraMap_matrix_col
    {K L R E : Type*} [Field K] [Field L] [_root_.Algebra K L]
    [Ring R] [_root_.Algebra K R] [DivisionRing E] [_root_.Algebra L E]
    [_root_.Algebra K E] [IsScalarTower K L E]
    {r : ℕ} (e : L ⊗[K] R ≃ₐ[L] Matrix (Fin r) (Fin r) E)
    (k : K) (v : Fin r → E) :
    (e ((Algebra.TensorProduct.includeRight : R →ₐ[K] L ⊗[K] R) (algebraMap K R k))) • v =
      k • v := by
  have hinc : (Algebra.TensorProduct.includeRight : R →ₐ[K] L ⊗[K] R) (algebraMap K R k) =
      algebraMap L (L ⊗[K] R) (algebraMap K L k) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (L ⊗[K] R)]
  rw [hinc, AlgEquiv.commutes, algebraMap_smul]
  ext i
  simp only [Pi.smul_apply]
  rw [← IsScalarTower.algebraMap_smul L k (v i)]

/-- **Index reduction inequality** (CSA form): for any finite field extension `L/K` and any
finite-dimensional central simple `K`-algebra `A`, `index K A ∣ [L : K] * index L (L ⊗[K] A)`. -/
theorem index_dvd_finrank_mul_index_baseChange
    (K L : Type*) [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    (A : Type*) [Ring A] [_root_.Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    index K A ∣ finrank K L * index L (L ⊗[K] A) := by
  refine with_matrix_centralDivisionRing K A fun m _ D _ _ _ _ eA hIA _ ↦ ?_
  refine with_matrix_centralDivisionRing L (L ⊗[K] D) fun r _ E _ _ _ _ eLD hILD _ ↦ ?_
  have hILA : index L (L ⊗[K] A) = deg L E := by
    have h1 : index L (L ⊗[K] A) = index L (L ⊗[K] D) := by
      let e1 : L ⊗[K] A ≃ₐ[L] Matrix (Fin m) (Fin m) (L ⊗[K] D) :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) eA).trans
          (matrixCoeffBaseChangeAlgEquiv K L (Fin m) D)
      rw [index_eq_of_algEquiv e1, index_matrix]
    rw [h1, hILD]
  have hre : r * deg L E = deg K D := by
    have hdeg := deg_eq_mul_deg_of_algEquiv_matrix eLD
    rwa [deg_baseChange, eq_comm] at hdeg
  let _ : _root_.Algebra K E := _root_.Algebra.restrictScalars K L E
  have _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let V := Fin r → E
  let φD : D →+* Matrix (Fin r) (Fin r) E :=
    eLD.toRingHom.comp (Algebra.TensorProduct.includeRight : D →ₐ[K] L ⊗[K] D).toRingHom
  let _ : Module D V := Module.compHom V φD
  have _ : IsScalarTower K D V := ⟨fun k d v ↦ by
    change φD (k • d) • v = k • (φD d • v)
    rw [_root_.Algebra.smul_def, map_mul, mul_smul]
    exact smul_algebraMap_matrix_col eLD k (φD d • v)⟩
  have _ : FiniteDimensional K E := Module.Finite.trans L E
  have _ : FiniteDimensional K V := inferInstance
  have hfinV1 : finrank K D * finrank D V = finrank K V := finrank_mul_finrank K D V
  have hfinV2 : finrank K V = finrank K L * (r * finrank L E) := by
    calc finrank K (Fin r → E)
        = r * finrank K E := by
            rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
      _ = r * (finrank K L * finrank L E) := by rw [finrank_mul_finrank K L E]
      _ = finrank K L * (r * finrank L E) := by ring
  rw [hIA, hILA]
  refine ⟨finrank D V, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (deg_pos K D)
  calc deg K D * (finrank K L * deg L E)
      = finrank K L * ((r * deg L E) * deg L E) := by rw [hre]; ring
    _ = finrank K L * (r * (deg L E ^ 2)) := by ring
    _ = finrank K L * (r * finrank L E) := by rw [deg_sq L E]
    _ = finrank K V := hfinV2.symm
    _ = finrank K D * finrank D V := hfinV1.symm
    _ = (deg K D ^ 2) * finrank D V := by rw [deg_sq K D]
    _ = deg K D * (deg K D * finrank D V) := by ring

/-- **Splitting-field degree divisibility** (CSA form): if a finite field extension `L/K` splits a
central simple `K`-algebra `A`, then `index K A ∣ [L : K]`. -/
theorem index_dvd_finrank_of_isSplittingField
    {K L A : Type*} [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    [Ring A] [_root_.Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (h : IsSplittingField K A L) : index K A ∣ finrank K L := by
  have h1 : index L (L ⊗[K] A) = 1 :=
    (isSplittingField_self_iff_index_eq_one L (L ⊗[K] A)).mp
      ((isSplittingField_baseChange_self_iff K A L).mpr h)
  have hdvd := index_dvd_finrank_mul_index_baseChange K L A
  rwa [h1, mul_one] at hdvd

/-- **Albert--Brauer Subfield Embedding Theorem**: a finite field extension `L/K` embeds as a
`K`-subalgebra into a finite-dimensional central division `K`-algebra `D` if and only if
`[L : K] * index L (L ⊗[K] D) = deg K D`. -/
theorem nonempty_algHom_centralDivisionRing_iff
    (K L D : Type u) [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    [DivisionRing D] [_root_.Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    Nonempty (L →ₐ[K] D) ↔ finrank K L * index L (L ⊗[K] D) = deg K D := by
  constructor
  · rintro ⟨f⟩
    let S : Subalgebra K D := f.range
    have hf_inj : Function.Injective f := f.toRingHom.injective
    let eLS : L ≃ₐ[K] S := AlgEquiv.ofInjective f hf_inj
    have hS_comm : IsMulCommutative S :=
      ⟨⟨fun a b ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := a.property
        obtain ⟨y, hy⟩ := b.property
        change (a : D) * (b : D) = (b : D) * (a : D)
        rw [← hx, ← hy, ← map_mul, mul_comm, map_mul]⟩⟩
    let _ := hS_comm
    have hS_field : IsField S := eLS.symm.toMulEquiv.isField (Field.toIsField L)
    let _ : Field S := hS_field.toField
    let C := Subalgebra.centralizer K (S : Set D)
    let _ : DivisionRing C := divisionRingOfFiniteDimensional K C
    have hcentS : Algebra.IsCentral S C := S.isCentral_centralizer
    have _ : FiniteDimensional S C := Module.Finite.of_restrictScalars_finite K S C
    let _ : _root_.Algebra L C := _root_.Algebra.compHom C (eLS : L →+* S)
    have _ : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq fun k ↦ by
      change algebraMap K C k = algebraMap S C (eLS (algebraMap K L k))
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply K S C]
    have _ : Algebra.IsCentral L C :=
      { out := fun c hc ↦ by
          have hcS : c ∈ Subalgebra.center S C := by
            rw [Subalgebra.mem_center_iff] at hc ⊢
            exact hc
          obtain ⟨s, hs⟩ := _root_.Algebra.mem_bot.mp (hcentS.out hcS)
          refine _root_.Algebra.mem_bot.mpr ⟨eLS.symm s, ?_⟩
          rw [← hs]
          change algebraMap S C (eLS (eLS.symm s)) = algebraMap S C s
          rw [AlgEquiv.apply_symm_apply] }
    have _ : FiniteDimensional L C :=
      Module.Finite.of_restrictScalars_finite K L C
    have hrange : C.val.range = Subalgebra.centralizer K
        ((C.val.comp (IsScalarTower.toAlgHom K L C)).range : Set D) := by
      rw [Subalgebra.range_val]
      have hset : ((C.val.comp (IsScalarTower.toAlgHom K L C)).range : Set D) = (S : Set D) := by
        ext x
        exact ⟨fun ⟨l, hl⟩ ↦ ⟨l, hl⟩, fun ⟨l, hl⟩ ↦ ⟨l, hl⟩⟩
      rw [hset]
    have hBr : BrauerGroup.baseChange K L (BrauerGroup.mk (CSA.of K D)) =
        BrauerGroup.mk (CSA.of L C) :=
      BrauerGroup.baseChange_mk_eq_mk_of_range_eq_centralizer C.val hrange
    have hidx : index L (L ⊗[K] D) = deg L C := by
      refine with_matrix_centralDivisionRing L (L ⊗[K] D) fun r _ E _ _ _ _ eLD hILD _ ↦ ?_
      have hmk : BrauerGroup.mk (CSA.of L E) = BrauerGroup.mk (CSA.of L C) := by
        rw [← hBr, BrauerGroup.baseChange_mk]
        calc BrauerGroup.mk (CSA.of L E)
            = BrauerGroup.mk (CSA.matrix (CSA.of L E) r) := (BrauerGroup.mk_matrix _ _).symm
          _ = BrauerGroup.mk (CSA.of L (L ⊗[K] D)) := BrauerGroup.mk_eq_mk_of_algEquiv eLD.symm
      obtain ⟨eEC⟩ := BrauerGroup.nonempty_algEquiv_of_mk_eq_mk hmk
      rw [hILD, deg_eq_of_algEquiv eEC]
    have hdim := finrank_mul_finrank_centralizer_of_isField S hS_field
    have hfinS : finrank K S = finrank K L := eLS.symm.toLinearEquiv.finrank_eq
    have hfinC : finrank K C = finrank K L * finrank L C := (finrank_mul_finrank K L C).symm
    have hsq : (finrank K L * index L (L ⊗[K] D)) ^ 2 = deg K D ^ 2 := by
      rw [hidx, mul_pow, deg_sq L C, deg_sq K D, ← hdim, hfinS, hfinC]
      ring
    exact Nat.pow_left_injective two_ne_zero hsq
  · intro hmul
    refine with_matrix_centralDivisionRing L (L ⊗[K] Dᵐᵒᵖ) fun r _ E _ _ _ _ eLDop hILDop _ ↦ ?_
    have hidx_op : deg L E = index L (L ⊗[K] D) := by
      rw [← hILDop,
        index_eq_of_algEquiv (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv K L D),
        index_mulOpposite]
    have hr_eq : r = finrank K L := by
      have hdeg := deg_eq_mul_deg_of_algEquiv_matrix eLDop
      rw [deg_baseChange, hidx_op] at hdeg
      have hdeg_op : deg K Dᵐᵒᵖ = deg K D :=
        deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K).finrank_eq.symm
      rw [hdeg_op, ← hmul] at hdeg
      exact (Nat.eq_of_mul_eq_mul_right (index_pos L (L ⊗[K] D)) hdeg).symm
    let _ : _root_.Algebra K E := _root_.Algebra.restrictScalars K L E
    have _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let V := Fin r → E
    let φDop : Dᵐᵒᵖ →+* Matrix (Fin r) (Fin r) E :=
      eLDop.toRingHom.comp (Algebra.TensorProduct.includeRight : Dᵐᵒᵖ →ₐ[K] L ⊗[K] Dᵐᵒᵖ).toRingHom
    let _ : Module Dᵐᵒᵖ V := Module.compHom V φDop
    have hsmulK (k : K) (v : V) : (algebraMap K Dᵐᵒᵖ k) • v = k • v :=
      smul_algebraMap_matrix_col eLDop k v
    have _ : IsScalarTower K Dᵐᵒᵖ V := ⟨fun k d v ↦ by
      change φDop (k • d) • v = k • (φDop d • v)
      rw [_root_.Algebra.smul_def, map_mul, mul_smul]
      exact hsmulK k (φDop d • v)⟩
    have _ : SMulCommClass Dᵐᵒᵖ K V := SMulCommClass.symm K Dᵐᵒᵖ V
    have _ : FiniteDimensional K E := Module.Finite.trans L E
    have _ : FiniteDimensional K V := inferInstance
    have hfinDopV : finrank Dᵐᵒᵖ V = 1 := by
      have h1 : finrank K Dᵐᵒᵖ * finrank Dᵐᵒᵖ V = finrank K V := finrank_mul_finrank K Dᵐᵒᵖ V
      have h2 : finrank K V = finrank K Dᵐᵒᵖ := by
        calc finrank K (Fin r → E)
            = r * finrank K E := by
                rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]
          _ = r * (finrank K L * finrank L E) := by rw [finrank_mul_finrank K L E]
          _ = (finrank K L * deg L E) ^ 2 := by rw [hr_eq, ← deg_sq L E]; ring
          _ = deg K D ^ 2 := by rw [hidx_op, hmul]
          _ = finrank K D := deg_sq K D
          _ = finrank K Dᵐᵒᵖ := (MulOpposite.opLinearEquiv K).finrank_eq
      rw [h2] at h1
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.trans (mul_one _).symm)
    have _ : Module.Finite Dᵐᵒᵖ V := Module.finite_of_finrank_pos (hfinDopV ▸ Nat.one_pos)
    let bV : Module.Basis (Fin 1) Dᵐᵒᵖ V := Module.finBasisOfFinrankEq Dᵐᵒᵖ V hfinDopV
    let lAct (l : L) : V →ₗ[Dᵐᵒᵖ] V :=
      { toFun := fun v ↦ l • v
        map_add' := fun u v ↦ smul_add l u v
        map_smul' := fun d v ↦ by
          change l • (φDop d • v) = φDop d • (l • v)
          exact smul_comm l (φDop d) v }
    let lToEnd : L →ₐ[K] Module.End Dᵐᵒᵖ V :=
      { toFun := lAct
        map_one' := LinearMap.ext fun v ↦ one_smul L v
        map_mul' := fun x y ↦ LinearMap.ext fun v ↦ mul_smul x y v
        map_zero' := LinearMap.ext fun v ↦ zero_smul L v
        map_add' := fun x y ↦ LinearMap.ext fun v ↦ add_smul x y v
        commutes' := fun k ↦ LinearMap.ext fun v ↦ funext fun i ↦
          IsScalarTower.algebraMap_smul L k (v i) }
    have hv (T : Module.End Dᵐᵒᵖ V) : T (bV 0) = (bV.repr (T (bV 0)) 0) • bV 0 := by
      have hsum := bV.sum_repr (T (bV 0))
      rw [Fin.sum_univ_one] at hsum
      exact hsum.symm
    let endToD : Module.End Dᵐᵒᵖ V →ₐ[K] D :=
      { toFun := fun T ↦ (bV.repr (T (bV 0)) 0).unop
        map_one' := by
          change (bV.repr (bV 0) 0).unop = 1
          rw [bV.repr_self, Finsupp.single_eq_same, MulOpposite.unop_one]
        map_mul' := fun T₁ T₂ ↦ by
          set c₁ := bV.repr (T₁ (bV 0)) 0
          set c₂ := bV.repr (T₂ (bV 0)) 0
          have hT : T₁ (T₂ (bV 0)) = (c₂ * c₁) • bV 0 := by
            rw [hv T₂, map_smul, hv T₁, smul_smul]
          change (bV.repr (T₁ (T₂ (bV 0))) 0).unop = c₁.unop * c₂.unop
          rw [hT, map_smul, bV.repr_self, smul_apply,
            Finsupp.single_eq_same, smul_eq_mul, mul_one, MulOpposite.unop_mul]
        map_zero' := by
          change (bV.repr (0 : V) 0).unop = 0
          have h0 : bV.repr (0 : V) = 0 := LinearEquiv.map_zero bV.repr
          rw [h0, zero_apply, MulOpposite.unop_zero]
        map_add' := fun T₁ T₂ ↦ by
          change (bV.repr (T₁ (bV 0) + T₂ (bV 0)) 0).unop =
            (bV.repr (T₁ (bV 0)) 0).unop + (bV.repr (T₂ (bV 0)) 0).unop
          rw [map_add, add_apply, MulOpposite.unop_add]
        commutes' := fun k ↦ by
          change (bV.repr (k • bV 0) 0).unop = algebraMap K D k
          rw [← hsmulK k (bV 0), map_smul, bV.repr_self, smul_apply,
            Finsupp.single_eq_same, smul_eq_mul, mul_one]
          rfl }
    exact ⟨endToD.comp lToEnd⟩

/-- **Maximal Subfield Criterion**: a field extension `L/K` embeds into a finite-dimensional
central division `K`-algebra `D` with `[L : K] = deg K D` if and only if `[L : K] = deg K D` and
`L` splits `D`. Note that `finrank K L = deg K D` automatically forces `FiniteDimensional K L`
because `deg K D > 0`. -/
theorem exists_algHom_and_finrank_eq_deg_iff
    (K L D : Type u) [Field K] [Field L] [_root_.Algebra K L]
    [DivisionRing D] [_root_.Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    (∃ _ : L →ₐ[K] D, finrank K L = deg K D) ↔
      finrank K L = deg K D ∧ IsSplittingField K D L := by
  constructor
  · rintro ⟨f, hdeg⟩
    exact ⟨hdeg, isSplittingField_of_finrank_eq_deg f hdeg⟩
  · rintro ⟨hdeg, hsplit⟩
    have _ : FiniteDimensional K L :=
      Module.finite_of_finrank_pos (hdeg.symm ▸ deg_pos K D)
    have h1 : index L (L ⊗[K] D) = 1 :=
      (isSplittingField_self_iff_index_eq_one L (L ⊗[K] D)).mp
        ((isSplittingField_baseChange_self_iff K D L).mpr hsplit)
    obtain ⟨f⟩ := (nonempty_algHom_centralDivisionRing_iff K L D).mpr
      (by rw [h1, mul_one, hdeg])
    exact ⟨f, hdeg⟩

end SubfieldEmbedding

end Algebra

/-! ### The Schur index on the Brauer group -/

namespace BrauerGroup

open TauCeti.BrauerGroup

section Polymorphic

variable {K : Type u} [Field K]

/-- Brauer-equivalent central simple algebras have equal Schur index. -/
theorem index_eq_of_isBrauerEquivalent {A B : CSA.{u, v} K}
    (h : IsBrauerEquivalent A B) :
    TauCeti.Algebra.index K A = TauCeti.Algebra.index K B := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
  let _ : NeZero n := ⟨hn⟩
  let _ : NeZero m := ⟨hm⟩
  calc TauCeti.Algebra.index K A
      = TauCeti.Algebra.index K (Matrix (Fin n) (Fin n) A) :=
          (TauCeti.Algebra.index_matrix n).symm
    _ = TauCeti.Algebra.index K (Matrix (Fin m) (Fin m) B) :=
          TauCeti.Algebra.index_eq_of_algEquiv e
    _ = TauCeti.Algebra.index K B := TauCeti.Algebra.index_matrix m

/-- The **Schur index** of a Brauer class `x : BrauerGroup K`: the degree of the unique (up to
isomorphism) central division `K`-algebra representing `x`, descended from
`TauCeti.Algebra.index` along Brauer equivalence. -/
noncomputable def index (x : BrauerGroup.{u, v} K) : ℕ :=
  Quotient.liftOn x (fun A : CSA.{u, v} K ↦ TauCeti.Algebra.index K A) fun _ _ h ↦
    index_eq_of_isBrauerEquivalent h

/-- Definitional characterization of `PaperLib.BrauerGroup.index` via `Quotient.liftOn`. -/
theorem index_def (x : BrauerGroup.{u, v} K) :
    index x = Quotient.liftOn x (fun A : CSA.{u, v} K ↦ TauCeti.Algebra.index K A)
      (fun _ _ h ↦ index_eq_of_isBrauerEquivalent h) :=
  (rfl)

/-- The Schur index of the Brauer class of a central simple algebra is the algebra's index. -/
@[simp, grind =]
theorem index_mk (A : CSA.{u, v} K) :
    index (TauCeti.BrauerGroup.mk A) = TauCeti.Algebra.index K A :=
  (rfl)

/-- If a Brauer class `x` equals the class of a central division `K`-algebra `D`, then
`index x = TauCeti.Algebra.deg K D`. -/
theorem index_eq_deg_of_mk_eq_mk_divisionRing {x : BrauerGroup.{u, v} K}
    {D : Type v} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (h : x = TauCeti.BrauerGroup.mk (TauCeti.CSA.of K D)) :
    index x = TauCeti.Algebra.deg K D := by
  rw [h, index_mk]
  exact TauCeti.Algebra.index_eq_deg_of_divisionRing D

/-- The Schur index of every Brauer class is positive. -/
theorem index_pos (x : BrauerGroup.{u, v} K) : 0 < index x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A => exact TauCeti.Algebra.index_pos K A

/-- The Schur index of every Brauer class is nonzero. -/
@[simp]
theorem index_ne_zero (x : BrauerGroup.{u, v} K) : index x ≠ 0 :=
  (index_pos x).ne'

/-- Every Brauer class `x : BrauerGroup.{u, v} K` admits a finite separable splitting field
`L : Type v` of degree `index x` over `K` splitting every central simple representative of `x`. -/
theorem exists_isSplittingField_isSeparable_finrank_eq_index
    (x : BrauerGroup.{u, v} K) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L),
      FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧ finrank K L = index x ∧
        ∀ A : CSA.{u, v} K,
          TauCeti.BrauerGroup.mk A = x → TauCeti.Algebra.IsSplittingField K A L := by
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, rfl⟩ := exists_eq_mk_centralDivisionRing K x
  let _ := hDdiv
  let _ := hDalg
  let _ := hDcent
  let _ := hDfin
  obtain ⟨L, hLfield, hLalg, -, hLfin, hLsep, hLdeg, hLsplit⟩ :=
    TauCeti.Algebra.exists_isSplittingField_isSeparable_finrank_eq_deg K D
  let _ := hLfield
  let _ := hLalg
  refine ⟨L, inferInstance, inferInstance, hLfin, hLsep, ?_, ?_⟩
  · rw [index_mk, TauCeti.Algebra.index_eq_deg_of_divisionRing, hLdeg]
  · intro A hA
    obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := mk_eq_mk_iff.mp hA
    let _ : NeZero n := ⟨hn⟩
    let _ : NeZero m := ⟨hm⟩
    have hsplitM : TauCeti.Algebra.IsSplittingField K (Matrix (Fin n) (Fin n) A) L :=
      TauCeti.Algebra.IsSplittingField.of_algEquiv K _ L e.symm
        (TauCeti.Algebra.IsSplittingField.matrix K D L hLsplit m)
    obtain ⟨q, ⟨eqL⟩⟩ :=
      (TauCeti.Algebra.isSplittingField_iff K (Matrix (Fin n) (Fin n) A) L).mp hsplitM
    let eLA : Matrix (Fin n) (Fin n) (L ⊗[K] A) ≃ₐ[L] Matrix (Fin q) (Fin q) L :=
      (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv K L (Fin n) A).symm.trans eqL
    have hq : q ≠ 0 := ne_zero_of_algEquiv_matrix L eLA
    have htriv : IsBrauerTrivial (TauCeti.CSA.of L (L ⊗[K] A)) :=
      ⟨n, q, hn, hq, ⟨eLA.trans (Matrix.reindexAlgEquiv L L (Equiv.refl (Fin q)))⟩⟩
    exact (TauCeti.Algebra.isSplittingField_baseChange_self_iff K A L).mp
      (TauCeti.Algebra.isSplittingField_self_of_isBrauerTrivial L (L ⊗[K] A) htriv)

end Polymorphic

section SameUniverse

variable {K : Type u} [Field K]

/-- The identity Brauer class has Schur index `1`. -/
@[simp, grind =]
theorem index_one : index (1 : BrauerGroup.{u, u} K) = 1 := by
  rw [← mk_base, index_mk, TauCeti.Algebra.index_eq_deg_of_divisionRing, TauCeti.Algebra.deg_self]

/-- A Brauer class has Schur index `1` if and only if it is the identity class. -/
@[simp]
theorem index_eq_one_iff {x : BrauerGroup.{u, u} K} : index x = 1 ↔ x = 1 := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    change index (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A)) = 1 ↔
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) = 1
    rw [index_mk, ← TauCeti.Algebra.isSplittingField_self_iff_index_eq_one,
      mk_eq_one_iff_isSplittingField]

/-- Inversion in the Brauer group preserves the Schur index. -/
@[simp]
theorem index_inv (x : BrauerGroup.{u, u} K) : index x⁻¹ = index x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    rw [← mk_op, index_mk, index_mk]
    exact PaperLib.Algebra.index_mulOpposite K A

/-- Every Brauer class `x : BrauerGroup.{u, u} K` admits a finite separable extension `L/K` of
degree `index x` killing `x` under `TauCeti.BrauerGroup.baseChange K L`. -/
theorem exists_isSeparable_finrank_eq_index_and_baseChange_eq_one
    (x : BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
        finrank K L = index x ∧ TauCeti.BrauerGroup.baseChange K L x = 1 := by
  obtain ⟨L, hLf, hLa, hLfin, hLsep, hLdeg, hLsplit⟩ :=
    exists_isSplittingField_isSeparable_finrank_eq_index x
  let _ := hLf
  let _ := hLa
  obtain ⟨A, rfl⟩ : ∃ A : CSA.{u, u} K, TauCeti.BrauerGroup.mk A = x := by
    induction x using TauCeti.BrauerGroup.inductionOn with
    | h A => exact ⟨A, rfl⟩
  refine ⟨L, inferInstance, inferInstance, hLfin, hLsep, hLdeg, ?_⟩
  rw [← MonoidHom.mem_ker]
  exact (mk_mem_ker_baseChange_iff_isSplittingField K L).mpr (hLsplit A rfl)

end SameUniverse

section BaseChange

/-- Scalar extension of Brauer classes along any field extension `L/K` divides the Schur index. -/
theorem index_baseChange_dvd (K L : Type u) [Field K] [Field L] [Algebra K L]
    (x : BrauerGroup.{u, u} K) :
    index (TauCeti.BrauerGroup.baseChange K L x) ∣ index x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    rw [baseChange_mk, index_mk, index_mk]
    exact PaperLib.Algebra.index_baseChange_dvd K A L

/-- **Index reduction inequality** (Brauer group form): for any finite field extension `L/K` and
any `x : BrauerGroup K`,
`index x ∣ [L : K] * index (TauCeti.BrauerGroup.baseChange K L x)`. -/
theorem index_dvd_finrank_mul_index_baseChange
    (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : BrauerGroup.{u, u} K) :
    index x ∣ finrank K L * index (TauCeti.BrauerGroup.baseChange K L x) := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    rw [baseChange_mk, index_mk, index_mk]
    exact PaperLib.Algebra.index_dvd_finrank_mul_index_baseChange K L A

/-- **Splitting-field degree divisibility** (Brauer group form): if a finite field extension `L/K`
splits a Brauer class `x` (`TauCeti.BrauerGroup.baseChange K L x = 1`), then
`index x ∣ [L : K]`. -/
theorem index_dvd_finrank_of_baseChange_eq_one
    {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {x : BrauerGroup.{u, u} K} (hx : TauCeti.BrauerGroup.baseChange K L x = 1) :
    index x ∣ finrank K L := by
  have hdvd := index_dvd_finrank_mul_index_baseChange K L x
  rwa [hx, index_one, mul_one] at hdvd

end BaseChange

end BrauerGroup

/-! ### Crossed-product division criterion -/

namespace CrossedProduct

/-- **Crossed-product division criterion**: for a finite Galois extension `L/K` and a `2`-cocycle
`c : TauCeti.TwoCocycle K L`, every nonzero element of `TauCeti.CrossedProduct c` is invertible if
and only if the Brauer class `TauCeti.BrauerGroup.crossedProductClass c` has Schur index
`[L : K]`. -/
theorem forall_isUnit_of_ne_zero_iff_index_eq_finrank
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (c : TauCeti.TwoCocycle K L) :
    (∀ z : TauCeti.CrossedProduct c, z ≠ 0 → IsUnit z) ↔
      BrauerGroup.index (TauCeti.BrauerGroup.crossedProductClass c) = finrank K L := by
  rw [TauCeti.BrauerGroup.crossedProductClass_def, BrauerGroup.index_mk,
    PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg K (TauCeti.CrossedProduct c)]
  have hdeg : TauCeti.Algebra.deg K (TauCeti.CrossedProduct c) = finrank K L :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq (TauCeti.CrossedProduct.finrank_eq_finrank_sq c)
  rw [hdeg]

end CrossedProduct

/-! ### Active nontrivial witness over `ℝ` -/

namespace BrauerGroup

open scoped _root_.Quaternion

/-- Active nontrivial witness: Hamilton's real quaternion algebra `ℍ[ℝ]` has Schur index `2` in
`BrauerGroup ℝ` (contrasting with `index (1 : BrauerGroup ℝ) = 1`). -/
theorem index_mk_real_quaternion :
    index (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ])) = 2 := by
  rw [index_mk, TauCeti.Algebra.index_eq_deg_of_divisionRing]
  exact TauCeti.Algebra.deg_eq_of_finrank_eq_sq
    (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)

end BrauerGroup

end PaperLib
