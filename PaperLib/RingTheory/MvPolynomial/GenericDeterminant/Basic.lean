module

public import PaperLib.Algebra.MvPolynomial.Content
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Primitivity, Irreducibility, Primality, and Relative Primality of the Generic Determinant

This module establishes the fundamental algebraic and factorial properties of the generic matrix
determinant `(Matrix.mvPolynomialX m m R).det` in `MvPolynomial (m × m) R`:

1. Over any commutative ring `R`, the diagonal product monomial `∏ i, X (i, i)` appears with
   coefficient `1` in `(Matrix.mvPolynomialX m m R).det`, so its content ideal is `⊤` and it is
   primitive.
2. Over any integral domain `R` and nonempty finite index type `m`,
   `(Matrix.mvPolynomialX m m R).det` is irreducible; when `R` is also a
   `UniqueFactorizationMonoid`, it is prime and the quotient ring
   `MvPolynomial (m × m) R ⧸ Ideal.span {(Matrix.mvPolynomialX m m R).det}` is an integral domain.
3. For `2 ≤ Fintype.card m`, every entry variable `MvPolynomial.X (i, j)` is relatively prime to
   `(Matrix.mvPolynomialX m m R).det`.
4. Concrete witnesses exhibit `2 × 2` irreducibility over `ℤ`, failure of irreducibility when `m` is
   empty, and failure of entrywise relative primality when `Fintype.card m = 1`.

## Main declarations

- `PaperLib.Matrix.coeff_diag_det_mvPolynomialX`, `PaperLib.Matrix.contentIdeal_det_mvPolynomialX`,
  `PaperLib.Matrix.isPrimitive_det_mvPolynomialX`: diagonal-monomial coefficient `1`, unit content
  ideal, and primitivity of the generic determinant.
- `PaperLib.MvPolynomial.irreducible_rename_of_injective`,
  `PaperLib.Matrix.irreducible_det_mvPolynomialX_fin`,
  `PaperLib.Matrix.irreducible_det_mvPolynomialX`, `PaperLib.Matrix.prime_det_mvPolynomialX`,
  `PaperLib.Matrix.isDomain_quotient_det_mvPolynomialX`: irreducibility over arbitrary integral
  domains, injective variable-extension transfer, primality over UFDs, and domain quotient.
- `PaperLib.Matrix.isRelPrime_X_det_mvPolynomialX`: entrywise relative primality for matrix size at
  least `2`.
- `PaperLib.Matrix.irreducible_det_mvPolynomialX_fin_two_int`,
  `PaperLib.Matrix.not_irreducible_det_mvPolynomialX_isEmpty`,
  `PaperLib.Matrix.not_isRelPrime_X_det_mvPolynomialX_fin_one`: positive and boundary-sharpness
  witnesses.

## References

* Darij Grinberg, *A double Sylvester determinant*, arXiv:1901.11109 (2019) (source licensed
  under CC0 1.0).
-/

public section

namespace PaperLib

namespace Matrix

open _root_.Matrix

/-! ### Primitivity and unit content -/

section Primitive

private lemma finset_prod_X_eq_monomial {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    change MvPolynomial.monomial (Finsupp.single (g a) 1) (1 : R) * _ = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]

/-- The diagonal product monomial `∏ i, X (i, i)` occurs in `(mvPolynomialX m m R).det` with
coefficient `1`. -/
theorem coeff_diag_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] :
    (mvPolynomialX m m R).det.coeff (∑ i : m, Finsupp.single (i, i) 1) = 1 := by
  classical
  rw [_root_.Matrix.det_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm m)]
  · rw [Equiv.Perm.sign_one, one_smul]
    simp only [mvPolynomialX_apply, Equiv.Perm.coe_one, id_eq]
    rw [finset_prod_X_eq_monomial Finset.univ (fun i : m ↦ (i, i)), MvPolynomial.coeff_monomial]
    simp
  · intro σ _ hσ
    have hterm : (Equiv.Perm.sign σ : ℤ) • ∏ i : m, mvPolynomialX m m R (σ i) i =
        MvPolynomial.monomial (∑ i : m, Finsupp.single (σ i, i) 1)
          ((Equiv.Perm.sign σ : ℤ) : R) := by
      simp only [mvPolynomialX_apply,
        finset_prod_X_eq_monomial Finset.univ (fun i : m ↦ (σ i, i)), zsmul_eq_mul]
      rw [← map_intCast (MvPolynomial.C (σ := m × m) (R := R)),
        MvPolynomial.C_mul_monomial, mul_one]
    rw [Units.smul_def, hterm, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    exfalso
    apply hσ
    ext i
    have hpos : 0 < FunLike.evalAddMonoidHom (m × m →₀ ℕ) (σ i, i)
        (∑ j : m, Finsupp.single (σ j, j) 1) := by
      rw [map_sum]
      exact Finset.sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp⟩
    rw [← heq, map_sum] at hpos
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    have hdiag : (σ i, i) = (j, j) := by
      by_contra hne
      rw [FunLike.evalAddMonoidHom_apply, Finsupp.single_eq_of_ne hne] at hj
      exact hj rfl
    exact (Prod.ext_iff.mp hdiag).1.trans (Prod.ext_iff.mp hdiag).2.symm
  · intro h
    exact absurd (Finset.mem_univ 1) h

/-- Over any commutative ring `R`, the content ideal of `(mvPolynomialX m m R).det` is `⊤`. -/
theorem contentIdeal_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] :
    (mvPolynomialX m m R).det.contentIdeal = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <|
    coeff_diag_det_mvPolynomialX (m := m) (R := R) ▸
      MvPolynomial.coeff_mem_contentIdeal _ _

/-- Over any commutative ring `R`, the generic determinant `(mvPolynomialX m m R).det` is
primitive. -/
theorem isPrimitive_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] :
    (mvPolynomialX m m R).det.IsPrimitive :=
  MvPolynomial.isPrimitive_of_contentIdeal_eq_top contentIdeal_det_mvPolynomialX

end Primitive

end Matrix

/-! ### Irreducibility, primality, and domain quotient -/

section Irreducible

namespace MvPolynomial

private theorem irreducible_C_of_isDomain {A α : Type*} [CommRing A] [IsDomain A] {g : A}
    (hg : Irreducible g) : Irreducible (MvPolynomial.C g : MvPolynomial α A) := by
  refine ⟨fun hu ↦ hg.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · simpa using hu.map MvPolynomial.constantCoeff
  · have hab0 : a * b ≠ 0 := hab ▸ MvPolynomial.C_ne_zero.mpr hg.ne_zero
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
    rw [← hab, MvPolynomial.totalDegree_C] at hdeg
    have haC : a = MvPolynomial.C (a.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hbC : b = MvPolynomial.C (b.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hgab : g = a.coeff 0 * b.coeff 0 := by
      have h0 : (MvPolynomial.C g : MvPolynomial α A) =
          MvPolynomial.C (a.coeff 0) * MvPolynomial.C (b.coeff 0) := by
        rwa [← haC, ← hbC]
      simpa using congr_arg MvPolynomial.constantCoeff h0
    rcases hg.isUnit_or_isUnit hgab with hua | hub
    · exact Or.inl (haC ▸ hua.map MvPolynomial.C)
    · exact Or.inr (hbC ▸ hub.map MvPolynomial.C)

/-- Over any integral domain `R`, an injective renaming `f : τ → κ` preserves irreducibility
of multivariate polynomials in `MvPolynomial τ R`. -/
theorem irreducible_rename_of_injective {R τ κ : Type*} [CommRing R]
    [IsDomain R] (f : τ → κ) (hf : Function.Injective f) {P : MvPolynomial τ R}
    (hP : Irreducible P) : Irreducible (MvPolynomial.rename f P) := by
  classical
  let eκ : κ ≃ {x : κ // x ∉ Set.range f} ⊕ τ :=
    { toFun := fun x ↦
        if hx : x ∈ Set.range f then Sum.inr ((Equiv.ofInjective f hf).symm ⟨x, hx⟩)
        else Sum.inl ⟨x, hx⟩
      invFun := Sum.elim Subtype.val f
      left_inv := fun x ↦ by
        by_cases hx : x ∈ Set.range f
        · simp [hx, Equiv.apply_ofInjective_symm]
        · simp [hx]
      right_inv := by
        rintro (⟨x, hx⟩ | y)
        · simp [hx]
        · simp }
  let Φ : MvPolynomial κ R ≃ₐ[R] MvPolynomial {x : κ // x ∉ Set.range f} (MvPolynomial τ R) :=
    (MvPolynomial.renameEquiv R eκ).trans (MvPolynomial.sumAlgEquiv R _ τ)
  have hcomp : Φ.toAlgHom.comp (MvPolynomial.rename f) =
      IsScalarTower.toAlgHom R (MvPolynomial τ R)
        (MvPolynomial {x : κ // x ∉ Set.range f} (MvPolynomial τ R)) := by
    apply MvPolynomial.algHom_ext
    intro y
    simp [Φ, eκ]
  have hmap : Φ (MvPolynomial.rename f P) = MvPolynomial.C P := AlgHom.congr_fun hcomp P
  have hirr : Irreducible (MvPolynomial.C P :
      MvPolynomial {x : κ // x ∉ Set.range f} (MvPolynomial τ R)) :=
    irreducible_C_of_isDomain hP
  rw [← hmap] at hirr
  exact (MulEquiv.irreducible_iff Φ.toMulEquiv).mp hirr

end MvPolynomial

namespace Matrix

open _root_.Matrix

private lemma submatrix_succ_mvPolynomialX {m : ℕ} (R : Type*) [CommRing R]
    (col : Fin (m + 1) → Fin (m + 2)) :
    ((mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) R).submatrix Fin.succ col).det =
      MvPolynomial.rename (Prod.map Fin.succ col)
        (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).det := by
  have hmat : (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) R).submatrix Fin.succ col =
      (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).map
        (MvPolynomial.rename (Prod.map Fin.succ col)) := by
    ext i j
    simp [mvPolynomialX_apply]
  rw [hmat]
  exact ((MvPolynomial.rename (Prod.map Fin.succ col)).map_det _).symm

/-- Over any integral domain `R`, the generic `n × n` determinant
`(mvPolynomialX (Fin n) (Fin n) R).det` is irreducible for every positive `n`. -/
theorem irreducible_det_mvPolynomialX_fin {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 0 < n) : Irreducible (mvPolynomialX (Fin n) (Fin n) R).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero =>
    rw [_root_.Matrix.det_unique]
    simpa [mvPolynomialX_apply] using
      (MvPolynomial.prime_X (R := R) (i := ((0 : Fin 1), (0 : Fin 1)))).irreducible
  | succ m ih =>
    let A := mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) R
    let ι : Fin (m + 1) × Fin (m + 1) → Fin (m + 2) × Fin (m + 2) :=
      Prod.map Fin.succ Fin.succ
    let m₀ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R :=
      MvPolynomial.rename ι (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).det
    let r₀ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R :=
      ∑ j : Fin (m + 1), (-1) ^ (j.succ : ℕ) * MvPolynomial.X (0, j.succ) *
        (A.submatrix Fin.succ j.succ.succAbove).det
    have hdet : A.det = m₀ * MvPolynomial.X (0, 0) + r₀ := by
      rw [_root_.Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, A, mvPolynomialX_apply]
      rw [submatrix_succ_mvPolynomialX R Fin.succ, mul_comm (MvPolynomial.X (0, 0))]
    have hι : Function.Injective ι :=
      Function.Injective.prodMap (Fin.succ_injective (m + 1)) (Fin.succ_injective (m + 1))
    have hm₀ : Irreducible m₀ := PaperLib.MvPolynomial.irreducible_rename_of_injective ι hι ih
    have h00_m₀ : ((0 : Fin (m + 2)), (0 : Fin (m + 2))) ∉ m₀.vars := by
      intro hmem
      obtain ⟨p, _, hp⟩ := MvPolynomial.mem_vars_rename ι _ hmem
      exact Fin.succ_ne_zero p.1 (congr_arg Prod.fst hp)
    have h00_r₀ : ((0 : Fin (m + 2)), (0 : Fin (m + 2))) ∉ r₀.vars := by
      classical
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hmem)
      have hterm : ((0 : Fin (m + 2)), (0 : Fin (m + 2))) ∈
          ((-1 : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R) ^ (j.succ : ℕ) *
            MvPolynomial.X (0, j.succ)).vars ∪
            (A.submatrix Fin.succ j.succ.succAbove).det.vars :=
        MvPolynomial.vars_mul _ _ hj
      rcases Finset.mem_union.mp hterm with hleft | hright
      · have hleft' := MvPolynomial.vars_mul _ _ hleft
        rcases Finset.mem_union.mp hleft' with hsgn | hX
        · have hC : ((-1 : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R) ^ (j.succ : ℕ)) =
              MvPolynomial.C ((-1 : R) ^ (j.succ : ℕ)) := by
            rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, ← map_pow MvPolynomial.C]
          rw [hC, MvPolynomial.vars_C] at hsgn
          exact Finset.notMem_empty _ hsgn
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX
          exact Fin.succ_ne_zero j (congr_arg Prod.snd hX).symm
      · rw [submatrix_succ_mvPolynomialX R j.succ.succAbove] at hright
        obtain ⟨p, _, hp⟩ := MvPolynomial.mem_vars_rename _ _ hright
        exact Fin.succ_ne_zero p.1 (congr_arg Prod.fst hp)
    have hnot_dvd : ¬ m₀ ∣ r₀ := by
      rintro ⟨q, hq⟩
      have hfac : A.det = m₀ * (MvPolynomial.X (0, 0) + q) := by
        rw [hdet, hq, mul_add]
      let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
      let P : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) R := σ.permMatrix R
      let s : Fin (m + 2) × Fin (m + 2) → R := fun p ↦ P p.1 p.2
      have h0ne1 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
      have heval_det : MvPolynomial.eval s A.det = -1 := by
        rw [eval_det_mvPolynomialX]
        change P.det = -1
        rw [_root_.Matrix.det_permutation, Equiv.Perm.sign_swap h0ne1]
        simp
      have heval_m₀ : MvPolynomial.eval s m₀ = 0 := by
        dsimp only [m₀]
        rw [← submatrix_succ_mvPolynomialX R Fin.succ, (MvPolynomial.eval s).map_det]
        have hmapP : (A.submatrix Fin.succ Fin.succ).map (MvPolynomial.eval s) =
            P.submatrix Fin.succ Fin.succ := by
          ext i j
          simp [A, s]
        change ((A.submatrix Fin.succ Fin.succ).map (MvPolynomial.eval s)).det = 0
        rw [hmapP]
        refine _root_.Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ ?_
        change P (0 : Fin (m + 1)).succ k.succ = 0
        rw [Fin.succ_zero_eq_one]
        simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        have hswap : σ 1 = 0 := Equiv.swap_apply_right 0 1
        rw [hswap]
        exact ite_eq_right (Fin.succ_ne_zero k).symm
      have heq := congr_arg (MvPolynomial.eval s) hfac
      rw [heval_det, map_mul, heval_m₀, zero_mul] at heq
      exact neg_ne_zero.mpr (one_ne_zero' R) heq
    rw [hdet]
    exact MvPolynomial.irreducible_mul_X_add m₀ r₀ (0, 0) hm₀.ne_zero h00_m₀ h00_r₀
      (hm₀.isRelPrime_iff_not_dvd.mpr hnot_dvd)

/-- Over any integral domain `R` and nonempty finite index type `m`, the generic determinant
`(mvPolynomialX m m R).det` is irreducible. -/
theorem irreducible_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [CommRing R] [IsDomain R] : Irreducible (mvPolynomialX m m R).det := by
  let n := Fintype.card m
  have hn : 0 < n := Fintype.card_pos
  let e : m ≃ Fin n := Fintype.equivFin m
  let Φ := MvPolynomial.renameEquiv R (Equiv.prodCongr e e)
  have hmap : Φ (mvPolynomialX m m R).det = (mvPolynomialX (Fin n) (Fin n) R).det := by
    rw [AlgEquiv.map_det]
    have hmat : (mvPolynomialX m m R).map Φ = (mvPolynomialX (Fin n) (Fin n) R).submatrix e e := by
      ext i j
      simp [Φ, mvPolynomialX_apply]
    change (Φ.toAlgHom.toRingHom.mapMatrix (mvPolynomialX m m R)).det = _
    have hmat' : Φ.toAlgHom.toRingHom.mapMatrix (mvPolynomialX m m R) =
        (mvPolynomialX (Fin n) (Fin n) R).submatrix e e := hmat
    rw [hmat', _root_.Matrix.det_submatrix_equiv_self e]
  rw [← (MulEquiv.irreducible_iff Φ.toMulEquiv)]
  change Irreducible (Φ (mvPolynomialX m m R).det)
  rw [hmap]
  exact irreducible_det_mvPolynomialX_fin hn

/-- Over any unique factorization domain `R` and nonempty finite index type `m`, the generic
determinant `(mvPolynomialX m m R).det` is prime. -/
theorem prime_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    Prime (mvPolynomialX m m R).det :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_det_mvPolynomialX

/-- Over any unique factorization domain `R` and nonempty finite index type `m`, the quotient of
`MvPolynomial (m × m) R` by the generic determinant is an integral domain. -/
theorem isDomain_quotient_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    IsDomain (MvPolynomial (m × m) R ⧸ Ideal.span {(mvPolynomialX m m R).det}) := by
  rw [Ideal.Quotient.isDomain_iff_prime,
    Ideal.span_singleton_prime prime_det_mvPolynomialX.ne_zero]
  exact prime_det_mvPolynomialX

end Matrix

end Irreducible

/-! ### Entrywise relative primality -/

namespace Matrix

open _root_.Matrix

section RelPrime

/-- For `2 ≤ Fintype.card m` over an integral domain `R`, every coordinate variable
`MvPolynomial.X (i, j)` is relatively prime to `(mvPolynomialX m m R).det`. -/
theorem isRelPrime_X_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    [IsDomain R] (hm : 2 ≤ Fintype.card m) (i j : m) :
    IsRelPrime (MvPolynomial.X (i, j) : MvPolynomial (m × m) R) (mvPolynomialX m m R).det := by
  rw [(MvPolynomial.prime_X (R := R) (i := (i, j))).irreducible.isRelPrime_iff_not_dvd]
  rintro ⟨q, hq⟩
  have hnt : Nontrivial m := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j', hj'⟩ := exists_ne j
  let σ : Equiv.Perm m := Equiv.swap i j'
  let P : _root_.Matrix m m R := σ.permMatrix R
  let s : m × m → R := fun p ↦ P p.1 p.2
  have hPij : P i j = 0 := by
    simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    have hσi : σ i = j' := Equiv.swap_apply_left i j'
    rw [hσi]
    exact ite_eq_right hj'
  have hPdet_ne : P.det ≠ 0 := by
    rw [_root_.Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have heval := congr_arg (MvPolynomial.eval s) hq
  rw [eval_det_mvPolynomialX, map_mul, MvPolynomial.eval_X] at heval
  have hPeq : (_root_.Matrix.of fun a b : m ↦ s (a, b)) = P := by
    ext a b
    rfl
  rw [hPeq] at heval
  change P.det = P i j * MvPolynomial.eval s q at heval
  rw [hPij, zero_mul] at heval
  exact hPdet_ne heval

end RelPrime

/-! ### Concrete and boundary-sharpness witnesses -/

section Witnesses

/-- Over `ℤ`, the generic `2 × 2` determinant is irreducible. -/
theorem irreducible_det_mvPolynomialX_fin_two_int :
    Irreducible (mvPolynomialX (Fin 2) (Fin 2) ℤ).det :=
  irreducible_det_mvPolynomialX_fin (R := ℤ) (n := 2) (by decide)

/-- The `0 × 0` generic determinant equals `1`, so it is not irreducible over any commutative ring
(showing `[Nonempty m]` / `0 < n` is sharp). -/
theorem not_irreducible_det_mvPolynomialX_isEmpty {R : Type*} [CommRing R] :
    ¬ Irreducible (mvPolynomialX (Fin 0) (Fin 0) R).det := by
  intro h
  rw [_root_.Matrix.det_fin_zero] at h
  exact h.not_isUnit isUnit_one

/-- For `Fin 1`, `(mvPolynomialX (Fin 1) (Fin 1) R).det = MvPolynomial.X (0, 0)`, so entrywise
relative primality fails over every nontrivial commutative ring (showing `2 ≤ Fintype.card m` is
sharp). -/
theorem not_isRelPrime_X_det_mvPolynomialX_fin_one {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsRelPrime (MvPolynomial.X ((0 : Fin 1), (0 : Fin 1)) : MvPolynomial (Fin 1 × Fin 1) R)
      (mvPolynomialX (Fin 1) (Fin 1) R).det := by
  intro h
  rw [_root_.Matrix.det_fin_one, mvPolynomialX_apply] at h
  have hu : IsUnit (MvPolynomial.X ((0 : Fin 1), (0 : Fin 1)) : MvPolynomial (Fin 1 × Fin 1) R) :=
    h dvd_rfl dvd_rfl
  have hu0 : IsUnit (0 : R) := by
    simpa using hu.map (MvPolynomial.constantCoeff (σ := Fin 1 × Fin 1) (R := R))
  exact not_isUnit_zero hu0

end Witnesses

end Matrix

end PaperLib
