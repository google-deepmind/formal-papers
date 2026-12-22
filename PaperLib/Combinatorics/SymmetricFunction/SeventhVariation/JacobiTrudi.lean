module

public import Mathlib.Data.Int.Interval
public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.InternalQuotient
public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.PerfectClosure

import TauCeti.Combinatorics.Young.BoxShuffle
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Jacobi–Trudi Identities and Skew Schur Elements in Macdonald's 7th Variation

Over a finite field $F = \mathbb{F}_q$ and commutative $F$-algebra $A$, we prove the $(E, H)$
recurrence, invert the upper-unitriangular $\mathbb{Z} \times \mathbb{Z}$ matrices $H(V)$ and
$E(V)$ when Frobenius is bijective on $A$, define skew Schur elements $S_{\lambda/\mu}(V)$, and
establish the first and dual Jacobi–Trudi identities.

## Main declarations

- `SeventhVariation.frobeniusAlgEquiv`, `SeventhVariation.frobeniusAlgEquiv_zpow_natCast`,
  `SeventhVariation.frobeniusAlgEquiv_zpow_add`, `SeventhVariation.map_frobeniusAlgEquiv_zpow`:
  $\mathbb{Z}$-powers of a bijective $F$-Frobenius endomorphism.
- `SeventhVariation.extendedSingleRowExp`, `SeventhVariation.seventhH_mul_mvQAlternant_staircase`,
  `SeventhVariation.sum_frobenius_seventhE_mul_seventhH`: extended single-row bialternant relation
  and Frobenius-twisted $(E, H)$ recurrence.
- `SeventhVariation.intTriMul`, `SeventhVariation.seventhHMatrix`,
  `SeventhVariation.seventhEMatrix`, `SeventhVariation.intTriMul_seventhHMatrix_seventhEMatrix`,
  `SeventhVariation.intTriMul_seventhEMatrix_seventhHMatrix`: interval-finite $\mathbb{Z} \times
  \mathbb{Z}$ upper-triangular multiplication and mutual inverses $H(V), E(V)$.
- `SeventhVariation.seventhSkewSchur`, `SeventhVariation.seventhSkewSchur_eq_det`,
  `SeventhVariation.det_submatrix_seventhHMatrix_eq_seventhSkewSchur`,
  `SeventhVariation.seventhSchur_eq_det_seventhH`,
  `SeventhVariation.seventhSkewSchur_eq_det_seventhE`,
  `SeventhVariation.seventhSkewSchur_eq_zero_unless_colLen_sub_mem`,
  `SeventhVariation.seventhSkewSchur_eq_zero_of_not_le`, `SeventhVariation.seventhSkewSchur_self`,
  `SeventhVariation.seventhSkewSchur_bot_right`, `SeventhVariation.seventhSchur_eq_det_seventhE`,
  `SeventhVariation.map_seventhSkewSchur`,
  `SeventhVariation.seventhSkewSchur_mvQPoly_zmodTwo_witness`: skew Schur elements, first and dual
  Jacobi–Trudi identities, vanishing criteria, functoriality, and concrete $\mathbb{F}_2$ witness.

## References

* Darij Grinberg, *The V/L recursion for Macdonald's 7th Variation Schur polynomials*,
  arXiv:2605.26775 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section
namespace SeventhVariation
open Finset MvPolynomial

local instance instJacobiTrudiModuleFiniteSpanRange {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {ι : Type*} [Finite ι] (f : ι → M) :
    Module.Finite R (Submodule.span R (Set.range f)) :=
  Module.Finite.span_of_finite R (Set.finite_range f)

/-! ### 1. Bijective Frobenius `AlgEquiv` and $\mathbb{Z}$-Powers -/

section FrobeniusAlgEquiv
variable (F A : Type*) [Field F] [Fintype F] [CommRing A] [Algebra F A]
/-- The $F$-algebra automorphism `A ≃ₐ[F] A` induced by a bijective $F$-Frobenius endomorphism. -/
noncomputable def frobeniusAlgEquiv (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) :
    A ≃ₐ[F] A := AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F A) hφ

/-- Definitional expansion of `SeventhVariation.frobeniusAlgEquiv`. -/
theorem frobeniusAlgEquiv_def (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) :
    frobeniusAlgEquiv F A hφ = AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F A) hφ := rfl

/-- Applying `SeventhVariation.frobeniusAlgEquiv` agrees with `FiniteField.frobeniusAlgHom`. -/
@[simp, grind =] theorem frobeniusAlgEquiv_apply
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) (a : A) :
    frobeniusAlgEquiv F A hφ a = FiniteField.frobeniusAlgHom F A a := rfl

/-- Natural-number $\mathbb{Z}$-powers of `frobeniusAlgEquiv` agree with powers of Frobenius. -/
theorem frobeniusAlgEquiv_zpow_natCast
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) (m : ℕ) (a : A) :
    (frobeniusAlgEquiv F A hφ ^ (m : ℤ)) a = ((FiniteField.frobeniusAlgHom F A) ^ m) a := by
  rw [zpow_natCast]; induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgHom.mul_apply, ih, frobeniusAlgEquiv_apply]

/-- Addition law for $\mathbb{Z}$-powers of `SeventhVariation.frobeniusAlgEquiv`. -/
theorem frobeniusAlgEquiv_zpow_add (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (m n : ℤ) (a : A) : (frobeniusAlgEquiv F A hφ ^ (m + n)) a =
      (frobeniusAlgEquiv F A hφ ^ m) ((frobeniusAlgEquiv F A hφ ^ n) a) := by
  rw [zpow_add, AlgEquiv.mul_apply]
end FrobeniusAlgEquiv

/-- Algebra homomorphisms commute with $\mathbb{Z}$-powers of `frobeniusAlgEquiv`. -/
theorem map_frobeniusAlgEquiv_zpow {F A B : Type*} [Field F] [Fintype F] [CommRing A]
    [Algebra F A] [CommRing B] [Algebra F B]
    (hφA : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (hφB : Function.Bijective (FiniteField.frobeniusAlgHom F B)) (ψ : A →ₐ[F] B) (m : ℤ) (a : A) :
    ψ ((frobeniusAlgEquiv F A hφA ^ m) a) = (frobeniusAlgEquiv F B hφB ^ m) (ψ a) := by
  have hnat : ∀ (k : ℕ) (x : A), ψ ((frobeniusAlgEquiv F A hφA ^ (k : ℤ)) x) =
      (frobeniusAlgEquiv F B hφB ^ (k : ℤ)) (ψ x) := fun k x ↦ by
    rw [frobeniusAlgEquiv_zpow_natCast, frobeniusAlgEquiv_zpow_natCast,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, map_pow]
  rcases m with k | k
  · exact hnat k a
  · rw [Int.negSucc_eq]; apply (frobeniusAlgEquiv F B hφB ^ ((k + 1 : ℕ) : ℤ)).injective
    rw [← hnat (k + 1), ← frobeniusAlgEquiv_zpow_add, ← frobeniusAlgEquiv_zpow_add,
      show ((k + 1 : ℕ) : ℤ) + -((k : ℤ) + 1) = 0 by omega, zpow_zero, zpow_zero,
      AlgEquiv.one_apply, AlgEquiv.one_apply]

/-! ### 2. Extended Single-Row Bialternant and the $(E, H)$ Recurrence -/

private noncomputable abbrev universalVarSubspace (F : Type*) [Field F] (n : ℕ) :=
  Submodule.span F (Set.range (X : Fin n → MvPolynomial (Fin n) F))

private noncomputable def universalVarBasis (F : Type*) [Field F] (n : ℕ) :
    Module.Basis (Fin n) F (universalVarSubspace F n) :=
  let xW : Fin n → universalVarSubspace F n :=
    fun j ↦ ⟨X j, Submodule.subset_span (Set.mem_range_self j)⟩
  Module.Basis.mk (v := xW)
    (hli := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have hval : ∑ k : Fin n, C (c k) * X k = 0 := by
        simpa [xW, smul_eq_C_mul] using congrArg Subtype.val hc
      simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using
        congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff (Finsupp.single j 1)) hval)
    (hsp := by
      rintro ⟨p, hp⟩ _; obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hp
      rw [show (⟨∑ j, c j • X j, hp⟩ : universalVarSubspace F n) = ∑ j, c j • xW j by
        ext; simp [xW]]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

@[simp] private lemma universalVarBasis_coe (F : Type*) [Field F] (n : ℕ) (j : Fin n) :
    (universalVarBasis F n j : MvPolynomial (Fin n) F) = X j := by simp [universalVarBasis]

private lemma finrank_universalVarSubspace (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (universalVarSubspace F n) = n :=
  (Module.finrank_eq_card_basis (universalVarBasis F n)).trans (Fintype.card_fin n)

private lemma aeval_basis_injOn_universalVarSubspace (F : Type*) [Field F] {A : Type*}
    [CommRing A] [Algebra F A] {V : Submodule F A} {n : ℕ} (b : Module.Basis (Fin n) F V) :
    Set.InjOn (aeval (R := F) (fun j : Fin n ↦ (b j : A))) (universalVarSubspace F n) ∧
      (universalVarSubspace F n).map
        (aeval (R := F) (fun j : Fin n ↦ (b j : A))).toLinearMap = V := by
  let ψ : MvPolynomial (Fin n) F →ₐ[F] A := aeval (fun j ↦ (b j : A))
  refine ⟨fun p hp q hq hpq ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
      ((universalVarSubspace F n).sub_mem hp hq)
    have hsum : V.subtype (∑ j : Fin n, c j • b j) = 0 := by
      simpa [ψ, map_sum, map_smul] using
        (show ψ (∑ j, c j • X j) = 0 by rw [hc, map_sub, hpq, sub_self])
    exact sub_eq_zero.mp (by
      rw [← hc]; simp [Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext hsum)])
  · dsimp only [universalVarSubspace]; rw [Submodule.map_span, ← Set.range_comp,
      show (ψ.toLinearMap ∘ (X : Fin n → MvPolynomial (Fin n) F)) = V.subtype ∘ b by
        ext j; simp [ψ]]
    have hmap := congrArg (Submodule.map V.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap; exact hmap

/-- The exponent tuple $\gamma^{(r)} = ((r + n - 1)_+, n - 2, \dots, 0)$ extending `(r) + δ_n`. -/
def extendedSingleRowExp (n : ℕ) (r : ℤ) (j : Fin n) : ℕ :=
  if (j : ℕ) = 0 then (r + (n : ℤ) - 1).toNat else n - 1 - j

/-- Multiplying $H_r(W)$ by $A_{\delta_n}$ gives $A_{\gamma^{(r)}}$ for $r > -n$. -/
theorem seventhH_mul_mvQAlternant_staircase (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n)
    {r : ℤ} (hr : -(n : ℤ) < r) :
    seventhH F (Submodule.span F
        (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))) r *
      mvQAlternant F n (staircase n) = mvQAlternant F n (extendedSingleRowExp n r) := by
  change seventhH F (universalVarSubspace F n) r * mvQAlternant F n (staircase n) = _
  rcases le_or_gt 0 r with hr0 | hrneg
  · rw [seventhH_def, ite_eq_left hr0, seventhSchur_eq_aeval_basis F (universalVarBasis F n),
      show aeval (fun i : Fin n ↦ (universalVarBasis F n i : MvPolynomial (Fin n) F)) =
        AlgHom.id F _ from algHom_ext fun j ↦ by simp, AlgHom.id_apply,
      mvSeventhSchur_mul_staircase F n ((YoungDiagram.le_rect_iff.mp le_rfl).1.trans hn)]
    congr 1; ext j
    simp only [YoungDiagram.rowLen_rect, staircase_def, extendedSingleRowExp]
    split_ifs <;> omega
  · rw [seventhH_neg F _ hrneg, zero_mul]
    let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨(-r).toNat, by omega⟩
    have hj : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
    exact (qAlternant_col_eq F X hj (by
      dsimp [extendedSingleRowExp, j₀, j₁]; rw [ite_eq_right (by omega)]; omega)).symm

private lemma seventhE_congr {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]
    {U₁ U₂ : Submodule F A} [Module.Finite F U₁] [Module.Finite F U₂] (h : U₁ = U₂) (r : ℤ) :
    seventhE F U₁ r = seventhE F U₂ r := by subst h; rfl

private lemma seventhH_congr {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]
    {U₁ U₂ : Submodule F A} [Module.Finite F U₁] [Module.Finite F U₂] (h : U₁ = U₂) (r : ℤ) :
    seventhH F U₁ r = seventhH F U₂ r := by subst h; rfl

private lemma seventhSchur_congr {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]
    {U₁ U₂ : Submodule F A} [Module.Finite F U₁] [Module.Finite F U₂] (h : U₁ = U₂)
    (lam : YoungDiagram) : seventhSchur F U₁ lam = seventhSchur F U₂ lam := by subst h; rfl

/-- Fundamental Frobenius-twisted $(E, H)$ recurrence on a finite-dimensional $F$-subspace $V$:
$\sum_{p=0}^{\dim_F V} (-1)^p \varphi^{r-1}(E_p(V)) H_{r-p}(V) = 0$ for $r \ge 1$. -/
theorem sum_frobenius_seventhE_mul_seventhH (F : Type*) [Field F] [Fintype F] {A : Type*}
    [CommRing A] [Algebra F A] (V : Submodule F A) [Module.Finite F V] {r : ℕ} (hr : 1 ≤ r) :
    ∑ p ∈ Finset.range (Module.finrank F V + 1),
      (-1 : A) ^ p * ((FiniteField.frobeniusAlgHom F A) ^ (r - 1)) (seventhE F V p) *
        seventhH F V ((r : ℤ) - (p : ℤ)) = 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
  · rw [h0, sum_range_one]; simp [seventhH_finrank_zero_of_pos F V h0 (by omega : (0 : ℤ) < r)]
  · obtain ⟨m, hm⟩ : ∃ m, Module.finrank F V = m + 1 := ⟨Module.finrank F V - 1, by omega⟩
    let S := MvPolynomial (Fin (m + 1)) F; let W := universalVarSubspace F (m + 1)
    let φ : S →ₐ[F] S := (FiniteField.frobeniusAlgHom F S) ^ (r - 1)
    have hroot : ∀ i : Fin (m + 1), ∑ p ∈ range (m + 2), (-1 : S) ^ p * φ (seventhE F W p) *
        (X i : S) ^ (Nat.card F ^ (m + 1 - p + (r - 1))) = 0 := fun i ↦ by
      have hev : (Polynomial.evalRingHom (X i : S)) (subspacePoly F W) = 0 :=
        eval_subspacePoly_mem F W (Submodule.subset_span (Set.mem_range_self i))
      rw [subspacePoly_eq_sum_seventhE F W, finrank_universalVarSubspace, map_sum] at hev
      have hφev := congrArg φ hev; rw [map_zero, map_sum] at hφev
      refine (sum_congr rfl fun p _ ↦ ?_).trans hφev
      simp only [map_mul, map_pow, map_neg, map_one, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]; congr 1
      rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply F S (r - 1) (X i), ← pow_mul, ← pow_add,
        Nat.add_comm (r - 1)]
    let minor (i : Fin (m + 1)) : S := (Matrix.of fun (i' : Fin m) (j' : Fin m) ↦
      (X (i.succAbove i') : S) ^ (Nat.card F ^ (m - 1 - (j' : ℕ)))).det
    have hlaplace : ∀ p ∈ range (m + 2), mvQAlternant F (m + 1)
        (extendedSingleRowExp (m + 1) ((r : ℤ) - p)) = ∑ i : Fin (m + 1),
          (-1 : S) ^ (i : ℕ) * (X i : S) ^ (Nat.card F ^ (m + 1 - p + (r - 1))) * minor i := by
      intro p hp; have hp_le : p ≤ m + 1 := Nat.le_of_lt_succ (mem_range.mp hp)
      rw [mvQAlternant_def, qAlternant_def, Matrix.det_succ_column_zero]
      refine sum_congr rfl fun i _ ↦ ?_; rw [Matrix.of_apply, show extendedSingleRowExp (m + 1)
        ((r : ℤ) - p) 0 = m + 1 - p + (r - 1) by
          simp only [extendedSingleRowExp, Fin.val_zero, ↓reduceIte]; omega]
      refine congrArg (_ * ·) (congrArg Matrix.det (Matrix.ext fun i' j' ↦ ?_))
      simp only [Matrix.submatrix_apply, Matrix.of_apply, extendedSingleRowExp, Fin.val_succ,
        Nat.succ_ne_zero, ↓reduceIte]
      exact congrArg (fun k ↦ (X (i.succAbove i') : S) ^ (Nat.card F ^ k)) (by omega)
    have hmul_zero : (∑ p ∈ range (m + 2), (-1 : S) ^ p * φ (seventhE F W p) *
        seventhH F W ((r : ℤ) - p)) * mvQAlternant F (m + 1) (staircase (m + 1)) = 0 := by
      rw [sum_mul]; have hrew : ∀ p ∈ range (m + 2), (-1 : S) ^ p * φ (seventhE F W p) *
          seventhH F W ((r : ℤ) - p) * mvQAlternant F (m + 1) (staircase (m + 1)) =
          ∑ i : Fin (m + 1), (-1 : S) ^ (i : ℕ) * minor i * ((-1 : S) ^ p * φ (seventhE F W p) *
            (X i : S) ^ (Nat.card F ^ (m + 1 - p + (r - 1)))) := fun p hp ↦ by
        have hp_le : p ≤ m + 1 := Nat.le_of_lt_succ (mem_range.mp hp)
        rw [mul_assoc (_ * _), seventhH_mul_mvQAlternant_staircase F (n := m + 1) (by omega)
          (r := (r : ℤ) - p) (by omega), hlaplace p hp, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [sum_congr rfl hrew, sum_comm]
      exact sum_eq_zero fun i _ ↦ by rw [← mul_sum, hroot i, mul_zero]
    let b : Module.Basis (Fin (m + 1)) F V := Module.finBasisOfFinrankEq F V hm
    let ψ : S →ₐ[F] A := aeval (fun j ↦ (b j : A))
    obtain ⟨hψ_inj, hW_map⟩ := aeval_basis_injOn_universalVarSubspace F b
    have huniv := congrArg ψ ((mul_eq_zero.mp hmul_zero).resolve_right
      (mvQAlternant_staircase_ne_zero F (m + 1)))
    rw [map_zero, map_sum] at huniv; rw [hm]; refine (sum_congr rfl fun p _ ↦ ?_).symm.trans huniv
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, map_pow, map_seventhE F ψ _ hψ_inj,
      map_seventhH F ψ _ hψ_inj, seventhE_congr hW_map, seventhH_congr hW_map]

/-! ### 3. Locally Finite $\mathbb{Z} \times \mathbb{Z}$ Product and Matrices $H(V), E(V)$ -/

/-- Interval matrix multiplication on $\mathbb{Z} \times \mathbb{Z}$ matrices. -/
def intTriMul {R : Type*} [Semiring R] (M N : Matrix ℤ ℤ R) : Matrix ℤ ℤ R :=
  Matrix.of fun i k ↦ ∑ j ∈ Finset.Icc i k, M i j * N j k

/-- Definitional expansion of `SeventhVariation.intTriMul`. -/
theorem intTriMul_def {R : Type*} [Semiring R] (M N : Matrix ℤ ℤ R) :
    intTriMul M N = Matrix.of fun i k ↦ ∑ j ∈ Finset.Icc i k, M i j * N j k := rfl

/-- Entrywise evaluation of `SeventhVariation.intTriMul`. -/
@[simp, grind =] theorem intTriMul_apply {R : Type*} [Semiring R] (M N : Matrix ℤ ℤ R) (i k : ℤ) :
    intTriMul M N i k = ∑ j ∈ Finset.Icc i k, M i j * N j k := rfl

/-- Below the main diagonal (`k < i`), `SeventhVariation.intTriMul M N i k` vanishes. -/
theorem intTriMul_eq_zero_of_lt {R : Type*} [Semiring R] (M N : Matrix ℤ ℤ R) {i k : ℤ}
    (hik : k < i) : intTriMul M N i k = 0 := by
  rw [intTriMul_apply, Icc_eq_empty (not_le_of_gt hik), sum_empty]

/-- Every interval product `SeventhVariation.intTriMul M N` is upper triangular. -/
theorem isUpperTriangular_intTriMul {R : Type*} [Semiring R] (M N : Matrix ℤ ℤ R) :
    (intTriMul M N).IsUpperTriangular := fun _ _ hik ↦ intTriMul_eq_zero_of_lt M N hik

private lemma intTriMul_apply_eq_sum_of_subset {R : Type*} [Semiring R] {M N : Matrix ℤ ℤ R}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) {i k : ℤ} {S : Finset ℤ}
    (hS : Icc i k ⊆ S) : intTriMul M N i k = ∑ j ∈ S, M i j * N j k :=
  sum_subset hS fun j _ hj ↦ (not_and_or.mp (mem_Icc.not.mp hj)).elim
    (fun hji ↦ by rw [hM (not_le.mp hji), zero_mul])
    (fun hkj ↦ by rw [hN (not_le.mp hkj), mul_zero])

/-- Associativity of `SeventhVariation.intTriMul` on upper-triangular matrices. -/
theorem intTriMul_assoc {R : Type*} [Semiring R] {L M N : Matrix ℤ ℤ R} (hL : L.IsUpperTriangular)
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) :
    intTriMul (intTriMul L M) N = intTriMul L (intTriMul M N) := by
  ext i l; let S := Icc (min i l - 1) (max i l + 1)
  have hmin := min_le_left i l; have hmax := le_max_right i l
  have hsub : ∀ {a b : ℤ}, min i l - 1 ≤ a → b ≤ max i l + 1 → Icc a b ⊆ S := by
    intro a b ha hb x hx; dsimp [S]; rw [mem_Icc] at hx ⊢; omega
  rw [intTriMul_apply_eq_sum_of_subset (isUpperTriangular_intTriMul L M) hN (hsub (by omega)
      (by omega)), intTriMul_apply_eq_sum_of_subset hL (isUpperTriangular_intTriMul M N)
      (hsub (by omega) (by omega))]
  trans ∑ k ∈ S, ∑ j ∈ S, L i j * M j k * N k l
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkS := mem_Icc.mp (show k ∈ Icc (min i l - 1) (max i l + 1) from hk)
    rw [intTriMul_apply_eq_sum_of_subset hL hM (hsub (by omega) hkS.2), sum_mul]
  · rw [sum_comm]; refine sum_congr rfl fun j hj ↦ ?_
    have hjS := mem_Icc.mp (show j ∈ Icc (min i l - 1) (max i l + 1) from hj)
    rw [intTriMul_apply_eq_sum_of_subset hM hN (hsub hjS.1 (by omega)), mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Right identity law `intTriMul M 1 = M` for upper-triangular matrices. -/
theorem intTriMul_one {R : Type*} [Semiring R] {M : Matrix ℤ ℤ R} (hM : M.IsUpperTriangular) :
    intTriMul M 1 = M := Matrix.ext fun i k ↦ (lt_or_ge k i).elim
  (fun hik ↦ (intTriMul_eq_zero_of_lt M 1 hik).trans (hM hik).symm) fun hik ↦ by
    rw [intTriMul_apply, sum_eq_single k (fun j _ hjk ↦ by simp [Matrix.one_apply_ne hjk])
      (fun hkI ↦ False.elim (hkI (mem_Icc.mpr ⟨hik, le_rfl⟩)))]; simp

/-- Left identity law `intTriMul 1 M = M` for upper-triangular matrices. -/
theorem one_intTriMul {R : Type*} [Semiring R] {M : Matrix ℤ ℤ R} (hM : M.IsUpperTriangular) :
    intTriMul 1 M = M := Matrix.ext fun i k ↦ (lt_or_ge k i).elim
  (fun hik ↦ (intTriMul_eq_zero_of_lt 1 M hik).trans (hM hik).symm) fun hik ↦ by
    rw [intTriMul_apply, sum_eq_single i (fun j _ hji ↦ by
      simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun hiI ↦ False.elim (hiI (mem_Icc.mpr ⟨le_rfl, hik⟩)))]; simp

private abbrev shiftIdx (a : ℤ) (m : ℕ) (u : Fin m) : ℤ := a + (u : ℤ)

private lemma submatrix_shift_mul_eq_intTriMul {R : Type*} [Semiring R] {M N : Matrix ℤ ℤ R}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (a : ℤ) (m : ℕ) (u w : Fin m) :
    (M.submatrix (shiftIdx a m) (shiftIdx a m) * N.submatrix (shiftIdx a m) (shiftIdx a m)) u w =
      intTriMul M N (a + (u : ℤ)) (a + (w : ℤ)) := by
  let g : Fin m ↪ ℤ :=
    ⟨shiftIdx a m, fun x y hxy ↦ by dsimp [shiftIdx] at hxy; exact Fin.ext (by omega)⟩
  have hsub : Icc (a + (u : ℤ)) (a + (w : ℤ)) ⊆ univ.map g := fun j hj ↦ by
    rw [mem_Icc] at hj; have hu := u.isLt; have hw := w.isLt
    exact mem_map.mpr ⟨⟨(j - a).toNat, by omega⟩, mem_univ _, by
      change a + (((j - a).toNat : ℕ) : ℤ) = j; omega⟩
  rw [intTriMul_apply_eq_sum_of_subset hM hN hsub, Matrix.mul_apply, sum_map]; rfl

section SeventhMatrices
variable (F A : Type*) [Field F] [Fintype F] [CommRing A] [Algebra F A]
variable (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) (V : Submodule F A)
  [Module.Finite F V]
/-- The upper-unitriangular matrix $H(V)_{i, j} = \varphi^{i+1}(H_{j-i}(V))$. -/
noncomputable def seventhHMatrix : Matrix ℤ ℤ A :=
  Matrix.of fun i j ↦ (frobeniusAlgEquiv F A hφ ^ (i + 1)) (seventhH F V (j - i))

/-- Definitional expansion of `SeventhVariation.seventhHMatrix`. -/
theorem seventhHMatrix_def : seventhHMatrix F A hφ V =
    Matrix.of fun i j ↦ (frobeniusAlgEquiv F A hφ ^ (i + 1)) (seventhH F V (j - i)) := rfl

/-- Entrywise evaluation of `SeventhVariation.seventhHMatrix`. -/
@[simp, grind =] theorem seventhHMatrix_apply (i j : ℤ) : seventhHMatrix F A hφ V i j =
    (frobeniusAlgEquiv F A hφ ^ (i + 1)) (seventhH F V (j - i)) := rfl

/-- `SeventhVariation.seventhHMatrix` is upper triangular. -/
theorem isUpperTriangular_seventhHMatrix : (seventhHMatrix F A hφ V).IsUpperTriangular := by
  intro i j hij; dsimp at hij; rw [seventhHMatrix_apply, seventhH_neg F V (by omega), map_zero]

/-- Diagonal entries of `SeventhVariation.seventhHMatrix` equal `1`. -/
theorem seventhHMatrix_diag (i : ℤ) : seventhHMatrix F A hφ V i i = 1 := by
  rw [seventhHMatrix_apply, sub_self, seventhH_zero, map_one]

/-- The signed upper-unitriangular matrix $E(V)_{i, j} = (-1)^{j-i} \varphi^j(E_{j-i}(V))$. -/
noncomputable def seventhEMatrix : Matrix ℤ ℤ A := Matrix.of fun i j ↦
  (Int.negOnePow (j - i) : A) * (frobeniusAlgEquiv F A hφ ^ j) (seventhE F V (j - i))

/-- Definitional expansion of `SeventhVariation.seventhEMatrix`. -/
theorem seventhEMatrix_def : seventhEMatrix F A hφ V = Matrix.of fun i j ↦
    (Int.negOnePow (j - i) : A) * (frobeniusAlgEquiv F A hφ ^ j) (seventhE F V (j - i)) := rfl

/-- Entrywise evaluation of `SeventhVariation.seventhEMatrix`. -/
@[simp, grind =] theorem seventhEMatrix_apply (i j : ℤ) : seventhEMatrix F A hφ V i j =
    (Int.negOnePow (j - i) : A) * (frobeniusAlgEquiv F A hφ ^ j) (seventhE F V (j - i)) := rfl

/-- `SeventhVariation.seventhEMatrix` is upper triangular. -/
theorem isUpperTriangular_seventhEMatrix : (seventhEMatrix F A hφ V).IsUpperTriangular := by
  intro i j hij; dsimp at hij
  rw [seventhEMatrix_apply, seventhE_neg F V (by omega), map_zero, mul_zero]

/-- Diagonal entries of `SeventhVariation.seventhEMatrix` equal `1`. -/
theorem seventhEMatrix_diag (i : ℤ) : seventhEMatrix F A hφ V i i = 1 := by
  simp [seventhEMatrix_apply]

/-- Right inverse identity $H(V) \cdot E(V) = 1$. -/
theorem intTriMul_seventhHMatrix_seventhEMatrix :
    intTriMul (seventhHMatrix F A hφ V) (seventhEMatrix F A hφ V) = 1 := by
  ext i k; rcases lt_trichotomy k i with hik | rfl | hik
  · rw [intTriMul_eq_zero_of_lt _ _ hik, Matrix.one_apply_ne (ne_of_gt hik)]
  · rw [intTriMul_apply, Icc_self, sum_singleton, seventhHMatrix_diag, seventhEMatrix_diag,
      mul_one, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne (ne_of_lt hik), intTriMul_apply]
    let r : ℕ := (k - i).toNat; let φ := frobeniusAlgEquiv F A hφ; have hr1 : 1 ≤ r := by omega
    have hbij : ∑ j ∈ Icc i k, seventhHMatrix F A hφ V i j * seventhEMatrix F A hφ V j k =
        ∑ p ∈ range (r + 1), (φ ^ (i + 1)) ((-1 : A) ^ p *
          ((FiniteField.frobeniusAlgHom F A) ^ (r - 1)) (seventhE F V p) *
          seventhH F V ((r : ℤ) - (p : ℤ))) := by
      refine sum_nbij (fun j ↦ (k - j).toNat) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_coe, mem_Icc] at hj₁ hj₂; dsimp only at h; omega
      · intro p hp; simp only [mem_coe, mem_range] at hp
        exact ⟨k - (p : ℤ), mem_coe.mpr (mem_Icc.mpr ⟨by dsimp [r] at hp; omega, by omega⟩),
          by dsimp only; omega⟩
      · intro j hj; simp only [mem_Icc] at hj; set p : ℕ := (k - j).toNat
        rw [seventhHMatrix_apply, seventhEMatrix_apply, show k - j = (p : ℤ) by omega,
          show j - i = (r : ℤ) - (p : ℤ) by omega, Int.cast_negOnePow_natCast, map_mul, map_mul,
          map_pow, map_neg, map_one, ← frobeniusAlgEquiv_zpow_natCast F A hφ (r - 1),
          ← frobeniusAlgEquiv_zpow_add F A hφ (i + 1) ((r - 1 : ℕ) : ℤ),
          show (i + 1) + ((r - 1 : ℕ) : ℤ) = k by omega]; ring
    rw [hbij, ← map_sum]; set n := Module.finrank F V
    let term (p : ℕ) : A := (-1 : A) ^ p *
      ((FiniteField.frobeniusAlgHom F A) ^ (r - 1)) (seventhE F V p) * seventhH F V ((r : ℤ) - p)
    have hmax1 : ∑ p ∈ range (r + 1), term p = ∑ p ∈ range (max r n + 1), term p :=
      sum_subset (range_mono (by omega)) fun p _ hp ↦ by
        rw [mem_range, not_lt] at hp; dsimp [term]; rw [seventhH_neg F V (by omega), mul_zero]
    have hmax2 : ∑ p ∈ range (n + 1), term p = ∑ p ∈ range (max r n + 1), term p :=
      sum_subset (range_mono (by omega)) fun p _ hp ↦ by
        rw [mem_range, not_lt] at hp; dsimp [term]
        rw [seventhE_of_finrank_lt F V (by omega), map_zero, mul_zero, zero_mul]
    change (φ ^ (i + 1)) (∑ p ∈ range (r + 1), term p) = 0
    rw [hmax1, ← hmax2, sum_frobenius_seventhE_mul_seventhH F V hr1, map_zero]

private lemma submatrix_shift_seventhH_seventhE (a : ℤ) (m : ℕ) :
    ((seventhHMatrix F A hφ V).submatrix (shiftIdx a m) (shiftIdx a m)).IsUpperUnitriangular ∧
      (seventhHMatrix F A hφ V).submatrix (shiftIdx a m) (shiftIdx a m) *
        (seventhEMatrix F A hφ V).submatrix (shiftIdx a m) (shiftIdx a m) = 1 := by
  have hf : StrictMono (shiftIdx a m) := fun u w huw ↦ by
    have hlt : (u : ℕ) < (w : ℕ) := huw; dsimp only [shiftIdx]; omega
  refine ⟨(Matrix.isUpperUnitriangular_def _).mpr
    ⟨(isUpperTriangular_seventhHMatrix F A hφ V).submatrix_of_strictMono hf, fun _ ↦ by simp⟩, ?_⟩
  ext u w; rw [submatrix_shift_mul_eq_intTriMul (isUpperTriangular_seventhHMatrix F A hφ V)
    (isUpperTriangular_seventhEMatrix F A hφ V) a m u w, intTriMul_seventhHMatrix_seventhEMatrix]
  rcases eq_or_ne u w with rfl | huw
  · simp
  · rw [Matrix.one_apply_ne (fun h ↦ huw (Fin.ext (by omega))), Matrix.one_apply_ne huw]

/-- Left inverse identity $E(V) \cdot H(V) = 1$, deduced from finite interval truncations. -/
theorem intTriMul_seventhEMatrix_seventhHMatrix :
    intTriMul (seventhEMatrix F A hφ V) (seventhHMatrix F A hφ V) = 1 := by
  ext a c; rcases lt_or_ge c a with hca | hac
  · rw [intTriMul_eq_zero_of_lt _ _ hca, Matrix.one_apply_ne (ne_of_gt hca)]
  · let m : ℕ := (c - a + 1).toNat
    obtain ⟨hH_uni, hHE⟩ := submatrix_shift_seventhH_seventhE F A hφ V a m
    set H_fin := (seventhHMatrix F A hφ V).submatrix (shiftIdx a m) (shiftIdx a m)
    set E_fin := (seventhEMatrix F A hφ V).submatrix (shiftIdx a m) (shiftIdx a m)
    have hEH : E_fin * H_fin = 1 := by
      rw [show E_fin = H_fin⁻¹ by rw [← one_mul E_fin,
        ← Matrix.nonsing_inv_mul H_fin hH_uni.isUnit_det, Matrix.mul_assoc, hHE, mul_one],
        Matrix.nonsing_inv_mul H_fin hH_uni.isUnit_det]
    let u₀ : Fin m := ⟨0, by omega⟩; let w₀ : Fin m := ⟨m - 1, by omega⟩
    have hentry := submatrix_shift_mul_eq_intTriMul (isUpperTriangular_seventhEMatrix F A hφ V)
      (isUpperTriangular_seventhHMatrix F A hφ V) a m u₀ w₀
    rw [hEH, show a + (u₀ : ℤ) = a by dsimp [u₀]; omega,
      show a + (w₀ : ℤ) = c by dsimp [w₀, m]; omega] at hentry; rw [← hentry]
    rcases eq_or_ne a c with rfl | hac_eq
    · rw [show u₀ = w₀ from Fin.ext (by dsimp [u₀, w₀, m]; omega)]; simp
    · rw [Matrix.one_apply_ne (fun h ↦ hac_eq (by
        have hv := congrArg Fin.val h; dsimp [u₀, w₀, m] at hv; omega)),
        Matrix.one_apply_ne hac_eq]

/-! ### 4. Skew Schur Elements, Truncation Independence, and First Jacobi–Trudi -/

/-- Skew 7th-variation Schur element $S_{\lambda/\mu}(V) \in A$. -/
noncomputable def seventhSkewSchur (lam mu : YoungDiagram) : A :=
  let k := max (lam.colLen 0) (mu.colLen 0)
  (Matrix.of fun i j : Fin k ↦ (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen j : ℤ) - (j : ℤ)))
    (seventhH F V ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det

/-- Definitional expansion of `SeventhVariation.seventhSkewSchur`. -/
theorem seventhSkewSchur_def (lam mu : YoungDiagram) : seventhSkewSchur F A hφ V lam mu =
    let k := max (lam.colLen 0) (mu.colLen 0)
    (Matrix.of fun i j : Fin k ↦ (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen j : ℤ) - (j : ℤ)))
      (seventhH F V ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det := rfl

private noncomputable abbrev skewJTMatrix (k : ℕ) (lam mu : YoungDiagram) :
    Matrix (Fin k) (Fin k) A := Matrix.of fun i j : Fin k ↦
  (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen j : ℤ) - (j : ℤ)))
    (seventhH F V ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))

private lemma det_seventhSkewSchur_succ {lam mu : YoungDiagram} {m : ℕ}
    (hlam : lam.colLen 0 ≤ m) (hmu : mu.colLen 0 ≤ m) :
    (skewJTMatrix F A hφ V (m + 1) lam mu).det = (skewJTMatrix F A hφ V m lam mu).det := by
  let N := skewJTMatrix F A hφ V (m + 1) lam mu
  have hlam_m := YoungDiagram.rowLen_eq_zero_iff.mpr hlam
  have hmu_m := YoungDiagram.rowLen_eq_zero_iff.mpr hmu
  rw [Matrix.det_succ_row N (Fin.last m), sum_eq_single (Fin.last m)]
  · rw [show (-1 : A) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 by
        rw [Fin.val_last, ← two_mul, pow_mul]; simp,
      show N (Fin.last m) (Fin.last m) = 1 by simp [N, Fin.val_last, hlam_m, hmu_m], one_mul,
      one_mul]; exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [N, Fin.succAbove_last])
  · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj; have := j'.isLt
    have hzero : N (Fin.last m) j'.castSucc = 0 := by
      simp only [N, skewJTMatrix, Matrix.of_apply, Fin.val_last, Fin.val_castSucc, hlam_m,
        Nat.cast_zero]; rw [seventhH_neg F V (by omega), map_zero]
    rw [hzero, mul_zero, zero_mul]
  · intro hmem; exact False.elim (hmem (mem_univ _))

/-- Truncation independence of `seventhSkewSchur` for $k \ge \max(\lambda'_0, \mu'_0)$. -/
theorem seventhSkewSchur_eq_det {lam mu : YoungDiagram} {k : ℕ}
    (hlam : lam.colLen 0 ≤ k) (hmu : mu.colLen 0 ≤ k) : seventhSkewSchur F A hφ V lam mu =
    (Matrix.of fun i j : Fin k ↦ (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen j : ℤ) - (j : ℤ)))
      (seventhH F V ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (max_le hlam hmu); clear hlam hmu
  rw [seventhSkewSchur_def]; dsimp only; induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, det_seventhSkewSchur_succ F A hφ V
      ((le_max_left _ _).trans (Nat.le_add_right _ d))
      ((le_max_right _ _).trans (Nat.le_add_right _ d)), ih]

/-- Presentation of `SeventhVariation.seventhSkewSchur` as a $k \times k$ minor of $H(V)$. -/
theorem det_submatrix_seventhHMatrix_eq_seventhSkewSchur {lam mu : YoungDiagram} {k : ℕ}
    (hlam : lam.colLen 0 ≤ k) (hmu : mu.colLen 0 ≤ k) :
    ((seventhHMatrix F A hφ V).submatrix (fun x : Fin k ↦ (mu.rowLen x : ℤ) - 1 - (x : ℤ))
      (fun y : Fin k ↦ (lam.rowLen y : ℤ) - 1 - (y : ℤ))).det =
      seventhSkewSchur F A hφ V lam mu := by
  rw [seventhSkewSchur_eq_det F A hφ V hlam hmu, ← Matrix.det_transpose]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.submatrix_apply, seventhHMatrix_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  exact congrArg₂ (fun e x ↦ (frobeniusAlgEquiv F A hφ ^ e) (seventhH F V x)) (by ring) (by ring)
end SeventhMatrices

private lemma recurrence_step_from_range_sum {R : Type*} [CommRing R] {n m : ℕ} (c : ℕ → R)
    (hc0 : c 0 = 1) (f : ℕ → R) (hsum : ∑ p ∈ range (n + 1), (-1 : R) ^ p * c p * f (m - p) = 0) :
    f m = ∑ p ∈ Icc 1 n, (-1 : R) ^ (p - 1) * c p * f (m - p) := by
  have hrange : range (n + 1) = insert 0 (Icc 1 n) := by
    ext p; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, sum_insert (by simp), pow_zero, hc0, one_mul, one_mul, Nat.sub_zero] at hsum
  have hneg : ∑ p ∈ Icc 1 n, (-1 : R) ^ p * c p * f (m - p) =
      - ∑ p ∈ Icc 1 n, (-1 : R) ^ (p - 1) * c p * f (m - p) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.mp hp).1; simp [pow_add]
  rw [hneg] at hsum; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)

private def recUniversalUpTo {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → ℕ → R) :
    ℕ → ℕ → Fin n → R
  | 0, k, r => if k = n - 1 - (r : ℕ) then 1 else 0
  | d + 1, k, r => if k < n + d then recUniversalUpTo n a d k r
      else ∑ p ∈ Icc 1 n, a k p * recUniversalUpTo n a d (k - p) r

private lemma eq_sum_recUniversalUpTo {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a : ℕ → ℕ → R) (f : ℕ → R) (hf : ∀ m, n ≤ m → f m = ∑ p ∈ Icc 1 n, a m p * f (m - p)) :
    ∀ (d m : ℕ), m < n + d → f m = ∑ r : Fin n, f (n - 1 - (r : ℕ)) * recUniversalUpTo n a d m r
  | 0, m, hm => by
    let r₀ : Fin n := ⟨n - 1 - m, by omega⟩; rw [sum_eq_single r₀]
    · simp only [recUniversalUpTo, ite_eq_left (by dsimp [r₀]; omega : m = n - 1 - (r₀ : ℕ)),
        mul_one]; congr 1; dsimp [r₀]; omega
    · intro r _ hr; simp only [recUniversalUpTo,
        ite_eq_right (fun heq ↦ hr (Fin.ext (by dsimp [r₀]; omega)) : ¬ m = n - 1 - (r : ℕ)),
        mul_zero]
    · intro hmem; exact False.elim (hmem (mem_univ r₀))
  | d + 1, m, hm => by
    if hlt : m < n + d then
      simp only [recUniversalUpTo, ite_eq_left hlt]; exact eq_sum_recUniversalUpTo hn a f hf d m hlt
    else
      rw [hf m (by omega), show ∑ p ∈ Icc 1 n, a m p * f (m - p) = ∑ p ∈ Icc 1 n, ∑ r : Fin n,
          f (n - 1 - (r : ℕ)) * (a m p * recUniversalUpTo n a d (m - p) r) from
        sum_congr rfl fun p hp ↦ by
          have hp1 : 1 ≤ p := (mem_Icc.mp hp).1
          rw [eq_sum_recUniversalUpTo hn a f hf d (m - p) (by omega), mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring, sum_comm]
      exact sum_congr rfl fun r _ ↦ by simp only [recUniversalUpTo, ite_eq_right hlt, mul_sum]

/-- **First Jacobi–Trudi identity in Macdonald's 7th variation**: for $\lambda'_0 \le \dim_F V$
and $k \ge \lambda'_0$, $S_\lambda(V) = \det(\varphi^{-j}(H_{\lambda_i - i + j}(V)))$. -/
theorem seventhSchur_eq_det_seventhH (F A : Type*) [Field F] [Fintype F] [CommRing A]
    [Algebra F A] (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) (V : Submodule F A)
    [Module.Finite F V] {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ Module.finrank F V) {k : ℕ}
    (hk : lam.colLen 0 ≤ k) :
    seventhSchur F V lam = (Matrix.of fun i j : Fin k ↦ (frobeniusAlgEquiv F A hφ ^ (-(j : ℤ)))
      (seventhH F V ((lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))).det := by
  set n := Module.finrank F V with hn_def
  have hdet_eq : ∀ (m : ℕ) (hm : lam.colLen 0 ≤ m), (Matrix.of fun i j : Fin m ↦
      (frobeniusAlgEquiv F A hφ ^ (-(j : ℤ)))
        (seventhH F V ((lam.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))).det =
      seventhSkewSchur F A hφ V lam ⊥ := fun m hm ↦ by
    rw [seventhSkewSchur_eq_det F A hφ V hm (by simp [YoungDiagram.colLen_bot])]
    congr 1; ext i j; simp [YoungDiagram.rowLen_bot]
  rw [hdet_eq k hk, ← hdet_eq n hlam]; rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · obtain rfl : lam = ⊥ := by
      ext ⟨i, j⟩; refine ⟨fun hmem ↦ ?_, fun hmem ↦ False.elim (YoungDiagram.notMem_bot _ hmem)⟩
      have := YoungDiagram.lt_colLen_zero_of_mem hmem; omega
    have : IsEmpty (Fin n) := hn0 ▸ Fin.isEmpty
    rw [seventhSchur_bot]; exact Matrix.det_isEmpty.symm
  · let S := MvPolynomial (Fin n) F; let S_hat := ColimitFrobPerfection F S
    let ι : S →ₐ[F] S_hat := ColimitFrobPerfection.of F S
    have hι_inj : Function.Injective ι := ColimitFrobPerfection.of_injective F S
    let W := universalVarSubspace F n; let W_hat : Submodule F S_hat := W.map ι.toLinearMap
    let hφ_hat := bijective_frobeniusAlgHom_colimitFrobPerfection F S
    let φ_hat := frobeniusAlgEquiv F S_hat hφ_hat
    have hdimW_hat : Module.finrank F W_hat = n :=
      (LinearEquiv.ofBijective (ι.toLinearMap.submoduleMap W)
        ⟨LinearMap.submoduleMap_injective_of_injOn hι_inj.injOn,
          LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm.trans
        (finrank_universalVarSubspace F n)
    let c_hat (m p : ℕ) : S_hat := (φ_hat ^ ((m : ℤ) - n)) (seventhE F W_hat p)
    let a (m p : ℕ) : S_hat := (-1 : S_hat) ^ (p - 1) * c_hat m p
    let Y (u : Fin n) (m : ℕ) : S_hat := ι (X u) ^ (Nat.card F ^ m)
    have hY_rec : ∀ (u : Fin n) (m : ℕ), n ≤ m → Y u m = ∑ p ∈ Icc 1 n, a m p * Y u (m - p) :=
      fun u m hm ↦ recurrence_step_from_range_sum (c_hat m) (by simp [c_hat]) (Y u) (by
        have hev : (Polynomial.evalRingHom (ι (X u))) (subspacePoly F W_hat) = 0 :=
          eval_subspacePoly_mem F W_hat
            (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self u)))
        rw [subspacePoly_eq_sum_seventhE F W_hat, hdimW_hat, map_sum] at hev
        have hd_cast : ((m - n : ℕ) : ℤ) = (m : ℤ) - n := by omega
        have hφev := congrArg (φ_hat ^ ((m - n : ℕ) : ℤ)) hev; rw [map_zero, map_sum] at hφev
        refine (sum_congr rfl fun p hp ↦ ?_).trans hφev
        have hp_le : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hp)
        simp only [map_mul, map_pow, map_neg, map_one, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X, Y, c_hat]; rw [← hd_cast]; congr 1
        rw [frobeniusAlgEquiv_zpow_natCast, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
          ← pow_mul, ← pow_add, show m - n + (n - p) = m - p by omega])
    let T (k : Fin n) (m : ℕ) : S_hat := (φ_hat ^ (-(k : ℤ))) (seventhH F W_hat (m - (n - 1 - k)))
    have hT_rec : ∀ (k : Fin n) (m : ℕ), n ≤ m → T k m = ∑ p ∈ Icc 1 n, a m p * T k (m - p) :=
      fun k m hm ↦ recurrence_step_from_range_sum (c_hat m) (by simp [c_hat]) (T k) (by
        let r : ℕ := m - (n - 1 - (k : ℕ)); have hr1 : 1 ≤ r := by have := k.isLt; omega
        have hr_sum :=
          congrArg (φ_hat ^ (-(k : ℤ))) (sum_frobenius_seventhE_mul_seventhH F W_hat hr1)
        rw [hdimW_hat, map_zero, map_sum] at hr_sum
        refine (sum_congr rfl fun p hp ↦ ?_).trans hr_sum
        have hp_le : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hp)
        simp only [map_mul, map_pow, map_neg, map_one, T, c_hat]
        rw [← frobeniusAlgEquiv_zpow_natCast F S_hat hφ_hat (r - 1),
          ← frobeniusAlgEquiv_zpow_add F S_hat hφ_hat (-(k : ℤ)) ((r - 1 : ℕ) : ℤ),
          show -(k : ℤ) + ((r - 1 : ℕ) : ℤ) = (m : ℤ) - n by have := k.isLt; dsimp [r]; omega,
          show (r : ℤ) - p = ((m - p : ℕ) : ℤ) - ((n : ℤ) - 1 - k) by
            have := k.isLt; dsimp [r]; omega])
    let α (j : Fin n) : ℕ := lam.rowLen j + staircase n j
    let C_mat := Matrix.of fun r j : Fin n ↦ recUniversalUpTo n a (α j + 1) (α j) r
    have hY_mat : (Matrix.of fun u j : Fin n ↦ Y u (α j)) =
        (Matrix.of fun u r : Fin n ↦ Y u (staircase n r)) * C_mat := by
      ext u j; rw [Matrix.of_apply, eq_sum_recUniversalUpTo hn_pos a (Y u) (hY_rec u)
        (α j + 1) (α j) (by omega), Matrix.mul_apply]; rfl
    have hT_mat : (Matrix.of fun k j : Fin n ↦ T k (α j)) =
        (Matrix.of fun k r : Fin n ↦ T k (staircase n r)) * C_mat := by
      ext k j; rw [Matrix.of_apply, eq_sum_recUniversalUpTo hn_pos a (T k) (hT_rec k)
        (α j + 1) (α j) (by omega), Matrix.mul_apply]; rfl
    have hL_det : (Matrix.of fun k r : Fin n ↦ T k (staircase n r)).det = 1 := by
      refine (Matrix.det_of_isLowerTriangular _ fun k r hkr ↦ ?_).trans (prod_eq_one fun k _ ↦ ?_)
      · have hk_lt : (k : ℕ) < (r : ℕ) := hkr
        have hneg : ((staircase n r : ℕ) : ℤ) - ((n : ℤ) - 1 - k) < 0 := by
          have := k.isLt; have := r.isLt; simp only [staircase_def]; omega
        simp only [Matrix.of_apply, T, seventhH_neg F W_hat hneg, map_zero]
      · have hzero : ((staircase n k : ℕ) : ℤ) - ((n : ℤ) - 1 - k) = 0 := by
          have := k.isLt; simp only [staircase_def]; omega
        simp only [Matrix.of_apply, T, hzero, seventhH_zero, map_one]
    have hY_det_eq : ∀ β : Fin n → ℕ, (Matrix.of fun u j : Fin n ↦ Y u (β j)).det =
        ι (mvQAlternant F n β) := fun β ↦ by
      rw [mvQAlternant_def, qAlternant_def, AlgHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun u j ↦ by simp [Y])
    have hschur_mul : seventhSchur F W_hat lam * ι (mvQAlternant F n (staircase n)) =
        ι (mvQAlternant F n (staircase n)) * C_mat.det := by
      have hW_schur : seventhSchur F W lam = mvSeventhSchur F n lam := by
        rw [seventhSchur_eq_aeval_basis F (universalVarBasis F n),
          show aeval (fun j : Fin n ↦ (universalVarBasis F n j : S)) = AlgHom.id F S
            from algHom_ext fun j ↦ by simp; rfl, AlgHom.id_apply]
      rw [← map_seventhSchur F ι W hι_inj.injOn, ← map_mul, hW_schur,
        mvSeventhSchur_mul_staircase F n hlam, ← hY_det_eq α, hY_mat, Matrix.det_mul, hY_det_eq]
    have hst_ne : ι (mvQAlternant F n (staircase n)) ≠ 0 := fun h0 ↦
      mvQAlternant_staircase_ne_zero F n (hι_inj (h0.trans (map_zero ι).symm))
    let JT_hat := Matrix.of fun i k : Fin n ↦
      (φ_hat ^ (-(k : ℤ))) (seventhH F W_hat ((lam.rowLen i : ℤ) - i + k))
    have hJT_eq_T : JT_hat.transpose = Matrix.of fun k j : Fin n ↦ T k (α j) := by
      ext k j; simp only [JT_hat, Matrix.transpose_apply, Matrix.of_apply, T, α, staircase_def]
      congr 2; have := j.isLt; omega
    have hperf_eq : seventhSchur F W_hat lam = JT_hat.det := by
      rw [mul_left_cancel₀ hst_ne ((mul_comm _ _).trans hschur_mul)]; symm
      rw [← Matrix.det_transpose, hJT_eq_T, hT_mat, Matrix.det_mul, hL_det, one_mul]
    let b : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hn_def.symm
    let g : S →ₐ[F] A := aeval (fun u ↦ (b u : A))
    obtain ⟨hg_inj, hW_map⟩ := aeval_basis_injOn_universalVarSubspace F b
    have hpowA : Function.Bijective (fun x : A ↦ x ^ Nat.card F) := by
      simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using hφ
    let ψ : S_hat →ₐ[F] A := ColimitFrobPerfection.lift hpowA g
    have hψ_comp : ψ.comp ι = g := ColimitFrobPerfection.lift_comp_of hpowA g
    have hψ_inj : Set.InjOn ψ W_hat := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ h12
      rw [hg_inj hp₁ hp₂ (by simpa [← AlgHom.comp_apply, hψ_comp] using h12)]
    have hW_hat_map : W_hat.map ψ.toLinearMap = V := by
      dsimp [W_hat]; rw [← Submodule.map_comp, ← AlgHom.comp_toLinearMap, hψ_comp, hW_map]
    have hperf := congrArg ψ hperf_eq
    rw [map_seventhSchur F ψ W_hat hψ_inj, seventhSchur_congr hW_hat_map, AlgHom.map_det] at hperf
    refine hperf.trans ?_; congr 1; ext i j
    simp only [JT_hat, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [map_frobeniusAlgEquiv_zpow hφ_hat hφ ψ, map_seventhH F ψ W_hat hψ_inj,
      seventhH_congr hW_hat_map]

/-! ### 5. Dual Skew Jacobi–Trudi, Vanishing, and Functoriality -/

section DualJacobiTrudi
variable (F A : Type*) [Field F] [Fintype F] [CommRing A] [Algebra F A]
variable (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A)) (V : Submodule F A)
  [Module.Finite F V]
private lemma sum_fin_colLen_eq_card (mu : YoungDiagram) {p : ℕ} (hp : mu.rowLen 0 ≤ p) :
    ∑ j : Fin p, mu.colLen j = mu.card := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ mu.colLen j), ← mu.card_transpose,
    YoungDiagram.card_eq_sum_range_rowLen mu.transpose (N := p)
      (by rw [YoungDiagram.colLen_transpose]; exact hp)]
  simp only [YoungDiagram.rowLen_transpose]

/-- **Dual skew Jacobi–Trudi identity**: for $\lambda_0 \le p$ and $\mu_0 \le p$,
$S_{\lambda/\mu}(V) = \det(\varphi^{j - \mu'_j}(E_{\lambda'_i - \mu'_j - i + j}(V)))$. -/
theorem seventhSkewSchur_eq_det_seventhE {lam mu : YoungDiagram} {p : ℕ}
    (hlam : lam.rowLen 0 ≤ p) (hmu : mu.rowLen 0 ≤ p) : seventhSkewSchur F A hφ V lam mu =
    (Matrix.of fun i j : Fin p ↦ (frobeniusAlgEquiv F A hφ ^ ((j : ℤ) - (mu.colLen j : ℤ)))
      (seventhE F V ((lam.colLen i : ℤ) - (mu.colLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det := by
  let s := max (lam.colLen 0) (mu.colLen 0); have hlam_s : lam.colLen 0 ≤ s := le_max_left _ _
  have hmu_s : mu.colLen 0 ≤ s := le_max_right _ _; let f := shiftIdx (-(s : ℤ)) (s + p)
  obtain ⟨hH_uni, hHE⟩ := submatrix_shift_seventhH_seventhE F A hφ V (-(s : ℤ)) (s + p)
  set H_fin := (seventhHMatrix F A hφ V).submatrix f f
  set E_fin := (seventhEMatrix F A hφ V).submatrix f f
  let e : Fin p ⊕ Fin s ≃ Fin (s + p) := (Equiv.sumComm (Fin p) (Fin s)).trans finSumFinEquiv
  let σ := lam.boxShufflePerm hlam_s hlam; let τ := mu.boxShufflePerm hmu_s hmu
  have key := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    H_fin E_fin hHE hH_uni.det_eq_one e σ τ
  have hH_minor : H_fin.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr) =
      ((seventhHMatrix F A hφ V).submatrix (fun x : Fin s ↦ (mu.rowLen x : ℤ) - 1 - x)
        (fun y : Fin s ↦ (lam.rowLen y : ℤ) - 1 - y)).submatrix Fin.revPerm Fin.revPerm := by
    ext x y; simp only [H_fin, e, σ, τ, f, shiftIdx, Matrix.submatrix_apply, Function.comp_apply,
      Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
      YoungDiagram.boxShufflePerm_apply_val, Fin.val_castAdd, YoungDiagram.boxShuffle_def,
      x.isLt, y.isLt, ↓reduceIte, Fin.revPerm_apply, Fin.val_rev]
    have hx := x.isLt; have hy := y.isLt; congr 1 <;> omega
  rw [hH_minor, Matrix.det_submatrix_equiv_self,
    det_submatrix_seventhHMatrix_eq_seventhSkewSchur F A hφ V hlam_s hmu_s,
    YoungDiagram.sign_boxShufflePerm, YoungDiagram.sign_boxShufflePerm] at key
  have hf_inl : ∀ (ν : YoungDiagram) (hνs : ν.colLen 0 ≤ s) (hνp : ν.rowLen 0 ≤ p) (i : Fin p),
      f ((ν.boxShufflePerm hνs hνp) (e (Sum.inl i))) = (i : ℤ) - ν.colLen i := by
    intro ν hνs hνp i; have hcol : ν.colLen i ≤ s := (ν.colLen_anti 0 i (Nat.zero_le _)).trans hνs
    simp only [f, shiftIdx, e, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl,
      finSumFinEquiv_apply_right, YoungDiagram.boxShufflePerm_apply_val, Fin.val_natAdd,
      YoungDiagram.boxShuffle_def, show ¬(s + (i : ℕ) < s) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]; omega
  let M_unsigned : Matrix (Fin p) (Fin p) A := Matrix.of fun i j ↦
    (frobeniusAlgEquiv F A hφ ^ ((j : ℤ) - mu.colLen j))
      (seventhE F V ((lam.colLen i : ℤ) - mu.colLen j - i + j))
  let rSign (i : Fin p) : A := (Int.negOnePow ((i : ℤ) - lam.colLen i) : A)
  let cSign (j : Fin p) : A := (Int.negOnePow ((j : ℤ) - mu.colLen j) : A)
  have hE_entries : E_fin.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl) =
      Matrix.of fun i j : Fin p ↦
        rSign i * (Matrix.of fun i' j' : Fin p ↦ cSign j' * M_unsigned i' j') i j := by
    ext i j; simp only [E_fin, Matrix.submatrix_apply, Function.comp_apply, seventhEMatrix_apply,
      Matrix.of_apply, M_unsigned, rSign, cSign]
    rw [hf_inl lam hlam_s hlam i, hf_inl mu hmu_s hmu j]
    have hsp : (Int.negOnePow (((j : ℤ) - mu.colLen j) - ((i : ℤ) - lam.colLen i)) : A) =
        rSign i * cSign j := by
      dsimp [rSign, cSign]; rw [Int.negOnePow_sub, mul_comm]; push_cast; rfl
    rw [hsp, show ((j : ℤ) - mu.colLen j) - ((i : ℤ) - lam.colLen i) =
      (lam.colLen i : ℤ) - mu.colLen j - i + j by ring, mul_assoc]
  have hE_det : (E_fin.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det =
      ((∏ i : Fin p, rSign i) * ∏ j : Fin p, cSign j) * M_unsigned.det := by
    rw [hE_entries, Matrix.det_mul_column rSign, Matrix.det_mul_row cSign, mul_assoc]
  have hprod_signs : (∏ i : Fin p, rSign i) * (∏ j : Fin p, cSign j) =
      (-1 : A) ^ lam.card * (-1 : A) ^ mu.card := by
    rw [← prod_mul_distrib]
    have hpair : ∀ j : Fin p, rSign j * cSign j =
        (-1 : A) ^ lam.colLen j * (-1 : A) ^ mu.colLen j := fun j ↦ by
      have hunit : Int.negOnePow ((j : ℤ) - lam.colLen j) *
          Int.negOnePow ((j : ℤ) - mu.colLen j) =
          Int.negOnePow (lam.colLen j) * Int.negOnePow (mu.colLen j) := by
        rw [← Int.negOnePow_add, ← Int.negOnePow_add, show ((j : ℤ) - lam.colLen j) +
          ((j : ℤ) - mu.colLen j) = 2 * (j : ℤ) - (lam.colLen j + mu.colLen j) by ring,
          Int.negOnePow_sub, Int.negOnePow_two_mul, one_mul]
      simpa only [rSign, cSign, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast] using
        congrArg (fun u : ℤˣ ↦ ((u : ℤ) : A)) hunit
    rw [prod_congr rfl fun j _ ↦ hpair j, prod_mul_distrib, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum, sum_fin_colLen_eq_card lam hlam, sum_fin_colLen_eq_card mu hmu]
  have hcast_sign : ∀ c : ℕ, ((((-1 : ℤˣ) ^ c : ℤˣ) : ℤ) : A) = (-1 : A) ^ c := fun c ↦ by
    rw [Units.val_pow_eq_pow_val]; push_cast; rfl
  rw [hE_det, hprod_signs, hcast_sign lam.card, hcast_sign mu.card] at key
  rw [key, ← mul_assoc, show (-1 : A) ^ lam.card * (-1 : A) ^ mu.card *
      ((-1 : A) ^ lam.card * (-1 : A) ^ mu.card) = 1 by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul]; simp,
    one_mul]

/-- Column-strip vanishing: if $\lambda'_j - \mu'_j \notin [0, \dim_F V]$ for some $j$, then
$S_{\lambda/\mu}(V) = 0$. -/
theorem seventhSkewSchur_eq_zero_unless_colLen_sub_mem {lam mu : YoungDiagram}
    (h : ∃ j : ℕ, (lam.colLen j : ℤ) - (mu.colLen j : ℤ) < 0 ∨
      (Module.finrank F V : ℤ) < (lam.colLen j : ℤ) - (mu.colLen j : ℤ)) :
    seventhSkewSchur F A hφ V lam mu = 0 := by
  obtain ⟨j₀, hj₀⟩ := h; let p := max (max (lam.rowLen 0) (mu.rowLen 0)) (j₀ + 1)
  have hlam_p : lam.rowLen 0 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
  have hmu_p : mu.rowLen 0 ≤ p := (le_max_right _ _).trans (le_max_left _ _)
  have hj₀_lt : j₀ < p := Nat.lt_of_succ_le (le_max_right _ _)
  have hpig : ∀ τ : Equiv.Perm (Fin p), ∃ u : Fin p, (u : ℕ) ≤ j₀ ∧ j₀ ≤ (τ u : ℕ) := fun τ ↦ by
    by_contra hall; push Not at hall
    let g : Fin (j₀ + 1) → Fin j₀ := fun u ↦
      ⟨(τ ⟨u.val, Nat.lt_of_lt_of_le u.isLt hj₀_lt⟩).val, hall _ (Nat.le_of_lt_succ u.isLt)⟩
    have hg_inj : Function.Injective g := fun u₁ u₂ h12 ↦ by
      have hv : (g u₁).val = (g u₂).val := congrArg Fin.val h12; dsimp [g] at hv
      have hτ : (⟨u₁.val, Nat.lt_of_lt_of_le u₁.isLt hj₀_lt⟩ : Fin p) =
          ⟨u₂.val, Nat.lt_of_lt_of_le u₂.isLt hj₀_lt⟩ := τ.injective (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) hτ)
    have hcard := Fintype.card_le_of_injective g hg_inj; simp only [Fintype.card_fin] at hcard
    omega
  rw [seventhSkewSchur_eq_det_seventhE F A hφ V hlam_p hmu_p, Matrix.det_apply']
  refine sum_eq_zero fun σ _ ↦ ?_
  have hprod_zero : (∏ j : Fin p, (frobeniusAlgEquiv F A hφ ^ ((j : ℤ) - mu.colLen j))
      (seventhE F V ((lam.colLen (σ j) : ℤ) - mu.colLen j - σ j + j))) = 0 := by
    rcases hj₀ with hneg | hgt
    · obtain ⟨j, hj_le, hσj_ge⟩ := hpig σ; refine prod_eq_zero (mem_univ j) ?_
      have := lam.colLen_anti j₀ (σ j) hσj_ge; have := mu.colLen_anti j j₀ hj_le
      rw [seventhE_neg F V (by omega), map_zero]
    · obtain ⟨i, hi_le, hσi_ge⟩ := hpig σ.symm
      refine prod_eq_zero (mem_univ (σ.symm i)) ?_; rw [Equiv.apply_symm_apply]
      have := lam.colLen_anti i j₀ hi_le; have := mu.colLen_anti j₀ (σ.symm i) hσi_ge
      rw [seventhE_of_finrank_lt F V (by omega), map_zero]
  simp [hprod_zero]

/-- If $\mu \not\le \lambda$, then `SeventhVariation.seventhSkewSchur` vanishes. -/
theorem seventhSkewSchur_eq_zero_of_not_le {lam mu : YoungDiagram} (h : ¬ mu ≤ lam) :
    seventhSkewSchur F A hφ V lam mu = 0 := by
  refine seventhSkewSchur_eq_zero_unless_colLen_sub_mem F A hφ V ?_
  by_contra hall; apply h; rintro ⟨i, j⟩ hij; push Not at hall
  have hj_le : (mu.colLen j : ℤ) ≤ lam.colLen j := by have := (hall j).1; omega
  exact YoungDiagram.mem_iff_lt_colLen.mpr
    (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hij) (Int.ofNat_le.mp hj_le))

/-- Diagonal skew Schur identity $S_{\lambda / \lambda}(V) = 1$. -/
@[simp, grind =] theorem seventhSkewSchur_self (lam : YoungDiagram) :
    seventhSkewSchur F A hφ V lam lam = 1 := by
  rw [seventhSkewSchur_def]; dsimp only
  refine (Matrix.det_of_isUpperTriangular ?_).trans (prod_eq_one fun i _ ↦ by simp)
  intro i j hij; have hj_lt : (j : ℕ) < (i : ℕ) := hij; have := lam.rowLen_anti j i hj_lt.le
  simp only [Matrix.of_apply]; rw [seventhH_neg F V (by omega), map_zero]

/-- Specializing the inner shape to `⊥` recovers $S_{\lambda / \bot}(V) = S_\lambda(V)$. -/
@[simp, grind =] theorem seventhSkewSchur_bot_right (lam : YoungDiagram) :
    seventhSkewSchur F A hφ V lam ⊥ = seventhSchur F V lam := by
  by_cases hlam : lam.colLen 0 ≤ Module.finrank F V
  · rw [seventhSkewSchur_eq_det F A hφ V hlam (by simp [YoungDiagram.colLen_bot]),
      seventhSchur_eq_det_seventhH F A hφ V hlam hlam]
    congr 1; ext i j; simp [YoungDiagram.rowLen_bot]
  · rw [seventhSchur_eq_zero_of_finrank_lt F V (lt_of_not_ge hlam)]
    refine seventhSkewSchur_eq_zero_unless_colLen_sub_mem F A hφ V ⟨0, Or.inr ?_⟩
    simp only [YoungDiagram.colLen_bot, Nat.cast_zero, sub_zero]
    exact_mod_cast lt_of_not_ge hlam

/-- **Dual Jacobi–Trudi identity for $S_\lambda(V)$**: for $\lambda'_0 \le \dim_F V$ and
$p \ge \lambda_0$, $S_\lambda(V) = \det\bigl(\varphi^j(E_{\lambda'_i - i + j}(V))\bigr)$. -/
theorem seventhSchur_eq_det_seventhE {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ Module.finrank F V) {p : ℕ} (hp : lam.rowLen 0 ≤ p) :
    seventhSchur F V lam = (Matrix.of fun i j : Fin p ↦ (frobeniusAlgEquiv F A hφ ^ (j : ℤ))
      (seventhE F V ((lam.colLen i : ℤ) - (i : ℤ) + (j : ℤ)))).det := by
  have hskew : seventhSchur F V lam = seventhSkewSchur F A hφ V lam ⊥ := by
    rw [seventhSchur_eq_det_seventhH F A hφ V hlam hlam,
      seventhSkewSchur_eq_det F A hφ V hlam (by simp [YoungDiagram.colLen_bot])]
    congr 1; ext i j; simp [YoungDiagram.rowLen_bot]
  rw [hskew, seventhSkewSchur_eq_det_seventhE F A hφ V hp (by simp [YoungDiagram.rowLen_bot])]
  congr 1; ext i j; simp [YoungDiagram.colLen_bot]
end DualJacobiTrudi

/-- Functoriality of `SeventhVariation.seventhSkewSchur` under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` between Frobenius-bijective $F$-algebras that is injective on `V`. -/
theorem map_seventhSkewSchur {F A B : Type*} [Field F] [Fintype F] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (hφA : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (hφB : Function.Bijective (FiniteField.frobeniusAlgHom F B)) (ψ : A →ₐ[F] B)
    (V : Submodule F A) [Module.Finite F V] (hψ : Set.InjOn ψ V) (lam mu : YoungDiagram) :
    ψ (seventhSkewSchur F A hφA V lam mu) =
      seventhSkewSchur F B hφB (V.map ψ.toLinearMap) lam mu := by
  rw [seventhSkewSchur_def, seventhSkewSchur_def]; dsimp only; rw [AlgHom.map_det]
  congr 1; ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    map_frobeniusAlgEquiv_zpow hφA hφB ψ, map_seventhH F ψ V hψ]

/-! ### 6. Concrete Non-Vacuity Witness over $\mathbb{F}_2$ -/

/-- Concrete witness over $\mathbb{F}_2$ in `MvQPoly 2 (ZMod 2)`: on the $2$-dimensional subspace
$V$ spanned by $X_0, X_1$, $\dim_{\mathbb{F}_2} V = 2$, $S_{(1^2)/(1)}(V) \ne 0$, and
$S_{(1^2)/\bot}(V) = S_{(1^2)}(V)$. -/
theorem seventhSkewSchur_mvQPoly_zmodTwo_witness :
    let hφ := bijective_frobeniusAlgHom_mvQPoly 2 (ZMod 2)
    let V : Submodule (ZMod 2) (MvQPoly 2 (ZMod 2)) := (Submodule.span (ZMod 2)
      (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))).map
      (mvPolynomialToMvQPoly 2 (ZMod 2)).toLinearMap
    Module.finrank (ZMod 2) V = 2 ∧
      seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V
        (YoungDiagram.rect 2 1) (YoungDiagram.rect 1 1) ≠ 0 ∧
      seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V (YoungDiagram.rect 2 1) ⊥ =
        seventhSchur (ZMod 2) V (YoungDiagram.rect 2 1) := by
  let hφ := bijective_frobeniusAlgHom_mvQPoly 2 (ZMod 2)
  let W := universalVarSubspace (ZMod 2) 2; let ι := mvPolynomialToMvQPoly 2 (ZMod 2)
  have hι_inj : Function.Injective ι := mvPolynomialToMvQPoly_injective 2 (ZMod 2)
  let V : Submodule (ZMod 2) (MvQPoly 2 (ZMod 2)) := W.map ι.toLinearMap
  have hdimW : Module.finrank (ZMod 2) W = 2 := finrank_universalVarSubspace (ZMod 2) 2
  have hdimV : Module.finrank (ZMod 2) V = 2 :=
    (LinearEquiv.ofBijective (ι.toLinearMap.submoduleMap W)
      ⟨LinearMap.submoduleMap_injective_of_injOn hι_inj.injOn,
        LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm.trans hdimW
  have hE1W_ne : seventhE (ZMod 2) W 1 ≠ 0 := fun hE1 ↦ by
    let ev : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] ZMod 2 := aeval ![(1 : ZMod 2), 0]
    have hev_prod : ev ((subspacePoly (ZMod 2) W).eval 1) = 0 := by
      have : Finite W := Module.finite_of_finite (ZMod 2); let _ : Fintype W := Fintype.ofFinite W
      rw [eval_subspacePoly_eq_prod, map_prod]
      exact prod_eq_zero (mem_univ ⟨X 0, Submodule.subset_span (Set.mem_range_self 0)⟩)
        (by simp only [ev, aeval_X, Matrix.cons_val_zero, Fin.isValue, map_add, map_one]; decide)
    have hev_E2 : ev (seventhE (ZMod 2) W 2) = 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
        seventhE_eq_qAlternant_pow_of_basis (ZMod 2) (universalVarBasis (ZMod 2) 2),
        Nat.card_zmod, show 2 - 1 = 1 from rfl, pow_one, ← aeval_mvQAlternant, mvQAlternant_def,
        qAlternant_def, Matrix.det_fin_two]; simp [ev, staircase_def]
    have hev_sum : ev ((subspacePoly (ZMod 2) W).eval 1) = 1 := by
      have hpoly := congrArg (fun P ↦ ev (Polynomial.eval 1 P))
        (subspacePoly_eq_sum_seventhE (ZMod 2) W)
      rw [hdimW, sum_range_succ, sum_range_succ, sum_range_one] at hpoly
      simpa [hE1, hev_E2] using hpoly
    exact one_ne_zero (hev_sum.symm.trans hev_prod)
  have hE1V_ne : seventhE (ZMod 2) V 1 ≠ 0 := by
    rw [← map_seventhE (ZMod 2) ι W hι_inj.injOn 1]
    exact fun h0 ↦ hE1W_ne (hι_inj (h0.trans (map_zero ι).symm))
  have hskew_ne : seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V
      (YoungDiagram.rect 2 1) (YoungDiagram.rect 1 1) ≠ 0 := by
    have h1 : (YoungDiagram.rect 2 1).rowLen 0 ≤ 1 := by
      simp [YoungDiagram.rowLen_rect]
    have h2 : (YoungDiagram.rect 1 1).rowLen 0 ≤ 1 := by
      simp [YoungDiagram.rowLen_rect]
    rw [seventhSkewSchur_eq_det_seventhE (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V h1 h2,
      Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, YoungDiagram.colLen_rect,
      Nat.zero_lt_one, ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℤ) - 1 - 0 + 0 = 1 by norm_num]
    exact fun h0 ↦ hE1V_ne ((frobeniusAlgEquiv _ _ hφ ^ _).injective (h0.trans (map_zero _).symm))
  exact ⟨hdimV, hskew_ne, seventhSkewSchur_bot_right _ _ hφ V _⟩
end SeventhVariation
