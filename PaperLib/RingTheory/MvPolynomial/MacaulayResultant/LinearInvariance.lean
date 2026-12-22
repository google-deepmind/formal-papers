module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Nullstellensatz

/-!
# Linear Transformation Invariance of the Macaulay Multivariate Resultant

Establishes full polynomial-ring linear transformation laws for
`PaperLib.MvPolynomial.multivariateResultant` over arbitrary commutative rings `R` and arbitrary
positive degree tuples `d : Fin n → ℕ`:

1. **Row-addition invariance** (`multivariateResultant_rowAdd`): replacing `F i` by
   `F i + C c * F j` when `i ≠ j` and `d i = d j` leaves `multivariateResultant` invariant.
2. **Variable linear change law** (`multivariateResultant_linearSubst`): for any `n ≥ 1`,
   arbitrary degrees `d : Fin n → ℕ` with `∀ i, 1 ≤ d i`, and any matrix
   `M : Matrix (Fin n) (Fin n) R`, substituting `X_i ↦ (M *ᵥ X)_i` via `MvPolynomial.linearSubst M`
   transforms the resultant by
   $$
     \mathrm{Res}_d(F \circ M) = (\det M)^{\prod_{j=0}^{n-1} d_j}\, \mathrm{Res}_d(F).
   $$
3. **Equation-block left linear action** (`multivariateResultant_blockMul_left`,
   `multivariateResultant_comp_linearForms_left`): left-multiplying an equal-degree block of `m`
   forms by `M : Matrix (Fin m) (Fin m) R` transforms the resultant by
   $(\det M)^{d_0^{m - 1} \prod_{j \ge m} d_j}$.
4. **Concrete `ℤ` examples** verifying `multivariateResultant_linearSubst` and mixed-degree
   `multivariateResultant_blockMul_left`.

## Main definitions

* `PaperLib.MvPolynomial.blockMulForms`: left matrix action on the first `m` forms of a tuple.

## Main results

* `PaperLib.MvPolynomial.multivariateResultant_toMvPolynomial_eq_det`.
* `PaperLib.MvPolynomial.blockMulForms_castAdd`,
  `PaperLib.MvPolynomial.blockMulForms_natAdd`, `PaperLib.MvPolynomial.blockMulForms_one`,
  `PaperLib.MvPolynomial.blockMulForms_mul`, `PaperLib.MvPolynomial.isHomogeneous_blockMulForms`.
* `PaperLib.MvPolynomial.multivariateResultant_rowAdd`.
* `PaperLib.MvPolynomial.multivariateResultant_linearSubst`.
* `PaperLib.MvPolynomial.multivariateResultant_blockMul_left`,
  `PaperLib.MvPolynomial.multivariateResultant_comp_linearForms_left`.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge University Press, 1916,
  `doi:10.3792/chmm/1263317740`.
* J.-P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991), 117–263,
  `doi:10.1016/0001-8708(91)90031-2`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. A. Cox, J. Little, and D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts in
  Mathematics 185, Springer, 2005, `doi:10.1007/b138611`.
* Aida Abiad, Antonina P. Khramova, *Constructing cospectral hypergraphs*, arXiv:2211.06087
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Linear forms determinant and row-block linear combinations -/

section LinearFormsDefs

/-- The resultant of the linear forms `M.toMvPolynomial` equals `M.det` (`1 ≤ n`). -/
theorem multivariateResultant_toMvPolynomial_eq_det {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    multivariateResultant hn (d := fun _ ↦ 1) (fun _ ↦ le_rfl) M.toMvPolynomial = M.det := by
  rw [multivariateResultant_one_eq_det hn (Matrix.toMvPolynomial_isHomogeneous M)]
  congr 1; ext i j
  rw [Matrix.of_apply, Matrix.toMvPolynomial, coeff_sum]
  rw [Finset.sum_eq_single j]
  · simp [coeff_monomial]
  · intro k _ hkj
    have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h ↦ by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h
      simp [hkj] at this
    simp [coeff_monomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Action of a square matrix `M : Matrix (Fin m) (Fin m) R` on the first `m` forms of an
`(m + p)`-tuple of polynomials, leaving the last `p` forms unchanged. -/
@[expose] noncomputable def blockMulForms {m p : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin m) R) (F : Fin (m + p) → MvPolynomial (Fin (m + p)) R) :
    Fin (m + p) → MvPolynomial (Fin (m + p)) R :=
  fun k ↦ if h : k.val < m then ∑ j : Fin m, C (M ⟨k.val, h⟩ j) * F (Fin.castAdd p j) else F k

/-- Evaluation of `blockMulForms M F` at a block index `Fin.castAdd p i`. -/
@[simp] theorem blockMulForms_castAdd {m p : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin m) R) (F : Fin (m + p) → MvPolynomial (Fin (m + p)) R)
    (i : Fin m) :
    blockMulForms M F (Fin.castAdd p i) = ∑ j : Fin m, C (M i j) * F (Fin.castAdd p j) := by
  dsimp only [blockMulForms]; simp [i.isLt]

/-- `blockMulForms M F` leaves tail indices `Fin.natAdd m j` unchanged. -/
@[simp] theorem blockMulForms_natAdd {m p : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin m) R) (F : Fin (m + p) → MvPolynomial (Fin (m + p)) R)
    (j : Fin p) :
    blockMulForms M F (Fin.natAdd m j) = F (Fin.natAdd m j) := by
  dsimp only [blockMulForms]; simp

/-- Left action by the identity matrix `1` leaves `F` invariant. -/
@[simp] theorem blockMulForms_one {m p : ℕ} {R : Type*} [CommRing R]
    (F : Fin (m + p) → MvPolynomial (Fin (m + p)) R) :
    blockMulForms (1 : Matrix (Fin m) (Fin m) R) F = F := by
  funext k; dsimp only [blockMulForms]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.val, h⟩]
    · simp [show Fin.castAdd p ⟨k.val, h⟩ = k from Fin.ext rfl]
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rfl

/-- Left action of `blockMulForms` respects matrix multiplication: `A * B` acts sequentially. -/
theorem blockMulForms_mul {m p : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin m) R) (F : Fin (m + p) → MvPolynomial (Fin (m + p)) R) :
    blockMulForms (A * B) F = blockMulForms A (blockMulForms B F) := by
  funext k; dsimp only [blockMulForms]
  split_ifs with h
  · simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta, Finset.mul_sum, map_mul, mul_assoc]
  · rfl

/-- When the first `m` forms share degree `d₀`, `blockMulForms M` preserves degrees `d k`. -/
theorem isHomogeneous_blockMulForms {m p d₀ : ℕ} {R : Type*} [CommRing R]
    {d : Fin (m + p) → ℕ} (hd : ∀ i : Fin m, d (Fin.castAdd p i) = d₀)
    (M : Matrix (Fin m) (Fin m) R) {F : Fin (m + p) → MvPolynomial (Fin (m + p)) R}
    (hF : ∀ k, (F k).IsHomogeneous (d k)) (k : Fin (m + p)) :
    (blockMulForms M F k).IsHomogeneous (d k) := by
  dsimp only [blockMulForms]
  split_ifs with h
  · refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    have hdk : d k = d (Fin.castAdd p j) := by
      have hk : k = Fin.castAdd p ⟨k.val, h⟩ := Fin.ext rfl
      rw [hk, hd ⟨k.val, h⟩, hd j]
    exact hdk ▸ (hF (Fin.castAdd p j)).C_mul _
  · exact hF k

end LinearFormsDefs

/-! ### 2. Private Nullstellensatz and Zariski-density helpers -/

section PrivateNullstellensatz

private lemma isUnit_mvPoly_iff_exists_C' {σ K : Type*} [Field K] {u : MvPolynomial σ K} :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = C c := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  exact ⟨fun ⟨r, hr, heq⟩ ↦ ⟨r, isUnit_iff_ne_zero.mp hr, heq⟩,
    fun ⟨c, hc, heq⟩ ↦ ⟨c, isUnit_iff_ne_zero.mpr hc, heq⟩⟩

private lemma irreducible_of_ringEquiv' {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (ha : Irreducible a) : Irreducible (e a) := by
  refine ⟨fun hu ↦ ha.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun x y hxy ↦ ?_⟩
  rcases ha.isUnit_or_isUnit (by simpa [map_mul] using congrArg e.symm hxy) with hx | hy
  · exact Or.inl (by simpa using hx.map e.toRingHom)
  · exact Or.inr (by simpa using hy.map e.toRingHom)

private lemma associated_of_same_zeroLocus_irred' {σ K : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {p q : MvPolynomial σ K} (hp : Irreducible p) (hq : Irreducible q)
    (hzl : ∀ u : σ → K, eval u p = 0 ↔ eval u q = 0) : Associated p q := by
  have hrad : ∀ {a b : MvPolynomial σ K}, (∀ u : σ → K, eval u a = 0 → eval u b = 0) →
      ∃ N : ℕ, a ∣ b ^ N := fun {a b} himp ↦ by
    have hb : b ∈ (Ideal.span {a}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]; intro u hu
      exact himp u ((mem_zeroLocus_iff.mp hu) a (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨N, hN⟩ := hb; exact ⟨N, Ideal.mem_span_singleton.mp hN⟩
  obtain ⟨_, h1⟩ := hrad (fun u h ↦ (hzl u).mp h)
  obtain ⟨_, h2⟩ := hrad (fun u h ↦ (hzl u).mpr h)
  exact associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_of_dvd_pow h1)
    ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow h2)

private lemma algClosed_poly_const_of_forall_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    (g : Polynomial K) (hg : ∀ t : K, g.eval t ≠ 0) :
    ∀ t : K, g.eval t = g.eval 0 := by
  have hdeg : g.natDegree = 0 := by
    by_contra hpos
    have hdeg0 : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (fun h ↦ by simp [h] at hpos)]
      exact Nat.cast_ne_zero.mpr hpos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g hdeg0
    exact hg r hr
  have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  intro t; rw [hc]; simp [Polynomial.eval_C]

private lemma map_evalResultantCoeffs_univHomogPoly' {n : ℕ} {d : Fin n → ℕ} {R : Type*}
    [CommRing R] {F : Fin n → MvPolynomial (Fin n) R} (hF : ∀ i, (F i).IsHomogeneous (d i))
    (i : Fin n) :
    MvPolynomial.map (evalResultantCoeffs (d := d) F).toRingHom (univHomogPoly n d R i) = F i :=
  map_evalResultantCoeffs_univHomogPoly F (hF i)

/-- Universal specialization equivalence for an invertible polynomial-system operator `L` over
`K := AlgebraicClosure ℚ`: if `Ψ` realizes `L` on universal coefficient polynomials and `L`
preserves common nonzero roots over `K`, then `Ψ (univResultant)` is a scalar multiple of
`univResultant`, with scalar computed at `i ↦ X i ^ d i`. -/
private lemma mul_const_of_univCoeffEquiv {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (L : (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K))
    (hL_hom : ∀ F : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (F i).IsHomogeneous (d i)) → ∀ i, (L F i).IsHomogeneous (d i))
    (Ψ : MvPolynomial (ResultantVar n d) K ≃ₐ[K] MvPolynomial (ResultantVar n d) K)
    (hΨ : ∀ (F : Fin n → MvPolynomial (Fin n) K),
      (∀ i, (F i).IsHomogeneous (d i)) →
      evalResultantCoeffs (d := d) F (Ψ (MvPolynomial.map (Int.castRingHom K)
        (univResultant hn hd))) = multivariateResultant hn hd (L F))
    (hzl : ∀ (F : Fin n → MvPolynomial (Fin n) K),
      (∀ i, (F i).IsHomogeneous (d i)) →
      ((∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (L F i) = 0) ↔
        (∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (F i) = 0))) :
    ∀ F : Fin n → MvPolynomial (Fin n) K, (∀ i, (F i).IsHomogeneous (d i)) →
      multivariateResultant hn hd (L F) =
        multivariateResultant hn hd (L (fun i ↦ X i ^ d i)) *
          multivariateResultant hn hd F := by
  let R_K : MvPolynomial (ResultantVar n d) K :=
    MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)
  let P_K : MvPolynomial (ResultantVar n d) K := Ψ R_K
  have hR_irred : Irreducible R_K := irreducible_map_univResultant hn hd K
  have hP_irred : Irreducible P_K := irreducible_of_ringEquiv' Ψ.toRingEquiv hR_irred
  have heq_zl : ∀ u : ResultantVar n d → K, eval u R_K = 0 ↔ eval u P_K = 0 := fun u ↦ by
    let F_u : Fin n → MvPolynomial (Fin n) K :=
      fun i ↦ MvPolynomial.map (eval u) (univHomogPoly n d K i)
    have hFu_hom : ∀ i, (F_u i).IsHomogeneous (d i) :=
      fun i ↦ (isHomogeneous_univHomogPoly n d K i).map _
    have hev_eq : ∀ Q : MvPolynomial (ResultantVar n d) K,
        eval u Q = evalResultantCoeffs (d := d) F_u Q := fun Q ↦ by
      change (aeval u) Q = (evalResultantCoeffs (d := d) F_u) Q
      congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
      simp [F_u, coeff_map, coeff_univHomogPoly, β.property]
    rw [hev_eq R_K, hev_eq P_K, hΨ F_u hFu_hom,
      show evalResultantCoeffs (d := d) F_u R_K = multivariateResultant hn hd F_u from rfl,
      multivariateResultant_eq_zero_iff hn hd hFu_hom,
      multivariateResultant_eq_zero_iff hn hd (hL_hom F_u hFu_hom)]
    exact (hzl F_u hFu_hom).symm
  obtain ⟨u_unit, hu_eq⟩ := associated_of_same_zeroLocus_irred' hR_irred hP_irred heq_zl
  obtain ⟨c, _, hc_eq⟩ := isUnit_mvPoly_iff_exists_C'.mp u_unit.isUnit
  have hu_eq' : P_K = C c * R_K := by rw [← hu_eq, hc_eq, mul_comm]
  have hc_eval : c = multivariateResultant hn hd (L (fun i ↦ X i ^ d i)) := by
    let X_pow : Fin n → MvPolynomial (Fin n) K := fun i ↦ X i ^ d i
    have hX_hom : ∀ i, (X_pow i).IsHomogeneous (d i) := fun i ↦ isHomogeneous_X_pow i (d i)
    have h1 := congrArg (evalResultantCoeffs (d := d) X_pow) hu_eq'
    rw [map_mul, evalResultantCoeffs_def, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      ← evalResultantCoeffs_def,
      show evalResultantCoeffs (d := d) X_pow R_K = 1 from multivariateResultant_X_pow hn hd K,
      mul_one, show evalResultantCoeffs (d := d) X_pow P_K =
        multivariateResultant hn hd (L X_pow) from hΨ X_pow hX_hom] at h1
    exact h1.symm
  intro F hF
  have h2 := congrArg (evalResultantCoeffs (d := d) F) hu_eq'
  rw [map_mul, evalResultantCoeffs_def, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    ← evalResultantCoeffs_def, hΨ F hF, hc_eval] at h2
  exact h2

private lemma evalResultantCoeffs_map_linearSubst {n : ℕ} {d : Fin n → ℕ} {K : Type*}
    [Field K] (M : Matrix (Fin n) (Fin n) K) (F : Fin n → MvPolynomial (Fin n) K)
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (Q : MvPolynomial (ResultantVar n d) K) :
    evalResultantCoeffs (d := d) F
        (aeval (fun v : ResultantVar n d ↦
          (linearSubst (M.map C) (univHomogPoly n d K v.1)).coeff v.2.val) Q) =
      evalResultantCoeffs (d := d) (fun i ↦ linearSubst M (F i)) Q := by
  let φ := (evalResultantCoeffs (d := d) F).toRingHom
  let rhs := evalResultantCoeffs (d := d) (fun i ↦ linearSubst M (F i))
  change (evalResultantCoeffs (d := d) F).comp
      (aeval fun v : ResultantVar n d ↦
        (linearSubst (M.map C) (univHomogPoly n d K v.1)).coeff v.2.val) Q = rhs Q
  congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
  rw [AlgHom.comp_apply, aeval_X]
  simp only [rhs, evalResultantCoeffs_X]
  change φ ((linearSubst (M.map C) (univHomogPoly n d K i)).coeff β.val) =
    (linearSubst M (F i)).coeff β.val
  rw [← coeff_map, map_linearSubst, map_evalResultantCoeffs_univHomogPoly' hF i]
  have hM : (M.map (C : K →+* MvPolynomial (ResultantVar n d) K)).map φ = M := by
    ext a b; simp [φ]
  rw [hM]

private lemma evalResultantCoeffs_rowAdd {n : ℕ} {d : Fin n → ℕ} {K : Type*} [Field K]
    (i j : Fin n) (hij : i ≠ j) (hdij : d i = d j) (c : K)
    (F : Fin n → MvPolynomial (Fin n) K) (Q : MvPolynomial (ResultantVar n d) K) :
    evalResultantCoeffs (d := d) F
        (aeval (fun v : ResultantVar n d ↦
          if hvi : v.1 = i then
            X v + c • X ⟨j, ⟨v.2.val, v.2.property.trans (hvi ▸ hdij)⟩⟩
          else X v) Q) =
      evalResultantCoeffs (d := d) (Function.update F i (F i + C c * F j)) Q := by
  let ψ : MvPolynomial (ResultantVar n d) K →ₐ[K] MvPolynomial (ResultantVar n d) K :=
    aeval fun v : ResultantVar n d ↦
      if hvi : v.1 = i then X v + c • X ⟨j, ⟨v.2.val, v.2.property.trans (hvi ▸ hdij)⟩⟩ else X v
  change ((evalResultantCoeffs (d := d) F).comp ψ) Q =
    evalResultantCoeffs (d := d) (Function.update F i (F i + C c * F j)) Q
  congr 1; apply MvPolynomial.algHom_ext; rintro ⟨k, β⟩
  simp only [AlgHom.comp_apply, ψ, aeval_X, evalResultantCoeffs_X]
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceDIte, map_add, map_smul, evalResultantCoeffs_X, Function.update_self,
      AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, smul_eq_mul]
  · simp [hk]

private lemma map_evalResultantCoeffs_comp_rename_inl {n : ℕ} {d : Fin n → ℕ} {V R : Type*}
    [CommRing R] (inl : ResultantVar n d → V) (evZ : MvPolynomial V ℤ →+* R)
    (F_hom : Fin n → MvPolynomial (Fin n) R) (hF_hom : ∀ k, (F_hom k).IsHomogeneous (d k))
    (hev : ∀ v : ResultantVar n d, evZ (X (inl v)) = (F_hom v.1).coeff v.2.val) (k : Fin n) :
    MvPolynomial.map evZ (MvPolynomial.map (rename inl).toRingHom (univHomogPoly n d ℤ k)) =
      F_hom k := by
  rw [MvPolynomial.map_map]
  have hcomp : evZ.comp (rename inl).toRingHom =
      (evalResultantCoeffs (d := d) F_hom).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom R)) := by
    apply MvPolynomial.ringHom_ext <;> intro v
    · simp
    · simp [hev v]
  rw [hcomp]
  have hmap : MvPolynomial.map
      ((evalResultantCoeffs (d := d) F_hom).toRingHom.comp (MvPolynomial.map (Int.castRingHom R)))
      (univHomogPoly n d ℤ k) =
      MvPolynomial.map (evalResultantCoeffs (d := d) F_hom) (univHomogPoly n d R k) := by
    ext α; rw [coeff_map, coeff_map, coeff_univHomogPoly, coeff_univHomogPoly]
    split_ifs <;> simp
  exact hmap.trans (map_evalResultantCoeffs_univHomogPoly F_hom (hF_hom k))

private lemma map_eval_comp_map_rename_univHomogPoly {n : ℕ} {d : Fin n → ℕ} {V K : Type*}
    [CommRing K] (inl : ResultantVar n d → V) (u : V → K) (u₀ : ResultantVar n d → K)
    (hu : ∀ v, u (inl v) = u₀ v) (k : Fin n) :
    MvPolynomial.map ((eval u).comp (MvPolynomial.map (Int.castRingHom K)))
        (MvPolynomial.map (rename inl).toRingHom (univHomogPoly n d ℤ k)) =
      MvPolynomial.map (eval u₀) (univHomogPoly n d K k) := by
  rw [MvPolynomial.map_map]
  ext α; rw [coeff_map, coeff_map, coeff_univHomogPoly, coeff_univHomogPoly]
  split_ifs <;> simp [hu]

end PrivateNullstellensatz

/-! ### 3. Row-addition invariance -/

section RowAddInvariance

private lemma multivariateResultant_rowAdd_field {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {i j : Fin n} (hij : i ≠ j) (hdij : d i = d j) (c : K)
    (F : Fin n → MvPolynomial (Fin n) K) (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    multivariateResultant hn hd (Function.update F i (F i + C c * F j)) =
      multivariateResultant hn hd F := by
  let L : K → (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K) :=
    fun t G ↦ Function.update G i (G i + C t * G j)
  have hL_hom : ∀ t G, (∀ k, (G k).IsHomogeneous (d k)) → ∀ k, (L t G k).IsHomogeneous (d k) :=
    fun t G hG k ↦ by
      dsimp only [L]
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]
        exact (hG k).add (hdij ▸ (hG j).C_mul t)
      · rw [Function.update_of_ne hk]; exact hG k
  let ψ : K → MvPolynomial (ResultantVar n d) K →ₐ[K] MvPolynomial (ResultantVar n d) K :=
    fun t ↦ aeval fun v : ResultantVar n d ↦
      if hvi : v.1 = i then X v + t • X ⟨j, ⟨v.2.val, v.2.property.trans (hvi ▸ hdij)⟩⟩ else X v
  have hψ_comp : ∀ s t, (ψ s).comp (ψ t) = ψ (s + t) := fun s t ↦ by
    apply MvPolynomial.algHom_ext; rintro ⟨k, β⟩
    by_cases hk : k = i
    · subst hk
      simp only [AlgHom.comp_apply, ψ, aeval_X, ↓reduceDIte, map_add, map_smul, hij.symm]
      rw [add_assoc, ← add_smul]
    · simp [ψ, hk]
  have hψ_zero : ψ 0 = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; rintro ⟨k, β⟩
    by_cases hk : k = i
    · subst hk; simp [ψ]
    · simp [ψ]
  let Ψ : MvPolynomial (ResultantVar n d) K ≃ₐ[K] MvPolynomial (ResultantVar n d) K :=
    { toFun := ψ c
      invFun := ψ (-c)
      map_mul' := (ψ c).map_mul'
      map_add' := (ψ c).map_add'
      map_smul' := map_smul (ψ c)
      left_inv := fun p ↦ by
        change ((ψ (-c)).comp (ψ c)) p = p; rw [hψ_comp, neg_add_cancel, hψ_zero]; rfl
      right_inv := fun p ↦ by
        change ((ψ c).comp (ψ (-c))) p = p; rw [hψ_comp, add_neg_cancel, hψ_zero]; rfl }
  have hzl : ∀ G : Fin n → MvPolynomial (Fin n) K, (∀ k, (G k).IsHomogeneous (d k)) →
      ((∃ x : Fin n → K, x ≠ 0 ∧ ∀ k, eval x (L c G k) = 0) ↔
        (∃ x : Fin n → K, x ≠ 0 ∧ ∀ k, eval x (G k) = 0)) := fun G _ ↦ by
    refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx_ne, hx⟩ <;> refine ⟨x, hx_ne, fun k ↦ ?_⟩
    · by_cases hk : k = i
      · subst hk
        have hi0 := hx k; have hj0 := hx j
        simp only [L, Function.update_of_ne hij.symm] at hj0
        simp only [L, Function.update_self, map_add, map_mul, eval_C, hj0, mul_zero,
          add_zero] at hi0
        exact hi0
      · simpa [L, Function.update_of_ne hk] using hx k
    · by_cases hk : k = i
      · subst hk; simp [L, hx k, hx j]
      · simp [L, Function.update_of_ne hk, hx k]
  have hres := mul_const_of_univCoeffEquiv hn hd K (L c) (hL_hom c) Ψ
    (fun G _ ↦ by
      dsimp only [Ψ]
      exact (evalResultantCoeffs_rowAdd i j hij hdij c G _).trans rfl)
    hzl F hF
  let G_T : Fin n → MvPolynomial (Fin n) (Polynomial K) :=
    Function.update (fun k ↦ X k ^ d k) i (X i ^ d i + C Polynomial.X * X j ^ d j)
  let g_poly : Polynomial K := multivariateResultant hn hd G_T
  have hg_eval : ∀ t : K, g_poly.eval t =
      multivariateResultant hn hd (L t (fun k ↦ X k ^ d k)) := fun t ↦ by
    change Polynomial.evalRingHom t (multivariateResultant hn hd G_T) = _
    rw [map_multivariateResultant]
    congr 1; funext k
    by_cases hk : k = i
    · subst hk; simp [G_T, L]
    · simp [G_T, L, hk]
  have hg_ne : ∀ t : K, g_poly.eval t ≠ 0 := fun t h0 ↦ by
    rw [hg_eval t, multivariateResultant_eq_zero_iff hn hd (hL_hom t _ (fun k ↦
      isHomogeneous_X_pow k (d k)))] at h0
    obtain ⟨x, hx_ne, hx_root⟩ := h0
    have hxj : x j = 0 := by
      have hj0 := hx_root j
      simp only [L, Function.update_of_ne hij.symm, eval_pow, eval_X] at hj0
      exact eq_zero_of_pow_eq_zero hj0
    exact hx_ne (_root_.funext fun k ↦ by
      by_cases hk : k = i
      · subst hk
        have hi0 := hx_root k
        have hdj : d j ≠ 0 := by have := hd j; omega
        simp only [L, Function.update_self, map_add, map_mul, eval_pow, eval_X, eval_C, hxj,
          zero_pow hdj, mul_zero, add_zero] at hi0
        exact eq_zero_of_pow_eq_zero hi0
      · have hk0 := hx_root k
        simp only [L, Function.update_of_ne hk, eval_pow, eval_X] at hk0
        exact eq_zero_of_pow_eq_zero hk0)
  have hg_c : g_poly.eval c = 1 := by
    rw [algClosed_poly_const_of_forall_ne_zero g_poly hg_ne c, hg_eval 0]
    simp [L, zero_mul, add_zero, multivariateResultant_X_pow]
  rw [← hg_eval c, hg_c, one_mul] at hres
  exact hres

private lemma multivariateResultant_homogeneousComponent {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn hd (fun k ↦ homogeneousComponent (d k) (F k)) =
      multivariateResultant hn hd F := by
  rw [multivariateResultant_def, multivariateResultant_def]
  congr 1; apply MvPolynomial.algHom_ext; rintro ⟨k, β⟩
  simp [coeff_homogeneousComponent, β.property]

/-- **Row-addition invariance**: replacing equation `F i` by `F i + C c * F j` when `i ≠ j` and
`d i = d j` leaves `multivariateResultant` unchanged over any commutative ring `R`. -/
theorem multivariateResultant_rowAdd {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] (F : Fin n → MvPolynomial (Fin n) R)
    {i j : Fin n} (hij : i ≠ j) (hdij : d i = d j) (c : R) :
    multivariateResultant hn hd (Function.update F i (F i + C c * F j)) =
      multivariateResultant hn hd F := by
  let V := ResultantVar n d ⊕ Unit
  let F_u : Fin n → MvPolynomial (Fin n) (MvPolynomial V ℤ) :=
    fun k ↦ MvPolynomial.map (rename (Sum.inl : ResultantVar n d → V)).toRingHom
      (univHomogPoly n d ℤ k)
  let c_u : MvPolynomial V ℤ := X (Sum.inr ())
  let Δ_Z : MvPolynomial V ℤ :=
    multivariateResultant hn hd (Function.update F_u i (F_u i + C c_u * F_u j)) -
      multivariateResultant hn hd F_u
  have hΔ : Δ_Z = 0 := by
    let K := AlgebraicClosure ℚ
    apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
    rw [map_zero]; apply MvPolynomial.funext; intro u
    let φK : MvPolynomial V ℤ →+* K := (eval u).comp (MvPolynomial.map (Int.castRingHom K))
    let F_K : Fin n → MvPolynomial (Fin n) K :=
      fun k ↦ MvPolynomial.map (eval (u ∘ Sum.inl)) (univHomogPoly n d K k)
    have hev_Fu : ∀ k : Fin n, MvPolynomial.map φK (F_u k) = F_K k := fun k ↦
      map_eval_comp_map_rename_univHomogPoly Sum.inl u (u ∘ Sum.inl) (fun _ ↦ rfl) k
    have hhom_u : ∀ k : Fin n, (F_K k).IsHomogeneous (d k) :=
      fun k ↦ (isHomogeneous_univHomogPoly n d K k).map _
    change φK Δ_Z = 0
    dsimp only [Δ_Z]
    rw [map_sub, map_multivariateResultant, map_multivariateResultant]
    have hupd_eq :
        (fun k ↦ MvPolynomial.map φK (Function.update F_u i (F_u i + C c_u * F_u j) k)) =
        Function.update F_K i (F_K i + C (u (Sum.inr ())) * F_K j) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, map_add, map_mul, map_C, hev_Fu]
        simp [c_u, φK]
      · simp [Function.update_of_ne hk, hev_Fu k]
    rw [hupd_eq, show (fun k ↦ MvPolynomial.map φK (F_u k)) = F_K from _root_.funext hev_Fu,
      multivariateResultant_rowAdd_field hn hd K hij hdij _ _ hhom_u, sub_self]
  let F_hom : Fin n → MvPolynomial (Fin n) R := fun k ↦ homogeneousComponent (d k) (F k)
  have hF_hom : ∀ k, (F_hom k).IsHomogeneous (d k) :=
    fun k ↦ homogeneousComponent_isHomogeneous (d k) (F k)
  let evZ : MvPolynomial V ℤ →+* R :=
    eval₂Hom (Int.castRingHom R) (Sum.elim (fun v ↦ (F_hom v.1).coeff v.2.val) (fun _ ↦ c))
  have hevF : ∀ k, MvPolynomial.map evZ (F_u k) = F_hom k := fun k ↦
    map_evalResultantCoeffs_comp_rename_inl Sum.inl evZ F_hom hF_hom (fun _ ↦ by simp [evZ]) k
  have hspec := congrArg evZ hΔ
  rw [map_zero, show evZ Δ_Z = multivariateResultant hn hd
      (Function.update F_hom i (F_hom i + C c * F_hom j)) -
      multivariateResultant hn hd F_hom by
    dsimp only [Δ_Z]
    rw [map_sub, map_multivariateResultant, map_multivariateResultant]
    congr 1
    · congr 1; funext k
      by_cases hk : k = i
      · subst hk; simp [hevF, c_u, evZ]
      · simp [Function.update_of_ne hk, hevF k]
    · congr 1; funext k; exact hevF k, sub_eq_zero] at hspec
  have hhom_upd : Function.update F_hom i (F_hom i + C c * F_hom j) =
      fun k ↦ homogeneousComponent (d k) (Function.update F i (F i + C c * F j) k) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [F_hom, hdij]
    · simp [Function.update_of_ne hk, F_hom]
  rw [← multivariateResultant_homogeneousComponent hn hd
      (Function.update F i (F i + C c * F j)),
    ← hhom_upd, hspec, multivariateResultant_homogeneousComponent hn hd F]

end RowAddInvariance

/-! ### 4. Variable linear coordinate change law -/

section VariableLinearChange

private noncomputable def linearSubstCoeffHom {n : ℕ} {d : Fin n → ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial (ResultantVar n d) R →ₐ[R] MvPolynomial (ResultantVar n d) R :=
  aeval fun v ↦ (linearSubst (M.map C) (univHomogPoly n d R v.1)).coeff v.2.val

private lemma linearSubstCoeffHom_one {n : ℕ} {d : Fin n → ℕ} (R : Type*) [CommRing R] :
    linearSubstCoeffHom (d := d) R 1 = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
  dsimp only [linearSubstCoeffHom]
  have hmap1 : (1 : Matrix (Fin n) (Fin n) R).map
      (C : R →+* MvPolynomial (ResultantVar n d) R) = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases h : a = b <;> simp [h, Matrix.one_apply]
  rw [aeval_X, hmap1, linearSubst_one, AlgHom.id_apply, AlgHom.id_apply, coeff_univHomogPoly]
  simp [β.property]

private lemma linearSubstCoeffHom_comp {n : ℕ} {d : Fin n → ℕ} (R : Type*) [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (linearSubstCoeffHom (d := d) R B).comp (linearSubstCoeffHom (d := d) R A) =
      linearSubstCoeffHom (d := d) R (B * A) := by
  apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
  dsimp only [AlgHom.comp_apply, linearSubstCoeffHom]
  rw [aeval_X, aeval_X]
  set S := MvPolynomial (ResultantVar n d) R
  let fB : Fin n → MvPolynomial (Fin n) S :=
    fun k ↦ linearSubst (B.map C) (univHomogPoly n d R k)
  let ψB : S →ₐ[R] S := aeval fun v : ResultantVar n d ↦ (fB v.1).coeff v.2.val
  change ψB ((linearSubst (A.map C) (univHomogPoly n d R i)).coeff β.val) = _
  rw [← AlgHom.coe_toRingHom, ← coeff_map, map_linearSubst]
  have hmatC : (A.map (C : R →+* S)).map ψB.toRingHom = A.map C :=
    Matrix.ext fun a b ↦ ψB.commutes (A a b)
  have hfB_hom : ∀ k, (fB k).IsHomogeneous (d k) :=
    fun k ↦ (isHomogeneous_univHomogPoly n d R k).linearSubst _
  have hmapU : MvPolynomial.map ψB.toRingHom (univHomogPoly n d R i) = fB i := by
    rw [← map_evalResultantCoeffs_univHomogPoly fB (hfB_hom i)]
    apply MvPolynomial.ext; intro α
    rw [coeff_map, coeff_map, coeff_univHomogPoly, coeff_univHomogPoly]
    split_ifs with h
    · simp only [ψB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalResultantCoeffs_X]
      rw [aeval_X]
    · simp only [map_zero]
  rw [show (ψB : S →+* S) = ψB.toRingHom from rfl, hmatC, hmapU,
    show fB i = linearSubst (B.map C) (univHomogPoly n d R i) from rfl, ← linearSubst_mul_apply]
  have hmat : B.map (C : R →+* S) * A.map C = (B * A).map C := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  rw [hmat]

private noncomputable def linearSubstCoeffEquiv {n : ℕ} {d : Fin n → ℕ} (R : Type*) [CommRing R]
    {M N : Matrix (Fin n) (Fin n) R} (hMN : M * N = 1) (hNM : N * M = 1) :
    MvPolynomial (ResultantVar n d) R ≃ₐ[R] MvPolynomial (ResultantVar n d) R where
  toFun := linearSubstCoeffHom R M
  invFun := linearSubstCoeffHom R N
  map_mul' := (linearSubstCoeffHom (d := d) R M).map_mul'
  map_add' := (linearSubstCoeffHom (d := d) R M).map_add'
  map_smul' := map_smul (linearSubstCoeffHom (d := d) R M)
  left_inv p := by
    change ((linearSubstCoeffHom R N).comp (linearSubstCoeffHom R M)) p = p
    rw [linearSubstCoeffHom_comp, hNM, linearSubstCoeffHom_one]; rfl
  right_inv p := by
    change ((linearSubstCoeffHom R M).comp (linearSubstCoeffHom R N)) p = p
    rw [linearSubstCoeffHom_comp, hMN, linearSubstCoeffHom_one]; rfl

private lemma multivariateResultant_linearSubst_of_inv {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (M N : Matrix (Fin n) (Fin n) K) (hMN : M * N = 1) (hNM : N * M = 1)
    (F : Fin n → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    multivariateResultant hn hd (fun i ↦ linearSubst M (F i)) =
      multivariateResultant hn hd
        (fun i ↦ linearSubst M ((X i : MvPolynomial (Fin n) K) ^ d i)) *
        multivariateResultant hn hd F := by
  let L : (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K) :=
    fun G i ↦ linearSubst M (G i)
  let Ψ := linearSubstCoeffEquiv (d := d) K hMN hNM
  have hL_hom : ∀ G : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (G i).IsHomogeneous (d i)) → ∀ i, (L G i).IsHomogeneous (d i) :=
    fun G hG i ↦ (hG i).linearSubst M
  have hΨ : ∀ G : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (G i).IsHomogeneous (d i)) →
      evalResultantCoeffs (d := d) G (Ψ (MvPolynomial.map (Int.castRingHom K)
        (univResultant hn hd))) = multivariateResultant hn hd (L G) := fun G hG ↦ by
    dsimp only [Ψ]
    change evalResultantCoeffs (d := d) G (linearSubstCoeffHom K M _) = _
    dsimp only [linearSubstCoeffHom]; rw [evalResultantCoeffs_map_linearSubst M G hG]
    rfl
  have hzl : ∀ G : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (G i).IsHomogeneous (d i)) →
      ((∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (L G i) = 0) ↔
        (∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (G i) = 0)) := fun G _ ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx_ne, hx_root⟩
      refine ⟨M *ᵥ x, fun h0 ↦ hx_ne ?_, fun i ↦ ?_⟩
      · calc x = (N * M) *ᵥ x := by rw [hNM, Matrix.one_mulVec]
          _ = N *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · simpa only [L, eval_linearSubst] using hx_root i
    · rintro ⟨y, hy_ne, hy_root⟩
      refine ⟨N *ᵥ y, fun h0 ↦ hy_ne ?_, fun i ↦ ?_⟩
      · calc y = (M * N) *ᵥ y := by rw [hMN, Matrix.one_mulVec]
          _ = M *ᵥ (N *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · dsimp only [L]
        rw [eval_linearSubst, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
        exact hy_root i
  exact mul_const_of_univCoeffEquiv hn hd K L hL_hom Ψ hΨ hzl F hF

private lemma multivariateResultant_linearSubst_field {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    ∀ F : Fin n → MvPolynomial (Fin n) K, (∀ i, (F i).IsHomogeneous (d i)) →
      multivariateResultant hn hd (fun i ↦ linearSubst M (F i)) =
        M.det ^ (∏ j : Fin n, d j) * multivariateResultant hn hd F := by
  let P : Matrix (Fin n) (Fin n) K → Prop := fun A ↦
    ∀ F : Fin n → MvPolynomial (Fin n) K, (∀ i, (F i).IsHomogeneous (d i)) →
      multivariateResultant hn hd (fun i ↦ linearSubst A (F i)) =
        A.det ^ (∏ j : Fin n, d j) * multivariateResultant hn hd F
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hM ?_ ?_ ?_
  · intro D hD F hF
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
    let N := Matrix.diagonal fun i : Fin n ↦ (D i)⁻¹
    have hMN : Matrix.diagonal D * N = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [N, hD _ (Finset.mem_univ _)]
      · simp [N, hij]
    have hNM : N * Matrix.diagonal D = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [N, hD _ (Finset.mem_univ _)]
      · simp [N, hij]
    rw [multivariateResultant_linearSubst_of_inv hn hd K _ _ hMN hNM F hF]
    congr 1
    have hdiag_pow : (fun i : Fin n ↦ linearSubst (Matrix.diagonal D)
        ((X i : MvPolynomial (Fin n) K) ^ d i)) = fun i ↦ C (D i ^ d i) * X i ^ d i :=
      _root_.funext fun i ↦ by
        simp only [map_pow, linearSubst_X]
        rw [Finset.sum_eq_single i]
        · simp [mul_pow]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hdiag_pow, multivariateResultant_diagonal, Matrix.det_diagonal, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul]
    congr 1
    exact Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
  · intro t F hF
    have hMN : t.toMatrix * t.inv.toMatrix = 1 := t.mul_inv
    have hNM : t.inv.toMatrix * t.toMatrix = 1 := t.inv_mul
    rw [multivariateResultant_linearSubst_of_inv hn hd K _ _ hMN hNM F hF,
      t.det, one_pow, one_mul]
    let G_T : Fin n → MvPolynomial (Fin n) (Polynomial K) :=
      Function.update (fun k ↦ X k ^ d k) t.i ((X t.i + C Polynomial.X * X t.j) ^ d t.i)
    let g_poly : Polynomial K := multivariateResultant hn hd G_T
    have hg_eval : ∀ τ : K, g_poly.eval τ =
        multivariateResultant hn hd (fun k ↦ linearSubst
          (Matrix.transvection t.i t.j τ) ((X k : MvPolynomial (Fin n) K) ^ d k)) := fun τ ↦ by
      change Polynomial.evalRingHom τ (multivariateResultant hn hd G_T) = _
      rw [map_multivariateResultant]
      congr 1; funext k
      by_cases hk : k = t.i
      · subst hk
        simp only [G_T, Function.update_self, map_pow, map_add, map_mul, map_X, map_C,
          Polynomial.coe_evalRingHom, Polynomial.eval_X, linearSubst_X,
          Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        congr 1
        rw [Finset.sum_eq_add t.i t.j t.hij]
        · simp [t.hij, t.hij.symm]
        · intro b _ ⟨hbi, hbj⟩
          have h1 : t.i ≠ b := Ne.symm hbi
          have h2 : t.j ≠ b := Ne.symm hbj
          simp [h1, h2]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [G_T, Function.update_of_ne hk, map_pow, map_X, linearSubst_X,
          Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single k]
        · simp [Ne.symm hk]
        · intro b _ hbk
          have hkb : k ≠ b := Ne.symm hbk
          simp [Ne.symm hk, hkb]
        · intro habs; exact absurd (Finset.mem_univ k) habs
    have hg_ne : ∀ τ : K, g_poly.eval τ ≠ 0 := fun τ h0 ↦ by
      rw [hg_eval τ, multivariateResultant_eq_zero_iff hn hd
        (fun k ↦ (isHomogeneous_X_pow k (d k)).linearSubst _)] at h0
      obtain ⟨x, hx_ne, hx_root⟩ := h0
      have hx_eq : ∀ k : Fin n, eval x (linearSubst (Matrix.transvection t.i t.j τ) (X k)) = 0 :=
        fun k ↦ eq_zero_of_pow_eq_zero (by simpa using hx_root k)
      have hx_j : x t.j = 0 := by
        have h1 := hx_eq t.j
        simp only [linearSubst_X, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, eval_sum, eval_mul, eval_C, eval_X] at h1
        rw [Finset.sum_eq_single t.j (fun b _ hbj ↦ by simp [Ne.symm hbj])
          (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
        simpa [t.hij] using h1
      exact hx_ne (_root_.funext fun k ↦ by
        by_cases hk : k = t.i
        · subst hk
          have h1 := hx_eq t.i
          simp only [linearSubst_X, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
            Matrix.single_apply, eval_sum, eval_mul, eval_C, eval_X] at h1
          rw [Finset.sum_eq_add t.i t.j t.hij
            (fun b _ ⟨hbk, hbj⟩ ↦ by simp [Ne.symm hbk, Ne.symm hbj])
            (fun h ↦ absurd (Finset.mem_univ _) h)
            (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
          simpa [t.hij, t.hij.symm, hx_j] using h1
        · have h1 := hx_eq k
          simp only [linearSubst_X, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
            Matrix.single_apply, eval_sum, eval_mul, eval_C, eval_X] at h1
          rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [Ne.symm hk, Ne.symm hbk])
            (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
          simpa [Ne.symm hk] using h1)
    rw [show t.toMatrix = Matrix.transvection t.i t.j t.c from rfl, ← hg_eval t.c,
      algClosed_poly_const_of_forall_ne_zero g_poly hg_ne t.c, hg_eval 0,
      Matrix.transvection_zero, linearSubst_one]
    simp [multivariateResultant_X_pow]
  · intro A B _ _ hA hB F hF
    rw [show (fun i ↦ linearSubst (A * B) (F i)) =
      fun i ↦ linearSubst B (linearSubst A (F i)) from
        _root_.funext fun i ↦ linearSubst_mul_apply A B (F i),
      hB _ (fun i ↦ (hF i).linearSubst A), hA F hF,
      ← mul_assoc, Matrix.det_mul, mul_pow]
    ring

/-- **Variable linear change law**: over any commutative ring `R`, for `1 ≤ n` and positive
degrees `d : Fin n → ℕ`, substituting `X i ↦ ∑ j, M i j * X j` via `MvPolynomial.linearSubst M`
into `F` multiplies `multivariateResultant` by `M.det ^ (∏ j, d j)`. -/
theorem multivariateResultant_linearSubst {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn hd (fun i ↦ linearSubst M (F i)) =
      M.det ^ (∏ j : Fin n, d j) * multivariateResultant hn hd F := by
  let V := ResultantVar n d ⊕ (Fin n × Fin n)
  let F_u : Fin n → MvPolynomial (Fin n) (MvPolynomial V ℤ) :=
    fun k ↦ MvPolynomial.map (rename (Sum.inl : ResultantVar n d → V)).toRingHom
      (univHomogPoly n d ℤ k)
  let M_u : Matrix (Fin n) (Fin n) (MvPolynomial V ℤ) := Matrix.of fun i j ↦ X (Sum.inr (i, j))
  let Δ_Z : MvPolynomial V ℤ :=
    multivariateResultant hn hd (fun k ↦ linearSubst M_u (F_u k)) -
      M_u.det ^ (∏ j : Fin n, d j) * multivariateResultant hn hd F_u
  have hΔ : Δ_Z = 0 := by
    let K := AlgebraicClosure ℚ
    apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
    rw [map_zero]
    let D_poly : MvPolynomial V K := (Matrix.of fun i j : Fin n ↦ (X (Sum.inr (i, j)) :
      MvPolynomial V K)).det
    have hD_ne : D_poly ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by
      let u₁ : V → K := Sum.elim (fun _ ↦ 0) (fun p ↦ if p.1 = p.2 then 1 else 0)
      have h1 := congrArg (eval u₁) h0
      rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply] at h1
      have hmat' : (Matrix.of fun i j : Fin n ↦ (X (Sum.inr (i, j)) :
          MvPolynomial V K)).map (eval u₁) = 1 := by
        ext i j; simp [u₁, Matrix.one_apply]
      rw [hmat'] at h1; simp at h1)
    apply mul_left_cancel₀ hD_ne; rw [mul_zero]
    apply MvPolynomial.funext; intro u
    rw [map_mul, map_zero]
    by_cases hDu : eval u D_poly = 0
    · rw [hDu, zero_mul]
    · rw [mul_eq_zero]; right
      let φK : MvPolynomial V ℤ →+* K :=
        (eval u).comp (MvPolynomial.map (Int.castRingHom K))
      let F_K : Fin n → MvPolynomial (Fin n) K :=
        fun k ↦ MvPolynomial.map (eval (u ∘ Sum.inl)) (univHomogPoly n d K k)
      let M_K : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ u (Sum.inr (i, j))
      have hFK_hom : ∀ k, (F_K k).IsHomogeneous (d k) :=
        fun k ↦ (isHomogeneous_univHomogPoly n d K k).map _
      have hev_Fu : ∀ k, MvPolynomial.map φK (F_u k) = F_K k := fun k ↦
        map_eval_comp_map_rename_univHomogPoly Sum.inl u (u ∘ Sum.inl) (fun _ ↦ rfl) k
      have hev_Mu : M_u.map φK = M_K := by ext i j; simp [M_u, M_K, φK]
      have hev_lhs : φK (multivariateResultant hn hd (fun k ↦ linearSubst M_u (F_u k))) =
          multivariateResultant hn hd (fun k ↦ linearSubst M_K (F_K k)) := by
        rw [map_multivariateResultant]; congr 1; funext k
        rw [map_linearSubst, hev_Mu, hev_Fu k]
      have hMK_det : M_K.det ≠ 0 := by
        dsimp only [D_poly] at hDu
        rwa [RingHom.map_det, RingHom.mapMatrix_apply, show
          (Matrix.of fun i j : Fin n ↦ (X (Sum.inr (i, j)) : MvPolynomial V K)).map
            (eval u) = M_K from by ext i j; simp [M_K]] at hDu
      change φK Δ_Z = 0
      dsimp only [Δ_Z]
      rw [map_sub, map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, hev_Mu, hev_lhs,
        map_multivariateResultant, show (fun k ↦ MvPolynomial.map φK (F_u k)) = F_K from
          _root_.funext hev_Fu,
        multivariateResultant_linearSubst_field hn hd K M_K hMK_det F_K hFK_hom, sub_self]
  let F_hom : Fin n → MvPolynomial (Fin n) R := fun k ↦ homogeneousComponent (d k) (F k)
  have hF_hom : ∀ k, (F_hom k).IsHomogeneous (d k) :=
    fun k ↦ homogeneousComponent_isHomogeneous (d k) (F k)
  let evZ : MvPolynomial V ℤ →+* R :=
    eval₂Hom (Int.castRingHom R) (Sum.elim (fun v ↦ (F_hom v.1).coeff v.2.val) (fun p ↦ M p.1 p.2))
  have hevF : ∀ k, MvPolynomial.map evZ (F_u k) = F_hom k := fun k ↦
    map_evalResultantCoeffs_comp_rename_inl Sum.inl evZ F_hom hF_hom (fun _ ↦ by simp [evZ]) k
  have hevM : M_u.map evZ = M := by ext i j; simp [M_u, evZ]
  have hev_comp : ∀ k, MvPolynomial.map evZ (linearSubst M_u (F_u k)) =
      linearSubst M (F_hom k) := fun k ↦ by
    rw [map_linearSubst, hevM, hevF k]
  have hspec := congrArg evZ hΔ
  rw [map_zero] at hspec
  dsimp only [Δ_Z] at hspec
  rw [map_sub, map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, hevM,
    map_multivariateResultant, map_multivariateResultant,
    show (fun k ↦ MvPolynomial.map evZ (linearSubst M_u (F_u k))) =
      fun k ↦ linearSubst M (F_hom k) from _root_.funext hev_comp,
    show (fun k ↦ MvPolynomial.map evZ (F_u k)) = F_hom from _root_.funext hevF,
    sub_eq_zero] at hspec
  have hhom_lhs : (fun k ↦ linearSubst M (F_hom k)) =
      fun k ↦ homogeneousComponent (d k) (linearSubst M (F k)) := _root_.funext fun k ↦
    (homogeneousComponent_linearSubst M (d k) (F k)).symm
  rw [← multivariateResultant_homogeneousComponent hn hd (fun k ↦ linearSubst M (F k)),
    ← hhom_lhs, hspec, multivariateResultant_homogeneousComponent hn hd F]

end VariableLinearChange

/-! ### 5. Equation-block left linear action -/

section BlockMulLeft

private lemma multivariateResultant_blockMul_left_field {m p d₀ : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ m + p) {d : Fin (m + p) → ℕ} (hd : ∀ i : Fin m, d (Fin.castAdd p i) = d₀)
    (hd_pos : ∀ k, 1 ≤ d k) (K : Type*) [Field K]
    (M : Matrix (Fin m) (Fin m) K) (hM : M.det ≠ 0) :
    ∀ F : Fin (m + p) → MvPolynomial (Fin (m + p)) K,
      multivariateResultant hn hd_pos (blockMulForms M F) =
        M.det ^ (d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j)) *
          multivariateResultant hn hd_pos F := by
  let P : Matrix (Fin m) (Fin m) K → Prop := fun A ↦
    ∀ F : Fin (m + p) → MvPolynomial (Fin (m + p)) K,
      multivariateResultant hn hd_pos (blockMulForms A F) =
        A.det ^ (d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j)) *
          multivariateResultant hn hd_pos F
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hM ?_ ?_ ?_
  · intro D _ F
    let c : Fin (m + p) → K := fun k ↦ if h : k.val < m then D ⟨k.val, h⟩ else 1
    have hblk : blockMulForms (Matrix.diagonal D) F = fun k ↦ C (c k) * F k := by
      funext k; dsimp only [blockMulForms, c]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨k.val, h⟩]
        · simp
        · intro j _ hjk
          have hne : (⟨k.val, h⟩ : Fin m) ≠ j := fun heq ↦ hjk heq.symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp
    rw [hblk, multivariateResultant_smul hn hd_pos c F]
    congr 1
    rw [Fin.prod_univ_add (fun k : Fin (m + p) ↦ c k ^ ∏ l ∈ Finset.univ.erase k, d l),
      show (∏ j : Fin p, c (Fin.natAdd m j) ^
        (∏ l ∈ Finset.univ.erase (Fin.natAdd m j), d l)) = 1 from
        Finset.prod_eq_one fun j _ ↦ by simp [c], mul_one, Matrix.det_diagonal,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [c, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
    congr 1
    have hd0_pos : 0 < d₀ := by
      have h0 := hd ⟨0, hm⟩; have hp := hd_pos (Fin.castAdd p ⟨0, hm⟩); omega
    have hmul : d₀ * (∏ j ∈ Finset.univ.erase (Fin.castAdd p i), d j) =
        d₀ * (d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j)) := by
      calc d₀ * (∏ j ∈ Finset.univ.erase (Fin.castAdd p i), d j)
          = d (Fin.castAdd p i) * ∏ j ∈ Finset.univ.erase (Fin.castAdd p i), d j := by rw [hd i]
        _ = ∏ j : Fin (m + p), d j := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ _)
        _ = (∏ l : Fin m, d (Fin.castAdd p l)) * ∏ j : Fin p, d (Fin.natAdd m j) :=
            Fin.prod_univ_add d
        _ = d₀ ^ m * ∏ j : Fin p, d (Fin.natAdd m j) := by
            congr 1; simp [hd]
        _ = d₀ * (d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j)) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact Nat.eq_of_mul_eq_mul_left hd0_pos hmul
  · intro t F
    let ti := Fin.castAdd p t.i
    let tj := Fin.castAdd p t.j
    have hti_ne : ti ≠ tj :=
      fun heq ↦ t.hij (Fin.ext (by simpa [ti, tj] using congrArg Fin.val heq))
    have hdt : d ti = d tj := (hd t.i).trans (hd t.j).symm
    have hblk : blockMulForms t.toMatrix F = Function.update F ti (F ti + C t.c * F tj) := by
      funext k
      by_cases hk : k = ti
      · subst hk
        rw [blockMulForms_castAdd, Function.update_self]
        rw [Finset.sum_eq_add t.i t.j t.hij]
        · simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
            t.hij, t.hij.symm, tj, ti]
        · intro b _ ⟨hbi, hbj⟩
          have h1 : t.i ≠ b := Ne.symm hbi
          have h2 : t.j ≠ b := Ne.symm hbj
          simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, h1, h2]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Function.update_of_ne hk]
        dsimp only [blockMulForms]; split_ifs with hkm
        · have hk_ne_i : t.i ≠ ⟨k.val, hkm⟩ :=
            fun heq ↦ hk (Fin.ext (by simpa [ti] using congrArg Fin.val heq.symm))
          rw [Finset.sum_eq_single ⟨k.val, hkm⟩]
          · simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, hk_ne_i]
          · intro b _ hbk
            have hkb : (⟨k.val, hkm⟩ : Fin m) ≠ b := Ne.symm hbk
            simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, hk_ne_i, hkb]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rfl
    rw [hblk, multivariateResultant_rowAdd hn hd_pos F hti_ne hdt t.c, t.det, one_pow, one_mul]
  · intro A B _ _ hA hB F
    rw [blockMulForms_mul, hA, hB, ← mul_assoc, Matrix.det_mul, mul_pow]

/-- **Equation-block left linear action**: left-multiplying the first `m` forms of common degree
`d₀` by `M : Matrix (Fin m) (Fin m) R` multiplies `multivariateResultant` by
`M.det ^ (d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j))` over any commutative ring `R`. -/
theorem multivariateResultant_blockMul_left {m p d₀ : ℕ} (hn : 1 ≤ m + p) {d : Fin (m + p) → ℕ}
    (hd : ∀ i : Fin m, d (Fin.castAdd p i) = d₀) (hd_pos : ∀ k, 1 ≤ d k)
    {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin m) R)
    (F : Fin (m + p) → MvPolynomial (Fin (m + p)) R) :
    multivariateResultant hn hd_pos (blockMulForms M F) =
      M.det ^ (d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j)) *
        multivariateResultant hn hd_pos F := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hblk : blockMulForms M F = F := by
      funext k; dsimp only [blockMulForms]; simp
    have hdet : M.det = 1 := Matrix.det_isEmpty
    rw [hblk, hdet, one_pow, one_mul]
  · let V := ResultantVar (m + p) d ⊕ (Fin m × Fin m)
    let F_u : Fin (m + p) → MvPolynomial (Fin (m + p)) (MvPolynomial V ℤ) :=
      fun k ↦ MvPolynomial.map (rename (Sum.inl : ResultantVar (m + p) d → V)).toRingHom
        (univHomogPoly (m + p) d ℤ k)
    let M_u : Matrix (Fin m) (Fin m) (MvPolynomial V ℤ) := Matrix.of fun i j ↦ X (Sum.inr (i, j))
    let E := d₀ ^ (m - 1) * ∏ j : Fin p, d (Fin.natAdd m j)
    let Δ_Z : MvPolynomial V ℤ :=
      multivariateResultant hn hd_pos (blockMulForms M_u F_u) -
        M_u.det ^ E * multivariateResultant hn hd_pos F_u
    have hΔ : Δ_Z = 0 := by
      let K := AlgebraicClosure ℚ
      apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
      rw [map_zero]
      let D_poly : MvPolynomial V K :=
        (Matrix.of fun i j : Fin m ↦ (X (Sum.inr (i, j)) : MvPolynomial V K)).det
      have hD_ne : D_poly ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by
        let u₁ : V → K := Sum.elim (fun _ ↦ 0) (fun q ↦ if q.1 = q.2 then 1 else 0)
        have h1 := congrArg (eval u₁) h0
        rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply] at h1
        have hmat' : (Matrix.of fun i j : Fin m ↦ (X (Sum.inr (i, j)) :
            MvPolynomial V K)).map (eval u₁) = 1 := by
          ext i j; simp [u₁, Matrix.one_apply]
        rw [hmat'] at h1; simp at h1)
      apply mul_left_cancel₀ hD_ne; rw [mul_zero]
      apply MvPolynomial.funext; intro u
      rw [map_mul, map_zero]
      by_cases hDu : eval u D_poly = 0
      · rw [hDu, zero_mul]
      · rw [mul_eq_zero]; right
        let φK : MvPolynomial V ℤ →+* K :=
          (eval u).comp (MvPolynomial.map (Int.castRingHom K))
        let F_K : Fin (m + p) → MvPolynomial (Fin (m + p)) K :=
          fun k ↦ MvPolynomial.map (eval (u ∘ Sum.inl)) (univHomogPoly (m + p) d K k)
        let M_K : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ u (Sum.inr (i, j))
        have hev_Fu : ∀ k, MvPolynomial.map φK (F_u k) = F_K k := fun k ↦
          map_eval_comp_map_rename_univHomogPoly Sum.inl u (u ∘ Sum.inl) (fun _ ↦ rfl) k
        have hev_Mu : M_u.map φK = M_K := by ext i j; simp [M_u, M_K, φK]
        have hev_blk : ∀ k, MvPolynomial.map φK (blockMulForms M_u F_u k) =
            blockMulForms M_K F_K k := fun k ↦ by
          dsimp only [blockMulForms]; split_ifs with hkm
          · simp only [map_sum, map_mul, map_C, hev_Fu]
            simp [M_u, M_K, φK]
          · exact hev_Fu k
        have hMK_det : M_K.det ≠ 0 := by
          dsimp only [D_poly] at hDu
          rwa [RingHom.map_det, RingHom.mapMatrix_apply, show
            (Matrix.of fun i j : Fin m ↦ (X (Sum.inr (i, j)) : MvPolynomial V K)).map
              (eval u) = M_K from by ext i j; simp [M_K]] at hDu
        change φK Δ_Z = 0
        dsimp only [Δ_Z]
        rw [map_sub, map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, hev_Mu,
          map_multivariateResultant, map_multivariateResultant,
          show (fun k ↦ MvPolynomial.map φK (blockMulForms M_u F_u k)) =
            blockMulForms M_K F_K from _root_.funext hev_blk,
          show (fun k ↦ MvPolynomial.map φK (F_u k)) = F_K from _root_.funext hev_Fu,
          multivariateResultant_blockMul_left_field hm hn hd hd_pos K M_K hMK_det F_K, sub_self]
    let F_hom : Fin (m + p) → MvPolynomial (Fin (m + p)) R :=
      fun k ↦ homogeneousComponent (d k) (F k)
    have hF_hom : ∀ k, (F_hom k).IsHomogeneous (d k) :=
      fun k ↦ homogeneousComponent_isHomogeneous (d k) (F k)
    let evZ : MvPolynomial V ℤ →+* R :=
      eval₂Hom (Int.castRingHom R) (Sum.elim (fun v ↦ (F_hom v.1).coeff v.2.val)
          (fun q ↦ M q.1 q.2))
    have hevF : ∀ k, MvPolynomial.map evZ (F_u k) = F_hom k := fun k ↦
      map_evalResultantCoeffs_comp_rename_inl Sum.inl evZ F_hom hF_hom (fun _ ↦ by simp [evZ]) k
    have hevM : M_u.map evZ = M := by ext i j; simp [M_u, evZ]
    have hev_blk : ∀ k, MvPolynomial.map evZ (blockMulForms M_u F_u k) =
        blockMulForms M F_hom k := fun k ↦ by
      dsimp only [blockMulForms]; split_ifs with hkm
      · simp [map_sum, map_mul, hevF, M_u, evZ]
      · exact hevF k
    have hspec := congrArg evZ hΔ
    rw [map_zero] at hspec
    dsimp only [Δ_Z] at hspec
    rw [map_sub, map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, hevM,
      map_multivariateResultant, map_multivariateResultant,
      show (fun k ↦ MvPolynomial.map evZ (blockMulForms M_u F_u k)) =
        blockMulForms M F_hom from _root_.funext hev_blk,
      show (fun k ↦ MvPolynomial.map evZ (F_u k)) = F_hom from _root_.funext hevF,
      sub_eq_zero] at hspec
    have hhom_blk : blockMulForms M F_hom =
        fun k ↦ homogeneousComponent (d k) (blockMulForms M F k) := by
      funext k; dsimp only [blockMulForms]
      split_ifs with hkm
      · rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdk : d k = d (Fin.castAdd p j) := by
          have hk : k = Fin.castAdd p ⟨k.val, hkm⟩ := Fin.ext rfl
          rw [hk, hd ⟨k.val, hkm⟩, hd j]
        rw [homogeneousComponent_C_mul, hdk]
      · rfl
    rw [← multivariateResultant_homogeneousComponent hn hd_pos (blockMulForms M F),
      ← hhom_blk, hspec, multivariateResultant_homogeneousComponent hn hd_pos F]

/-- Left linear combination of equal-degree forms `i ↦ ∑ j, C (M i j) * F j` multiplies
`multivariateResultant` by `M.det ^ (d₀ ^ (n - 1))`. -/
theorem multivariateResultant_comp_linearForms_left {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn (d := fun _ ↦ d₀) (fun _ ↦ hd₀)
        (fun i ↦ ∑ j : Fin n, C (M i j) * F j) =
      M.det ^ (d₀ ^ (n - 1)) *
        multivariateResultant hn (d := fun _ ↦ d₀) (fun _ ↦ hd₀) F := by
  have hblk : blockMulForms (p := 0) M F = fun i ↦ ∑ j : Fin n, C (M i j) * F j := by
    funext i; dsimp only [blockMulForms]; simp
  have h := multivariateResultant_blockMul_left (m := n) (p := 0) (d := fun _ ↦ d₀)
    hn (fun _ ↦ rfl) (fun _ ↦ hd₀) M F
  simpa [hblk, Finset.univ_eq_empty] using h

end BlockMulLeft

/-! ### 6. Concrete witnesses over `ℤ` -/

section LinearInvarianceWitnesses

-- Concrete witness over `ℤ` verifying `multivariateResultant_linearSubst` on `Fin 2`
-- quadratic forms: transforming `(X₀² - X₁², X₀² + X₁²)` by `M = [[1, 1], [0, 2]]` (`det M = 2`)
-- yields resultant `2⁴ * 4 = 64`, verified both via `multivariateResultant_linearSubst`
-- and via direct Sylvester resultant evaluation.
example :
    let F : Fin 2 → MvPolynomial (Fin 2) ℤ :=
      fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else X 0 ^ 2 + X 1 ^ 2
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 2
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide)
      (fun i ↦ linearSubst M (F i)) = 64 := by
  intro F M
  have hdet : M.det = 2 := by
    simp [M, Matrix.det_fin_two]
  have hF : ∀ i : Fin 2, (F i).IsHomogeneous 2 := fun i ↦ by
    fin_cases i
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).sub
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).add
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
  have hF4 : multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide) F =
      4 := by
    rw [multivariateResultant_quadric_fin_two_eq_det hF,
      det_macaulayMatrix_fin_two_eq_resultant _ hF]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hf : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 0) =
        (1 - Polynomial.X) * (1 + Polynomial.X) := by
      change (eval₂Hom Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X)) (F 0) = _
      simp only [F, ↓reduceIte, map_sub, map_pow, coe_eval₂Hom, eval₂_X, h10]; ring
    have hg : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 1) =
        Polynomial.X ^ 2 + 1 := by
      simp only [F, h10, ↓reduceIte, eval₂_add, eval₂_X_pow, one_pow, add_comm]
    have hg_deg : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree ≤ 2 := by compute_degree!
    have hd1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
    have hd2 : (1 + Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
    have hmul : Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
        ((1 - Polynomial.X) * (1 + Polynomial.X)) 2 2 =
        Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ) (1 - Polynomial.X) 2 1 *
          Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ) (1 + Polynomial.X) 2 1 := by
      have h := Polynomial.resultant_mul_right (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
        (1 - Polynomial.X) (1 + Polynomial.X) 2 hg_deg
      rwa [hd1, hd2] at h
    have hr1 : Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
        (1 - Polynomial.X) 2 1 = 2 := by
      have heq : (1 - Polynomial.X : Polynomial ℤ) =
          Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) := by ext; simp
      rw [heq, Polynomial.resultant_C_mul_right,
        Polynomial.resultant_X_sub_C_right _ 2 1 hg_deg]; norm_num
    have hr2 : Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
        (1 + Polynomial.X) 2 1 = 2 := by
      have heq : (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X - Polynomial.C (-1) := by
        ext; simp [sub_neg_eq_add, add_comm]
      rw [heq, Polynomial.resultant_X_sub_C_right _ 2 (-1) hg_deg]; norm_num
    rw [hf, hg, hmul, hr1, hr2]; norm_num
  rw [multivariateResultant_linearSubst, hF4, hdet]
  norm_num

-- Concrete independent witness over `ℤ` computing the resultant of `F ∘ M` directly via
-- `multivariateResultant_quadric_fin_two_eq_det` and univariate `Polynomial.resultant` to confirm
-- agreement with the linear change formula.
example :
    let F : Fin 2 → MvPolynomial (Fin 2) ℤ :=
      fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else X 0 ^ 2 + X 1 ^ 2
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 2
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide)
      (fun i ↦ linearSubst M (F i)) = 64 := by
  intro F M
  have hF : ∀ i : Fin 2, (F i).IsHomogeneous 2 := fun i ↦ by
    fin_cases i
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).sub
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).add
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
  have hFM : ∀ i : Fin 2, (linearSubst M (F i)).IsHomogeneous 2 :=
    fun i ↦ (hF i).linearSubst M
  rw [multivariateResultant_quadric_fin_two_eq_det hFM,
    det_macaulayMatrix_fin_two_eq_resultant _ hFM]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let g : Polynomial ℤ := 1 + 2 * Polynomial.X + 5 * Polynomial.X ^ 2
  have hg_deg : g.natDegree ≤ 2 := by dsimp only [g]; compute_degree!
  have hd1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hd2 : (1 + 3 * Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hf : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X)
      (linearSubst M (F 0)) = (1 - Polynomial.X) * (1 + 3 * Polynomial.X) := by
    change eval₂Hom Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X)
        (linearSubst M (F 0)) = (1 - Polynomial.X) * (1 + 3 * Polynomial.X)
    simp only [F, M, ↓reduceIte, map_sub, map_add, map_mul, map_pow, linearSubst_X,
      Fin.sum_univ_two, Matrix.of_apply, eval₂Hom_X', h10, map_zero, map_one, map_ofNat]
    ring
  have hg : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X)
      (linearSubst M (F 1)) = g := by
    change eval₂Hom Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X)
        (linearSubst M (F 1)) = g
    simp only [F, M, h10, ↓reduceIte, map_add, map_mul, map_pow, linearSubst_X,
      Fin.sum_univ_two, Matrix.of_apply, eval₂Hom_X', map_zero, map_one, map_ofNat, g]
    ring
  have hmul :
      Polynomial.resultant g ((1 - Polynomial.X) * (1 + 3 * Polynomial.X)) 2 2 =
        Polynomial.resultant g (1 - Polynomial.X) 2 1 *
          Polynomial.resultant g (1 + 3 * Polynomial.X) 2 1 := by
    have h := Polynomial.resultant_mul_right g (1 - Polynomial.X)
      (1 + 3 * Polynomial.X) 2 hg_deg
    rwa [hd1, hd2] at h
  have hr1 : Polynomial.resultant g (1 - Polynomial.X) 2 1 = 8 := by
    rw [show (1 - Polynomial.X : Polynomial ℤ) =
        Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) by ext; simp,
      Polynomial.resultant_C_mul_right,
      Polynomial.resultant_X_sub_C_right _ 2 1 hg_deg]
    dsimp only [g]; norm_num
  have hr2 : Polynomial.resultant g (1 + 3 * Polynomial.X) 2 1 = 8 := by
    have hq : ((Polynomial.resultant g (1 + 3 * Polynomial.X) 2 1 : ℤ) : ℚ) = (8 : ℚ) := by
      have hmap := Polynomial.resultant_map_map g (1 + 3 * Polynomial.X) 2 1 (Int.castRingHom ℚ)
      have hgQ : (g.map (Int.castRingHom ℚ)).natDegree ≤ 2 :=
        Polynomial.natDegree_map_le.trans hg_deg
      have hlin : (1 + 3 * Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℚ) =
          Polynomial.C (3 : ℚ) * (Polynomial.X - Polynomial.C (-1 / 3)) := by
        rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
          Polynomial.map_X, mul_sub, ← Polynomial.C_mul]
        ext n
        rcases n with _ | _ | _
        · simp [Polynomial.coeff_X]; norm_num
        · simp [Polynomial.coeff_one, Polynomial.coeff_X]
        · simp [Polynomial.coeff_one, Polynomial.coeff_X]
      rw [hlin, Polynomial.resultant_C_mul_right,
        Polynomial.resultant_X_sub_C_right _ 2 (-1 / 3) hgQ] at hmap
      have hval : (3 : ℚ) ^ 2 * ((-1 : ℚ) ^ 2 * (g.map (Int.castRingHom ℚ)).eval (-1 / 3)) =
          8 := by
        simp only [g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
          Polynomial.eval_ofNat, Polynomial.eval_X]
        norm_num
      exact hmap.symm.trans hval
    exact Int.cast_injective (α := ℚ) hq
  rw [hf, hg, hmul, hr1, hr2]; norm_num

-- Concrete mixed-degree witness over `ℤ` verifying `multivariateResultant_blockMul_left` for
-- `m = 2, p = 1`, degrees `![2, 2, 3]`, and symmetric `[[2, 1], [1, 2]]` (`det M = 3`), yielding
-- `3^(2^(2-1) * 3) = 729`.
example :
    let d : Fin (2 + 1) → ℕ := ![2, 2, 3]
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then (2 : ℤ) else 1
    let F : Fin (2 + 1) → MvPolynomial (Fin (2 + 1)) ℤ := fun k ↦ X k ^ d k
    multivariateResultant (n := 2 + 1) (by decide) (d := d) (fun k ↦ by fin_cases k <;> decide)
      (blockMulForms (p := 1) M F) = 729 := by
  intro d M F
  have hd : ∀ i : Fin 2, d (Fin.castAdd 1 i) = 2 := fun i ↦ by fin_cases i <;> rfl
  have hdet : M.det = 3 := by simp [M, Matrix.det_fin_two]
  rw [multivariateResultant_blockMul_left (m := 2) (p := 1) (by decide) hd _ M F,
    multivariateResultant_X_pow, hdet, mul_one]
  simp [d]

end LinearInvarianceWitnesses

end PaperLib.MvPolynomial
