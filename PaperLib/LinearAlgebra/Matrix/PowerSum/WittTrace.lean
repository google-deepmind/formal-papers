module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.WittVector.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Witt Ghost Subrings and Matrix Prime-Power Traces

This module defines Richman's Witt ghost subring $W(p, s, R) \subseteq R$ for a prime $p$,
level $s \in \mathbb{N}$, and commutative ring $R$ as the range of the $s$-th Witt vector
ghost component $\mathrm{WittVector.ghostComponent}\; s \colon W_p(R) \to+* R$, characterizes its
elements explicitly as Witt polynomial evaluations $\sum_{i=0}^s p^i x_i^{p^{s-i}}$, and proves
Richman's theorem that $\mathrm{tr}(M^{p^s}) \in W(p, s, R)$ for every square matrix
$M \in M_n(R)$.

## Main declarations

* `Ring.wittGhostSubring`: Richman's subring $W(p, s, R) \subseteq R$, defined as the range of
  `WittVector.ghostComponent s`.
* `Ring.wittGhostSubring_def`: definitional unfolding of `Ring.wittGhostSubring`.
* `Ring.mem_wittGhostSubring_iff`: explicit membership characterization
  $r \in W(p, s, R) \iff \exists x \colon \mathrm{Fin}(s + 1) \to R,\;
  r = \sum_{i=0}^s p^i x_i^{p^{s-i}}$.
* `Ring.ghostComponent_mem_wittGhostSubring`: every $s$-th ghost component lies in
  `Ring.wittGhostSubring p s R`.
* `Ring.sum_pow_mul_pow_mem_wittGhostSubring`: explicit constructor for elements of
  `Ring.wittGhostSubring p s R`.
* `Ring.mem_wittGhostSubring_two_one_iff`, `Ring.mem_wittGhostSubring_two_three_iff`: explicit
  coordinate characterizations for $(p, s) = (2, 1)$ and $(p, s) = (2, 3)$.
* `Matrix.trace_pow_prime_pow_mem_wittGhostSubring`: Richman's prime-power trace theorem
  $\mathrm{tr}(M^{p^s}) \in W(p, s, R)$ for any $M \in M_n(R)$.
* `Matrix.trace_pow_prime_pow_mem_wittGhostSubring_of_prime`: variant taking an explicit
  `Nat.Prime p` proof.
* `Ring.X_notMem_wittGhostSubring_two_one_zmod_two`: witness showing $W(2, 1, \mathbb{F}_2[X])$
  is a proper subring of $\mathbb{F}_2[X]$.

## References

* Rakesh Barai, Anuradha S. Garge, *Trace and discriminant criteria for a matrix to be a sum of
  sixth and eighth powers of matrices*, arXiv:2012.13855 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open BigOperators Finset MvPolynomial Polynomial

section GhostSubring

namespace Ring

/-- Richman's Witt ghost subring $W(p, s, R)$ of a commutative ring $R$ for a prime $p$ and
level $s \in \mathbb{N}$, defined as the range of the $s$-th Witt vector ghost component
$\mathrm{WittVector.ghostComponent}\; s \colon W_p(R) \to+* R$. Because `ghostComponent s` is a
ring homomorphism, $W(p, s, R)$ is automatically a `Subring R` (closed under $0$, $1$, addition,
subtraction, negation, and multiplication). -/
noncomputable def wittGhostSubring (p s : ℕ) (R : Type*) [CommRing R] [Fact p.Prime] :
    Subring R :=
  (WittVector.ghostComponent s : WittVector p R →+* R).range

/-- Definitional unfolding of `Ring.wittGhostSubring`. -/
theorem wittGhostSubring_def (p s : ℕ) (R : Type*) [CommRing R] [Fact p.Prime] :
    wittGhostSubring p s R = (WittVector.ghostComponent s : WittVector p R →+* R).range :=
  rfl

/-- Every $s$-th Witt vector ghost component belongs to `Ring.wittGhostSubring p s R`. -/
@[simp]
theorem ghostComponent_mem_wittGhostSubring (p s : ℕ) {R : Type*} [CommRing R] [Fact p.Prime]
    (w : WittVector p R) :
    WittVector.ghostComponent s w ∈ wittGhostSubring p s R :=
  ⟨w, rfl⟩

/-- Explicit characterization of membership in Richman's Witt ghost subring $W(p, s, R)$ as
sums $\sum_{i=0}^s p^i x_i^{p^{s-i}}$ for $x_0, \dots, x_s \in R$. -/
theorem mem_wittGhostSubring_iff (p s : ℕ) {R : Type*} [CommRing R] [Fact p.Prime] (r : R) :
    r ∈ wittGhostSubring p s R ↔
      ∃ x : Fin (s + 1) → R,
        r = ∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * x i ^ p ^ (s - (i : ℕ)) := by
  classical
  rw [wittGhostSubring_def, RingHom.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun i ↦ w.coeff i, ?_⟩
    rw [WittVector.ghostComponent_apply, _root_.aeval_wittPolynomial,
      ← Fin.sum_univ_eq_sum_range]
  · rintro ⟨x, rfl⟩
    refine ⟨WittVector.mk p fun k ↦ if hk : k < s + 1 then x ⟨k, hk⟩ else 0, ?_⟩
    rw [WittVector.ghostComponent_apply, _root_.aeval_wittPolynomial,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]

/-- Any sum of the form $\sum_{i=0}^s p^i x_i^{p^{s-i}}$ belongs to
`Ring.wittGhostSubring p s R`. -/
theorem sum_pow_mul_pow_mem_wittGhostSubring (p s : ℕ) {R : Type*} [CommRing R] [Fact p.Prime]
    (x : Fin (s + 1) → R) :
    (∑ i : Fin (s + 1), (p : R) ^ (i : ℕ) * x i ^ p ^ (s - (i : ℕ))) ∈
      wittGhostSubring p s R :=
  (mem_wittGhostSubring_iff p s _).2 ⟨x, rfl⟩

/-- Explicit coordinate characterization of $W(2, 1, R) = \{x_0^2 + 2 x_1 : x_0, x_1 \in R\}$. -/
theorem mem_wittGhostSubring_two_one_iff {R : Type*} [CommRing R] (r : R) :
    r ∈ wittGhostSubring 2 1 R ↔ ∃ x₀ x₁ : R, r = x₀ ^ 2 + 2 * x₁ := by
  rw [mem_wittGhostSubring_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x 0, x 1, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨x₀, x₁, rfl⟩
    exact ⟨![x₀, x₁], by simp [Fin.sum_univ_two]⟩

/-- Explicit coordinate characterization of
$W(2, 3, R) = \{x_0^8 + 2 x_1^4 + 4 x_2^2 + 8 x_3 : x_0, x_1, x_2, x_3 \in R\}$. -/
theorem mem_wittGhostSubring_two_three_iff {R : Type*} [CommRing R] (r : R) :
    r ∈ wittGhostSubring 2 3 R ↔
      ∃ x₀ x₁ x₂ x₃ : R, r = x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2 + 8 * x₃ := by
  rw [mem_wittGhostSubring_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x 0, x 1, x 2, x 3, ?_⟩
    simp [Fin.sum_univ_four]
    ring
  · rintro ⟨x₀, x₁, x₂, x₃, rfl⟩
    refine ⟨![x₀, x₁, x₂, x₃], ?_⟩
    simp [Fin.sum_univ_four]
    ring

end Ring

end GhostSubring

section MatrixTrace

private noncomputable def signedCharpolyCoeff {T : Type*} [CommRing T] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) T) (i : Fin n) : T :=
  (-1 : T) ^ ((i : ℕ) + 1) * A.charpoly.coeff (n - ((i : ℕ) + 1))

private lemma ghostComponent_map_witt {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Fact p.Prime] (f : R →+* S) (s : ℕ) (w : WittVector p R) :
    WittVector.ghostComponent s (WittVector.map f w) = f (WittVector.ghostComponent s w) := by
  simp only [WittVector.ghostComponent_apply, _root_.aeval_wittPolynomial,
    WittVector.map_coeff, map_sum, map_mul, map_pow, map_natCast]

private lemma ringHom_map_trace {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    f A.trace = (A.map f).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]

private lemma exists_wittVector_aeval_esymm_eq_sum_pow {p : ℕ} [Fact p.Prime] (s n : ℕ) :
    ∃ w : WittVector p (MvPolynomial (Fin n) ℤ),
      MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i + 1))
        (WittVector.ghostComponent s w) =
          ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (p ^ s) := by
  classical
  let B := MvPolynomial (Fin n) ℤ
  let Z : WittVector p B := ∑ i : Fin n, WittVector.teichmuller p (MvPolynomial.X i)
  have hZ_symm : ∀ k : ℕ, (Z.coeff k).IsSymmetric := by
    intro k σ
    have hmap : WittVector.map (MvPolynomial.rename σ).toRingHom Z = Z := by
      simp only [Z, map_sum]
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      rw [WittVector.map_teichmuller]
      congr 1
      exact MvPolynomial.rename_X σ i
    change (MvPolynomial.rename σ).toRingHom (Z.coeff k) = Z.coeff k
    rw [← WittVector.map_coeff, hmap]
  let e := MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)
  let w : WittVector p B :=
    WittVector.mk p fun k ↦ e.symm ⟨Z.coeff k, (MvPolynomial.mem_symmetricSubalgebra _).2
      (hZ_symm k)⟩
  refine ⟨w, ?_⟩
  have h_eq_alg :
      MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i + 1))
        (WittVector.ghostComponent s w) =
          (e (WittVector.ghostComponent s w)).val := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    rfl
  rw [h_eq_alg]
  have hmap_w :
      WittVector.map
        ((Subalgebra.val (MvPolynomial.symmetricSubalgebra (Fin n) ℤ)).toRingHom.comp e.toRingHom)
        w = Z := by
    ext k
    simp [w]
  have hghost_e :
      (e (WittVector.ghostComponent s w)).val =
        WittVector.ghostComponent s
          (WittVector.map
            ((Subalgebra.val (MvPolynomial.symmetricSubalgebra (Fin n) ℤ)).toRingHom.comp
              e.toRingHom) w) := by
    rw [ghostComponent_map_witt]
    rfl
  rw [hghost_e, hmap_w]
  simp [Z, map_sum, WittVector.ghostComponent_teichmuller]

private lemma eval₂_wittGhost_charpoly_eq_trace_of_splits {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] (s n : ℕ) (w : WittVector p (MvPolynomial (Fin n) ℤ))
    (hw : MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i + 1))
      (WittVector.ghostComponent s w) =
        ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (p ^ s))
    (N : Matrix (Fin n) (Fin n) K) (hN : N.charpoly.Splits) :
    MvPolynomial.eval₂ (Int.castRingHom K) (signedCharpolyCoeff n N)
      (WittVector.ghostComponent s w) = (N ^ (p ^ s)).trace := by
  classical
  let m : Multiset K := N.charpoly.roots
  have hdeg : N.charpoly.natDegree = n := by
    simp
  have hcard : m.card = n := by
    rw [← hdeg]
    exact Polynomial.splits_iff_card_roots.1 hN
  have hesymm : ∀ i : Fin n, signedCharpolyCoeff n N i = m.esymm ((i : ℕ) + 1) := by
    intro i
    have hi_le : n - ((i : ℕ) + 1) ≤ N.charpoly.natDegree := by
      rw [hdeg]
      exact Nat.sub_le _ _
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hN hi_le
    rw [(Matrix.charpoly_monic N).leadingCoeff, one_mul, hdeg] at hvieta
    have hsub : n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 :=
      Nat.sub_sub_self (Nat.succ_le_of_lt i.isLt)
    rw [hsub] at hvieta
    rw [signedCharpolyCoeff, hvieta, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [show signedCharpolyCoeff n N = fun i : Fin n ↦ m.esymm ((i : ℕ) + 1) from funext hesymm]
  have h_aeval_eq :
      MvPolynomial.eval₂ (Int.castRingHom K) (fun i : Fin n ↦ m.esymm ((i : ℕ) + 1))
        (WittVector.ghostComponent s w) =
          MvPolynomial.aeval (fun i : Fin n ↦ m.esymm ((i : ℕ) + 1))
            (WittVector.ghostComponent s w) := by
    rw [MvPolynomial.aeval_def]
    rfl
  let u : MvPolynomial (Fin n) ℤ :=
    (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)).symm
      (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin n) (Polynomial.X ^ (p ^ s)))
  have hu : WittVector.ghostComponent s w = u := by
    apply (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)).injective
    rw [AlgEquiv.apply_symm_apply]
    ext1
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply,
      MvPolynomial.symmetricSubalgebra.coe_sumPolynomial, hw]
    simp only [map_pow, Polynomial.aeval_X]
  let r : Fin n → K := fun j ↦ m.toList[j]'(by simp [hcard])
  have hm_eq : Finset.univ.val.map r = m := by
    rw [← Multiset.coe_toList m, Fin.univ_def, Multiset.map_coe]
    congr 1
    exact List.ext_getElem (by simp [hcard]) fun i hi₁ hi₂ ↦ by simp [r]
  have h_aeval_m :
      MvPolynomial.aeval (fun i : Fin n ↦ m.esymm ((i : ℕ) + 1))
        (WittVector.ghostComponent s w) =
          MvPolynomial.aeval r
            ((MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin n) (Polynomial.X ^ (p ^ s)) :
              MvPolynomial.symmetricSubalgebra (Fin n) ℤ) : MvPolynomial (Fin n) ℤ) := by
    rw [hu, ← hm_eq]
    have hes : ∀ i : Fin n,
        (Finset.univ.val.map r).esymm ((i : ℕ) + 1) =
          MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) := by
      intro i
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    simp_rw [hes, ← MvPolynomial.comp_aeval]
    have hcomp :
        (MvPolynomial.aeval r).comp
          (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) u =
          MvPolynomial.aeval r
            ((MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n) u :
              MvPolynomial.symmetricSubalgebra (Fin n) ℤ) : MvPolynomial (Fin n) ℤ) := by
      rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply]
      rfl
    rw [hcomp, AlgEquiv.apply_symm_apply]
  rw [h_aeval_eq, h_aeval_m, MvPolynomial.symmetricSubalgebra.coe_sumPolynomial, map_sum]
  simp only [map_pow, Polynomial.aeval_X, MvPolynomial.aeval_X]
  have h_sum_m : (∑ i : Fin n, r i ^ p ^ s) = (m.map (fun x ↦ x ^ p ^ s)).sum := by
    rw [← hm_eq, Finset.sum_eq_multiset_sum, Multiset.map_map]
    simp
  rw [h_sum_m]
  have htr := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hN (Polynomial.X ^ (p ^ s))
  simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at htr
  exact htr.symm

namespace Matrix

/-- **Richman's prime-power trace theorem**: for any prime $p$, natural numbers
$s, n \in \mathbb{N}$, commutative ring $R$, and square matrix $M \in M_n(R)$, the trace
$\mathrm{tr}(M^{p^s})$ lies in Richman's Witt ghost subring
$W(p, s, R) = \mathrm{range}(\mathrm{ghostComponent}\; s)$. -/
theorem trace_pow_prime_pow_mem_wittGhostSubring {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] (s n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (M ^ p ^ s).trace ∈ Ring.wittGhostSubring p s R := by
  classical
  obtain ⟨w, hw⟩ := exists_wittVector_aeval_esymm_eq_sum_pow (p := p) s n
  let S := MvPolynomial (Fin n × Fin n) ℤ
  let M_gen : Matrix (Fin n) (Fin n) S := Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let K := AlgebraicClosure (FractionRing S)
  let ι : S →+* K :=
    (algebraMap (FractionRing S) K).comp (algebraMap S (FractionRing S))
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap (FractionRing S) K)).comp
      (IsFractionRing.injective S (FractionRing S))
  let M_K : Matrix (Fin n) (Fin n) K := M_gen.map ι
  have hK_eq :
      MvPolynomial.eval₂ (Int.castRingHom K) (signedCharpolyCoeff n M_K)
        (WittVector.ghostComponent s w) = (M_K ^ (p ^ s)).trace :=
    eval₂_wittGhost_charpoly_eq_trace_of_splits s n w hw M_K (IsAlgClosed.splits _)
  have hS_eq :
      MvPolynomial.eval₂ (Int.castRingHom S) (signedCharpolyCoeff n M_gen)
        (WittVector.ghostComponent s w) = (M_gen ^ (p ^ s)).trace := by
    apply hι_inj
    have hcoeff : ∀ i : Fin n, ι (signedCharpolyCoeff n M_gen i) = signedCharpolyCoeff n M_K i := by
      intro i
      simp [signedCharpolyCoeff, M_K, Matrix.charpoly_map]
    have h_lhs :
        ι (MvPolynomial.eval₂ (Int.castRingHom S) (signedCharpolyCoeff n M_gen)
          (WittVector.ghostComponent s w)) =
          MvPolynomial.eval₂ (Int.castRingHom K) (signedCharpolyCoeff n M_K)
            (WittVector.ghostComponent s w) := by
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · exact RingHom.ext_int _ _
      · ext i
        exact hcoeff i
    have h_rhs : ι (M_gen ^ (p ^ s)).trace = (M_K ^ (p ^ s)).trace := by
      rw [ringHom_map_trace, ← RingHom.mapMatrix_apply, map_pow]
      rfl
    rw [h_lhs, h_rhs, hK_eq]
  let ev : S →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun ij : Fin n × Fin n ↦ M ij.1 ij.2
  have hev_M : M_gen.map ev = M := by
    ext i j
    simp only [Matrix.map_apply, M_gen, Matrix.of_apply, ev]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hR_eq :
      MvPolynomial.eval₂ (Int.castRingHom R) (signedCharpolyCoeff n M)
        (WittVector.ghostComponent s w) = (M ^ (p ^ s)).trace := by
    have h := congrArg ev hS_eq
    have hcoeff : ∀ i : Fin n, ev (signedCharpolyCoeff n M_gen i) = signedCharpolyCoeff n M i := by
      intro i
      have hcp : M_gen.charpoly.map ev = M.charpoly := by
        rw [← Matrix.charpoly_map, hev_M]
      simp [signedCharpolyCoeff, ← hcp]
    have h_lhs :
        ev (MvPolynomial.eval₂ (Int.castRingHom S) (signedCharpolyCoeff n M_gen)
          (WittVector.ghostComponent s w)) =
          MvPolynomial.eval₂ (Int.castRingHom R) (signedCharpolyCoeff n M)
            (WittVector.ghostComponent s w) := by
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · exact RingHom.ext_int _ _
      · ext i
        exact hcoeff i
    have h_rhs : ev (M_gen ^ (p ^ s)).trace = (M ^ (p ^ s)).trace := by
      rw [ringHom_map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hev_M]
    rw [h_lhs, h_rhs] at h
    exact h
  let evA : MvPolynomial (Fin n) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (signedCharpolyCoeff n M)
  refine ⟨WittVector.map evA w, ?_⟩
  rw [ghostComponent_map_witt]
  exact hR_eq

/-- Variant of `Matrix.trace_pow_prime_pow_mem_wittGhostSubring` taking an explicit proof
`hp : Nat.Prime p` instead of a `Fact p.Prime` instance. -/
theorem trace_pow_prime_pow_mem_wittGhostSubring_of_prime {R : Type*} [CommRing R]
    {p : ℕ} (hp : Nat.Prime p) (s n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    have : Fact p.Prime := ⟨hp⟩
    (M ^ p ^ s).trace ∈ Ring.wittGhostSubring p s R := by
  have : Fact p.Prime := ⟨hp⟩
  exact trace_pow_prime_pow_mem_wittGhostSubring s n M

end Matrix

end MatrixTrace

section Witness

/-- Witness showing that $W(2, 1, \mathbb{F}_2[X])$ is a proper subring of $\mathbb{F}_2[X]$:
the indeterminate $X$ does not lie in $W(2, 1, \mathbb{F}_2[X])$. -/
theorem Ring.X_notMem_wittGhostSubring_two_one_zmod_two :
    (Polynomial.X : (ZMod 2)[X]) ∉ Ring.wittGhostSubring 2 1 (ZMod 2)[X] := by
  rw [Ring.mem_wittGhostSubring_two_one_iff]
  rintro ⟨x₀, x₁, hx⟩
  have htwo_zmod : (2 : ZMod 2) = 0 := by decide
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = Polynomial.C (2 : ZMod 2) from rfl, htwo_zmod, map_zero]
  rw [htwo, zero_mul, add_zero] at hx
  have hdeg := congrArg Polynomial.natDegree hx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

end Witness
