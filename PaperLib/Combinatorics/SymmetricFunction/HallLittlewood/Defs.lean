module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import Mathlib.Data.Fintype.Perm
import TauCeti.RingTheory.MvPolynomial.Prime
import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Hall–Littlewood Polynomials $P_\mu(X_n; t)$

This module constructs the Hall–Littlewood symmetric polynomials $P_\mu(x_0, \dots, x_{n-1}; t)$
over any commutative ring $R$ and parameter $t \in R$ via Macdonald's unnormalized symmetrizer
in the universal ring $\mathbb{Z}[t][x_0, \dots, x_{n-1}]$, avoiding all division in $R$.

## Main declarations

- `TauCeti.hlKernel`: the $t$-deformed Vandermonde kernel $\prod_{i < j} (x_i - t x_j)$.
- `TauCeti.hlSymmetrizer`: Macdonald's unnormalized symmetrizer $R_\mu(x_0, \dots, x_{n-1}; t)$.
- `TauCeti.hlPartMult`, `TauCeti.hlMultiplicityPoly`: part multiplicities $m_k(\mu, n)$ and the
  monic multiplicity $t$-factorial $v_\mu(n; t) = \prod_k [m_k(\mu, n)]_t! \in \mathbb{Z}[t]$.
- `TauCeti.hallLittlewoodPPoly`, `TauCeti.hallLittlewoodP`: the Hall–Littlewood polynomial
  $P_\mu(x_0, \dots, x_{n-1}; t)$ universally in $\mathbb{Z}[t][x_0, \dots, x_{n-1}]$ and over any
  commutative ring $R$ at any parameter $t \in R$.
- `TauCeti.isSymmetric_hallLittlewoodP`, `TauCeti.isHomogeneous_hallLittlewoodP`:
  symmetry and homogeneity of $P_\mu(X_n; t)$.
-/

public section

namespace TauCeti

open Finset MvPolynomial Equiv
open scoped Polynomial
open YoungDiagram (ofPartition card_ofPartition)

/-! ### Vandermonde alternant and skew-symmetric divisibility -/

section VandermondeDivisibility

private theorem prod_Ioi_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ i : Fin (n + 1), ∏ j ∈ Ioi i, f i j) =
      (∏ i : Fin n, f i.castSucc (Fin.last n)) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, f i.castSucc j.castSucc := by
  rw [Fin.prod_univ_castSucc, prod_eq_one (fun j hj ↦ absurd (mem_Ioi.mp hj)
    (not_lt_of_ge (Fin.le_last j))), mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show Ioi i.castSucc = insert (Fin.last n)
      ((Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) by
    ext j; simp only [mem_Ioi, mem_insert, mem_map, Function.Embedding.coeFn_mk]
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_lt_last]
    | cast k => simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last k).ne],
    prod_insert (by
      simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun k _ hk ↦ (Fin.castSucc_lt_last k).ne hk), prod_map]; rfl

/-- The staircase alternant `a_δ` (`δ_j = n - 1 - j`) equals `∏_{i < j} (x_i - x_j)`. -/
theorem alternant_staircase_eq_prod (R : Type*) [CommRing R] (n : ℕ) :
    alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - X j) := by
  rw [← alternant_rev_fin_val_eq_vandermonde]
  congr 1; funext j; simp [Fin.val_rev]; omega

/-- The skew-symmetrization operator `∑ σ ∈ S_n, sgn(σ) • σ(p)` on `MvPolynomial (Fin n) R`. -/
noncomputable def skewSymmetrize {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ σ : Perm (Fin n), Perm.sign σ • rename σ p

/-- Definitional unfolding of `TauCeti.skewSymmetrize`. -/
theorem skewSymmetrize_def {R : Type*} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    skewSymmetrize p = ∑ σ : Perm (Fin n), Perm.sign σ • rename σ p := (rfl)

/-- `skewSymmetrize` is additive. -/
@[simp] theorem skewSymmetrize_add {R : Type*} [CommRing R] {n : ℕ}
    (p q : MvPolynomial (Fin n) R) :
    skewSymmetrize (p + q) = skewSymmetrize p + skewSymmetrize q := by
  simp only [skewSymmetrize_def, map_add, smul_add, sum_add_distrib]

/-- `skewSymmetrize` commutes with scalar multiplication. -/
@[simp] theorem skewSymmetrize_C_mul {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (p : MvPolynomial (Fin n) R) :
    skewSymmetrize (C c * p) = C c * skewSymmetrize p := by
  simp only [skewSymmetrize_def, map_mul, rename_C, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring

/-- `skewSymmetrize` commutes with multiplication by a symmetric polynomial. -/
theorem skewSymmetrize_mul_of_isSymmetric {R : Type*} [CommRing R] {n : ℕ}
    {s : MvPolynomial (Fin n) R} (hs : s.IsSymmetric) (p : MvPolynomial (Fin n) R) :
    skewSymmetrize (s * p) = s * skewSymmetrize p := by
  simp only [skewSymmetrize_def, map_mul, mul_sum]
  exact sum_congr rfl fun σ _ ↦ by
    rw [hs σ, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring

/-- `skewSymmetrize` commutes with coefficient ring homomorphisms. -/
theorem map_skewSymmetrize {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map f (skewSymmetrize p) = skewSymmetrize (MvPolynomial.map f p) := by
  simp only [skewSymmetrize_def, map_sum, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast,
    map_rename]

/-- Permuting the variables of `skewSymmetrize p` multiplies by `Perm.sign τ`. -/
@[simp] theorem rename_skewSymmetrize {R : Type*} [CommRing R] {n : ℕ}
    (τ : Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    rename τ (skewSymmetrize p) = Perm.sign τ • skewSymmetrize p := by
  simp only [skewSymmetrize_def, map_sum, map_zsmul, Units.smul_def, rename_rename, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  change (Perm.sign σ : ℤ) • rename (⇑τ ∘ ⇑σ) p =
    (Perm.sign τ : ℤ) • (Perm.sign (τ * σ) : ℤ) • rename (⇑(τ * σ)) p
  rw [Perm.coe_mul, Perm.sign_mul, Units.val_mul, ← mul_zsmul, ← mul_assoc]
  rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]

/-- `skewSymmetrize` of a homogeneous polynomial is homogeneous of the same degree. -/
theorem isHomogeneous_skewSymmetrize {R : Type*} [CommRing R] {n d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) :
    (skewSymmetrize p).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial (Fin n) R)]
  refine IsHomogeneous.C_mul (fun u hu ↦ ?_) _
  have hdeg : (Finsupp.equivMapDomain σ.symm u).degree = u.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Fintype.sum_equiv σ _ _ fun _ ↦ by simp
  have h1 : (rename σ p).coeff u = p.coeff (Finsupp.equivMapDomain σ.symm u) := by
    conv_lhs => rw [show u = Finsupp.mapDomain σ (Finsupp.equivMapDomain σ.symm u) by
      ext i; rw [← Finsupp.equivMapDomain_eq_mapDomain (σ : Fin n ≃ Fin n),
        Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]]
    exact coeff_rename_mapDomain _ σ.injective _ _
  have h2 : (Finsupp.equivMapDomain σ.symm u).degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (h1 ▸ hu)
  rw [show (Finsupp.weight (1 : Fin n → ℕ)) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  omega

/-- Evaluating `skewSymmetrize p` at any point with two equal coordinates gives `0`. -/
theorem aeval_skewSymmetrize_eq_zero_of_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (p : MvPolynomial (Fin n) R) (f : Fin n → S) {i j : Fin n} (hij : i ≠ j)
    (hf : f i = f j) : aeval f (skewSymmetrize p) = 0 := by
  let τ : Perm (Fin n) := Equiv.swap i j
  have hcomp : f ∘ ⇑τ = f := funext fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [τ, hf]
    · by_cases hkj : k = j
      · subst hkj; simp [τ, hf]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hsign : Perm.sign τ = -1 := Perm.sign_swap hij
  rw [show aeval f (skewSymmetrize p) =
      ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : S) * aeval (f ∘ ⇑σ) p by
    simp only [skewSymmetrize_def, map_sum, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast,
      aeval_rename]]
  let evenSet : Finset (Perm (Fin n)) := univ.filter fun σ ↦ Perm.sign σ = 1
  rw [← Finset.sum_add_sum_compl evenSet, show ∑ σ ∈ evenSetᶜ,
      ((Perm.sign σ : ℤ) : S) * aeval (f ∘ ⇑σ) p =
      -∑ σ ∈ evenSet, ((Perm.sign σ : ℤ) : S) * aeval (f ∘ ⇑σ) p by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨τ * σ, ?_, by simp [τ, ← mul_assoc]⟩) fun _ _ ↦ by
        simp [Perm.sign_mul, hsign, Perm.coe_mul, ← Function.comp_assoc, hcomp]
    · simp only [mem_compl, mem_filter, mem_univ, true_and, evenSet] at hσ ⊢
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h
      · exact absurd h hσ
      · simp [Perm.sign_mul, hsign, h]
    · simp only [mem_compl, mem_filter, mem_univ, true_and, evenSet] at hσ ⊢
      rw [Perm.sign_mul, hsign, hσ]; decide, add_neg_cancel]

/-- Over any commutative ring `R`, the staircase alternant `a_δ` divides `skewSymmetrize p`. -/
theorem alternant_staircase_dvd_skewSymmetrize {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) ∣ skewSymmetrize p := by
  have hrev : alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      Perm.sign (Fin.revPerm (n := n)) •
        ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) := by
    rw [← alternant_fin_val_eq_vandermonde, ← alternant_rev_fin_val_eq_sign_smul]
    congr 1; funext j; simp [Fin.val_rev]; omega
  rw [hrev]
  obtain ⟨u, hu⟩ := MvPolynomial.vandermonde_dvd_of_forall_dvd (p := skewSymmetrize p)
    fun i j hij ↦ by
      rw [MvPolynomial.X_sub_X_dvd_iff, MvPolynomial.rename_eq_aeval]
      exact aeval_skewSymmetrize_eq_zero_of_eq p _ hij.ne (by simp [Function.update_of_ne hij.ne])
  refine ⟨Perm.sign (Fin.revPerm (n := n)) • u, ?_⟩
  rw [hu, Units.smul_def, Units.smul_def, smul_mul_assoc, mul_smul_comm, ← mul_zsmul]
  rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := n))) with hs | hs <;> simp [hs]

end VandermondeDivisibility

/-! ### The Hall–Littlewood kernel and single-block symmetrizer identity -/

section HLKernel

private theorem card_Ioi_fin {n : ℕ} (i : Fin n) : (Ioi i).card = n - 1 - (i : ℕ) := by
  rw [show (Ioi i).card = (Finset.Ioc (i : ℕ) (n - 1)).card from
    Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ mem_Ioc.mpr ⟨show i < j from mem_Ioi.mp hj, Nat.le_sub_one_of_lt j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := i.isLt; have := (mem_Ioc.mp hm).2; omega⟩,
        mem_Ioi.mpr (mem_Ioc.mp hm).1, rfl⟩), Nat.card_Ioc]

/-- The $t$-deformed Vandermonde kernel $\prod_{0 \le i < j < n} (x_i - t x_j)$. -/
noncomputable def hlKernel {R : Type*} [CommRing R] (n : ℕ) (t : R) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - C t * X j)

/-- Definitional expansion of `TauCeti.hlKernel`. -/
theorem hlKernel_def {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    hlKernel n t = ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - C t * X j) := (rfl)

/-- Mapping `hlKernel` along a ring homomorphism `f : R →+* S` evaluates `t` via `f`. -/
@[simp] theorem map_hlKernel {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (t : R) : MvPolynomial.map f (hlKernel n t) = hlKernel n (f t) := by
  simp [hlKernel_def, map_prod]

/-- At `t = 0`, `hlKernel n 0` equals the staircase monomial `∏ i, X i ^ (n - 1 - i)`. -/
theorem hlKernel_zero {R : Type*} [CommRing R] (n : ℕ) :
    hlKernel n (0 : R) = ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - 1 - (i : ℕ)) := by
  simp only [hlKernel_def, map_zero, zero_mul, sub_zero, Finset.prod_const, card_Ioi_fin]

/-- At `t = 1`, `hlKernel n 1` equals the staircase Vandermonde alternant. -/
theorem hlKernel_one {R : Type*} [CommRing R] (n : ℕ) :
    hlKernel n (1 : R) = alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
  rw [alternant_staircase_eq_prod]; simp [hlKernel_def]

/-- `hlKernel n t` is homogeneous of degree `n.choose 2`. -/
theorem isHomogeneous_hlKernel {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (hlKernel n t).IsHomogeneous (n.choose 2) := by
  rw [hlKernel_def, ← show ∑ i : Fin n, (Ioi i).card = n.choose 2 by
    simp_rw [card_Ioi_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
      show ∑ i ∈ range n, (n - 1 - i) = ∑ i ∈ range n, i from
        Finset.sum_range_reflect (fun i ↦ i) n,
      Finset.sum_range_id, Nat.choose_two_right]]
  refine IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
  rw [show (Ioi i).card = ∑ _ ∈ Ioi i, 1 by simp]
  exact IsHomogeneous.prod _ _ _ fun j _ ↦ (isHomogeneous_X R i).sub ((isHomogeneous_X R j).C_mul t)

private theorem prod_pow_sub_pow_succ_eq_qFactorial_mul {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (t ^ (i : ℕ) - t ^ ((j : ℕ) + 1))) =
      QAnalogue.qFactorial t n * ∏ i : Fin n, ∏ j ∈ Ioi i, (t ^ (i : ℕ) - t ^ (j : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Ioi_succ (fun a b : Fin (n + 1) ↦ t ^ (a : ℕ) - t ^ ((b : ℕ) + 1)),
      prod_Ioi_succ (fun a b : Fin (n + 1) ↦ t ^ (a : ℕ) - t ^ (b : ℕ))]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, QAnalogue.qFactorial_succ]
    have hfac (m : ℕ) (hm : n ≤ m) : ∏ i : Fin n, (t ^ (i : ℕ) - t ^ m) =
        (∏ i : Fin n, t ^ (i : ℕ)) * ∏ i : Fin n, (1 - t ^ (m - (i : ℕ))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have hbij (a : ℕ) : ∏ i : Fin n, (1 - t ^ (n + a - (i : ℕ))) =
        ∏ k ∈ Finset.Icc (a + 1) (n + a), (1 - t ^ k) :=
      Finset.prod_bij (fun i _ ↦ n + a - (i : ℕ))
        (fun i _ ↦ mem_Icc.mpr ⟨by have := i.isLt; omega, by omega⟩)
        (fun x _ y _ h ↦ Fin.ext (by have := x.isLt; have := y.isLt; omega))
        (fun k hk ↦ ⟨⟨n + a - k, by have := mem_Icc.mp hk; omega⟩, mem_univ _,
          by dsimp only; have := mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
    suffices h1 : (∏ i : Fin n, (1 - t ^ (n + 1 - (i : ℕ)))) =
        QAnalogue.qInt t (n + 1) * ∏ i : Fin n, (1 - t ^ (n - (i : ℕ))) by
      rw [hfac (n + 1) (Nat.le_succ n), hfac n le_rfl, h1]; ring
    rw [hbij 1, show ∏ i : Fin n, (1 - t ^ (n - (i : ℕ))) =
      ∏ k ∈ Finset.Icc 1 n, (1 - t ^ k) from by simpa using hbij 0]
    rcases n with _ | n
    · simp
    · rw [show Finset.Icc 2 (n + 1 + 1) = insert (n + 2) (Finset.Icc 2 (n + 1)) by
            ext k; simp only [mem_Icc, mem_insert]; omega,
        show Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) by
            ext k; simp only [mem_Icc, mem_insert]; omega,
        prod_insert (by simp), prod_insert (by simp), pow_one, ← mul_assoc,
        mul_comm (QAnalogue.qInt t (n + 2)) (1 - t), QAnalogue.one_sub_mul_qInt]

/-- Over an integral domain `R`, if `p ≠ 0` is homogeneous of degree `d₁` and `p * q` is
homogeneous of degree `d₁ + d₂`, then `q` is homogeneous of degree `d₂`. -/
theorem isHomogeneous_of_mul_isHomogeneous {R : Type*} [CommRing R] [IsDomain R] {n d₁ d₂ : ℕ}
    {p q : MvPolynomial (Fin n) R} (hp0 : p ≠ 0) (hp : p.IsHomogeneous d₁)
    (hpq : (p * q).IsHomogeneous (d₁ + d₂)) : q.IsHomogeneous d₂ := by
  have hcomp_zero (m : ℕ) (hm : m ≠ d₂) : homogeneousComponent m q = 0 := by
    have hmul_hom : homogeneousComponent (d₁ + m) (p * q) = p * homogeneousComponent m q := by
      conv_lhs => rw [← sum_homogeneousComponent q, mul_sum]
      rw [map_sum]
      refine (Finset.sum_eq_single m (fun k _ hkm ↦ ?_) (fun hm' ↦ ?_)).trans ?_
      · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
          (hp.mul (homogeneousComponent_isHomogeneous k q))), ite_eq_right (by omega)]
      · simp [homogeneousComponent_eq_zero m q (by simpa using hm')]
      · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
          (hp.mul (homogeneousComponent_isHomogeneous m q))), ite_eq_left rfl]
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hpq),
      ite_eq_right (by omega)] at hmul_hom
    exact (mul_eq_zero.mp hmul_hom.symm).resolve_left hp0
  intro u hu
  rw [show (Finsupp.weight (1 : Fin n → ℕ)) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  by_contra hne
  have h0 := congrArg (fun f : MvPolynomial (Fin n) R ↦ f.coeff u) (hcomp_zero u.degree hne)
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, zero_apply] at h0
  exact hu h0

/-- **Single-block Hall–Littlewood symmetrizer identity** (Macdonald Ch. III, (1.4)):
`∑_{σ ∈ S_n} sgn(σ) σ(∏_{i < j} (x_i - t x_j)) = [n]_t! · ∏_{i < j} (x_i - x_j)`. -/
theorem skewSymmetrize_hlKernel {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    skewSymmetrize (hlKernel n t) =
      C (QAnalogue.qFactorial t n) * alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
  suffices huniv : skewSymmetrize (hlKernel n (Polynomial.X : ℤ[X])) =
      C (QAnalogue.polyQFactorial ℤ n) *
        alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) by
    let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) t
    have hmap := congrArg (MvPolynomial.map φ) huniv
    have hφX : φ Polynomial.X = t := by simp [φ]
    rw [map_skewSymmetrize, map_hlKernel, map_mul, map_C, hφX, QAnalogue.polyQFactorial_def,
      QAnalogue.map_qFactorial, hφX, alternant_staircase_eq_prod, map_prod] at hmap
    refine hmap.trans (congrArg (C (QAnalogue.qFactorial t n) * ·) ?_)
    rw [alternant_staircase_eq_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_prod]; simp
  obtain ⟨q, hq⟩ := alternant_staircase_dvd_skewSymmetrize (hlKernel n (Polynomial.X : ℤ[X]))
  have hq_hom : q.IsHomogeneous 0 :=
    isHomogeneous_of_mul_isHomogeneous (alternant_ne_zero_of_injective (injective_staircase n))
      (by rw [alternant_staircase_eq_prod]
          simpa [hlKernel_def] using isHomogeneous_hlKernel (R := ℤ[X]) n 1)
      (by rw [← hq, add_zero]
          exact isHomogeneous_skewSymmetrize (isHomogeneous_hlKernel n _))
  have hq_const : q = C (q.coeff 0) := MvPolynomial.ext _ _ fun d ↦ by
    by_cases hd : d = 0
    · subst hd; simp
    · rw [coeff_C, ite_eq_right hd]
      by_contra hne
      have h0 : ∑ j : Fin n, d j = 0 := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hq_hom hne
      apply hd; ext i; rw [FunLike.coe_zero, Pi.zero_apply]
      have := Finset.single_le_sum (f := fun j : Fin n ↦ d j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      omega
  rw [hq_const, mul_comm] at hq
  have heval := congrArg (eval (fun r : Fin n ↦ (Polynomial.X : ℤ[X]) ^ (r : ℕ))) hq
  have hlhs_eval : eval (fun r : Fin n ↦ (Polynomial.X : ℤ[X]) ^ (r : ℕ))
      (skewSymmetrize (hlKernel n (Polynomial.X : ℤ[X]))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        ((Polynomial.X : ℤ[X]) ^ (i : ℕ) - Polynomial.X ^ ((j : ℕ) + 1)) := by
    rw [skewSymmetrize_def, map_sum]
    refine (Finset.sum_eq_single (1 : Perm (Fin n)) (fun σ _ hσ ↦ ?_)
      (fun h ↦ absurd (mem_univ _) h)).trans ?_
    · rw [Units.smul_def, zsmul_eq_mul, map_mul, eval_rename, hlKernel_def, map_prod]
      simp_rw [map_prod]
      suffices h0 : ∏ i : Fin n, ∏ j ∈ Ioi i,
          eval ((fun r : Fin n ↦ (Polynomial.X : ℤ[X]) ^ (r : ℕ)) ∘ ⇑σ)
            (X i - C Polynomial.X * X j) = 0 by rw [h0, mul_zero]
      have hex : ∃ i j : Fin n, i < j ∧ (σ i : ℕ) = (σ j : ℕ) + 1 := by
        rcases n with _ | m
        · exact absurd (Subsingleton.elim σ 1) hσ
        · by_contra hno; push Not at hno
          have hmono : StrictMono σ.symm := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
            by_contra hle
            exact hno _ _ (lt_of_le_of_ne (not_lt.mp hle) fun h ↦
              (Fin.castSucc_lt_succ (i := k)).ne (σ.symm.injective h.symm)) (by simp)
          have hge : ∀ k : Fin (m + 1), (k : ℕ) ≤ (σ.symm k : ℕ) := fun k ↦ hmono.id_le k
          have hid : σ.symm = 1 := Perm.ext fun i ↦ Fin.ext <| le_antisymm (by
            by_contra hgt
            have hsum : ∑ j : Fin (m + 1), (σ.symm j : ℕ) = ∑ j : Fin (m + 1), (j : ℕ) :=
              Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
            have := Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨i, mem_univ i, not_le.mp hgt⟩
            omega) (hge i)
          exact hσ (Perm.ext fun i ↦ by simpa [hid] using σ.apply_symm_apply i)
      obtain ⟨i, j, hij, hval⟩ := hex
      exact Finset.prod_eq_zero (mem_univ i)
        (Finset.prod_eq_zero (mem_Ioi.mpr hij) (by simp [hval, pow_succ']))
    · simp only [map_one, one_smul, Perm.coe_one, hlKernel_def, map_prod, map_sub, map_mul,
        rename_id_apply, eval_X, eval_C]
      exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [pow_succ']
  rw [hlhs_eval, map_mul, eval_C, alternant_staircase_eq_prod, map_prod,
    show (∏ x : Fin n, eval (fun r : Fin n ↦ (Polynomial.X : ℤ[X]) ^ (r : ℕ))
        (∏ j ∈ Ioi x, (X x - X j))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((Polynomial.X : ℤ[X]) ^ (i : ℕ) - Polynomial.X ^ (j : ℕ)) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [map_prod]; simp,
    prod_pow_sub_pow_succ_eq_qFactorial_mul] at heval
  have hprod_ne : ∏ i : Fin n, ∏ j ∈ Ioi i,
      ((Polynomial.X : ℤ[X]) ^ (i : ℕ) - Polynomial.X ^ (j : ℕ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ by
      have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (i : ℕ)) h0
      simp [Polynomial.coeff_X_pow, (Fin.lt_def.mp (mem_Ioi.mp hj)).ne] at hcoeff
  rw [hq, mul_right_cancel₀ hprod_ne heval.symm, ← QAnalogue.polyQFactorial_def]

end HLKernel

/-! ### Part multiplicities, block-stabilizer factorization, and Hall–Littlewood $P_\mu$ -/

section HallLittlewoodDef

/-- The multiplicity `m_k(μ, n)` of part size `k` among the first `n` rows of `μ`. -/
def hlPartMult (n : ℕ) (μ : YoungDiagram) (k : ℕ) : ℕ :=
  (univ.filter fun i : Fin n ↦ μ.rowLen i = k).card

/-- Definitional unfolding of `TauCeti.hlPartMult`. -/
theorem hlPartMult_def (n : ℕ) (μ : YoungDiagram) (k : ℕ) :
    hlPartMult n μ k = (univ.filter fun i : Fin n ↦ μ.rowLen i = k).card := (rfl)

/-- The multiplicity $t$-factorial $v_\mu(n; t) = \prod_{k \ge 0} [m_k(\mu, n)]_t!$. -/
def hlMultiplicity (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) : R :=
  ∏ k ∈ range (μ.rowLen 0 + 1), QAnalogue.qFactorial t (hlPartMult n μ k)

/-- Definitional unfolding of `TauCeti.hlMultiplicity`. -/
theorem hlMultiplicity_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    hlMultiplicity R n μ t =
      ∏ k ∈ range (μ.rowLen 0 + 1), QAnalogue.qFactorial t (hlPartMult n μ k) := (rfl)

/-- Ring homomorphisms commute with `hlMultiplicity`. -/
@[simp] theorem map_hlMultiplicity {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (μ : YoungDiagram) (t : R) :
    f (hlMultiplicity R n μ t) = hlMultiplicity S n μ (f t) := by
  simp only [hlMultiplicity_def, map_prod, QAnalogue.map_qFactorial]

/-- Extending the product range of `hlMultiplicity` beyond `μ.rowLen 0` does not change it. -/
theorem hlMultiplicity_eq_prod_range {R : Type*} [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R)
    {M : ℕ} (hM : μ.rowLen 0 < M) :
    hlMultiplicity R n μ t = ∏ k ∈ range M, QAnalogue.qFactorial t (hlPartMult n μ k) := by
  refine Finset.prod_subset (f := fun k ↦ QAnalogue.qFactorial t (hlPartMult n μ k))
    (Finset.range_mono (Nat.succ_le_of_lt hM)) fun k _ hk ↦ ?_
  have h0 : hlPartMult n μ k = 0 := by
    rw [hlPartMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ (lt_of_le_of_lt (μ.rowLen_anti 0 i (Nat.zero_le _))
      (by rw [mem_range] at hk; omega)).ne
  rw [h0, QAnalogue.qFactorial_zero]

/-- The universal multiplicity polynomial $v_\mu(n; t) \in \mathbb{Z}[t]$. -/
noncomputable def hlMultiplicityPoly (n : ℕ) (μ : YoungDiagram) : ℤ[X] :=
  hlMultiplicity ℤ[X] n μ Polynomial.X

theorem hlMultiplicityPoly_def (n : ℕ) (μ : YoungDiagram) :
    hlMultiplicityPoly n μ = hlMultiplicity ℤ[X] n μ Polynomial.X := (rfl)

theorem monic_hlMultiplicityPoly (n : ℕ) (μ : YoungDiagram) : (hlMultiplicityPoly n μ).Monic := by
  rw [hlMultiplicityPoly_def, hlMultiplicity_def]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ QAnalogue.monic_polyQFactorial ℤ _

theorem hlMultiplicityPoly_ne_zero (n : ℕ) (μ : YoungDiagram) : hlMultiplicityPoly n μ ≠ 0 :=
  (monic_hlMultiplicityPoly n μ).ne_zero

/-- At `t = 0`, `hlMultiplicity R n μ 0 = 1`. -/
@[simp] theorem hlMultiplicity_zero (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) :
    hlMultiplicity R n μ 0 = 1 :=
  Finset.prod_eq_one fun k _ ↦ by
    induction hlPartMult n μ k with
    | zero => simp
    | succ m ih =>
      rw [QAnalogue.qFactorial_succ, ih, one_mul, QAnalogue.qInt_succ', zero_mul, add_zero]

/-- Macdonald's unnormalized Hall–Littlewood symmetrizer $R_\mu(x_0, \dots, x_{n-1}; t)$. -/
noncomputable def hlSymmetrizer (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial (Fin n) R :=
  skewSymmetrize ((∏ i : Fin n, X i ^ μ.rowLen i) * hlKernel n t)

theorem hlSymmetrizer_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    hlSymmetrizer R n μ t =
      skewSymmetrize ((∏ i : Fin n, X i ^ μ.rowLen i) * hlKernel n t) := (rfl)

@[simp] theorem map_hlSymmetrizer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial.map f (hlSymmetrizer R n μ t) = hlSymmetrizer S n μ (f t) := by
  simp [hlSymmetrizer_def, map_skewSymmetrize, map_prod]

/-- The block-reduced kernel factor for an exponent vector `α : Fin n → ℕ`: cross-block pairs
carry `(X i - t X j)` while within-block pairs carry `(X i - X j)`. -/
noncomputable def hlBlockFactor {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ) (t : R) :
    MvPolynomial (Fin n) R :=
  (∏ i : Fin n, X i ^ α i) *
    (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j ≠ α i), (X i - C t * X j)) *
    (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j = α i), (X i - X j))

theorem hlBlockFactor_def {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ) (t : R) :
    hlBlockFactor α t =
      (∏ i : Fin n, X i ^ α i) *
        (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j ≠ α i), (X i - C t * X j)) *
        (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j = α i), (X i - X j)) := (rfl)

/-- Summing a signed permutation action over `Perm (Fin n)` factors over left cosets of a subgroup
`H` times a sum over `H`. -/
theorem skewSymmetrize_eq_sum_quotient {R : Type*} [CommRing R] {n : ℕ}
    (H : Subgroup (Perm (Fin n))) [Fintype (Perm (Fin n) ⧸ H)] [Fintype H]
    (p : MvPolynomial (Fin n) R) :
    skewSymmetrize p =
      ∑ q : Perm (Fin n) ⧸ H,
        Perm.sign q.out • rename q.out (∑ u : H, Perm.sign u.val • rename u.val p) := by
  let e : (Perm (Fin n) ⧸ H) × H ≃ Perm (Fin n) :=
    { toFun := fun ⟨q, u⟩ ↦ q.out * u.val
      invFun := fun σ ↦
        ⟨QuotientGroup.mk σ, ⟨(QuotientGroup.mk σ : Perm (Fin n) ⧸ H).out⁻¹ * σ,
          QuotientGroup.eq.mp (Quotient.out_eq _)⟩⟩
      left_inv := fun ⟨q, u⟩ ↦ by
        have hq : QuotientGroup.mk (q.out * u.val) = q :=
          (QuotientGroup.eq.mpr (by simp [mul_assoc,
            H.inv_mem u.property])).trans (Quotient.out_eq q)
        exact Prod.ext hq (Subtype.ext (by dsimp only; rw [hq, inv_mul_cancel_left]))
      right_inv := fun σ ↦ by simp }
  rw [skewSymmetrize_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [e, Equiv.coe_fn_mk, map_zsmul, Units.smul_def, rename_rename, Perm.sign_mul,
      Units.val_mul, ← mul_zsmul, Perm.coe_mul]

private def fiberEval {n M : ℕ} {α : Fin n → ℕ} (hM : ∀ i, α i < M)
    (f : ∀ k : Fin M, Perm {i : Fin n // α i = k}) (i : Fin n) : Fin n :=
  (f ⟨α i, hM i⟩ ⟨i, rfl⟩).val

private lemma fiberEval_eq {n M : ℕ} {α : Fin n → ℕ} (hM : ∀ i, α i < M)
    (f : ∀ k : Fin M, Perm {i : Fin n // α i = k}) (k : Fin M) (x : {i : Fin n // α i = k}) :
    fiberEval hM f x.val = (f k x).val := by
  rcases x with ⟨i, hi⟩; cases (Fin.ext hi : (⟨α i, hM i⟩ : Fin M) = k); rfl

private noncomputable def fiberSubgroupFinEquiv {n M : ℕ} (α : Fin n → ℕ) (hM : ∀ i, α i < M) :
    fiberSubgroup α ≃ ∀ k : Fin M, Perm {i : Fin n // α i = k} where
  toFun u k :=
    { toFun := fun i ↦ ⟨u.val i.val, (mem_fiberSubgroup.mp u.property i.val).trans i.property⟩
      invFun := fun i ↦ ⟨u.val⁻¹ i.val,
        (mem_fiberSubgroup.mp ((fiberSubgroup α).inv_mem u.property) i.val).trans i.property⟩
      left_inv := fun i ↦ Subtype.ext (u.val.symm_apply_apply i.val)
      right_inv := fun i ↦ Subtype.ext (u.val.apply_symm_apply i.val) }
  invFun f :=
    ⟨{ toFun := fiberEval hM f
       invFun := fiberEval hM (fun k ↦ (f k).symm)
       left_inv := fun i ↦ by
         change fiberEval hM (fun k ↦ (f k).symm) (f ⟨α i, hM i⟩ ⟨i, rfl⟩).val = i
         rw [fiberEval_eq]; simp
       right_inv := fun i ↦ by
         change fiberEval hM f ((f ⟨α i, hM i⟩).symm ⟨i, rfl⟩).val = i
         rw [fiberEval_eq]; simp },
     mem_fiberSubgroup.mpr fun i ↦ (f ⟨α i, hM i⟩ ⟨i, rfl⟩).property⟩
  left_inv _ := Subtype.ext (Perm.ext fun _ ↦ rfl)
  right_inv f := funext fun k ↦ Perm.ext fun x ↦ Subtype.ext (fiberEval_eq hM f k x)

private theorem sign_fiberSubgroupFinEquiv_symm {n M : ℕ} (α : Fin n → ℕ) (hM : ∀ i, α i < M)
    (f : ∀ k : Fin M, Perm {i : Fin n // α i = k}) :
    Perm.sign ((fiberSubgroupFinEquiv α hM).symm f).val = ∏ k : Fin M, Perm.sign (f k) := by
  classical
  have hprod : ((fiberSubgroupFinEquiv α hM).symm f).val =
      ((List.finRange M).map fun k ↦ Perm.ofSubtype (f k)).prod := Perm.ext fun i ↦ by
    have hlist : ∀ (L : List (Fin M)), L.Nodup →
        ((L.map fun k ↦ Perm.ofSubtype (f k)).prod) i =
          if ⟨α i, hM i⟩ ∈ L then (f ⟨α i, hM i⟩ ⟨i, rfl⟩).val else i := fun L ↦ by
      induction L with
      | nil => intro _; simp
      | cons a L ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, Perm.coe_mul, Function.comp_apply, ih hnd.2]
        by_cases hmem : ⟨α i, hM i⟩ ∈ L
        · rw [ite_eq_left hmem, ite_eq_left (List.mem_cons_of_mem a hmem)]
          exact Perm.ofSubtype_apply_of_not_mem (f a) fun h ↦ hnd.1 <| by
            rw [(f ⟨α i, hM i⟩ ⟨i, rfl⟩).property] at h; rwa [show a =
              ⟨α i, hM i⟩ from Fin.ext h.symm]
        · rw [ite_eq_right hmem]
          by_cases ha : ⟨α i, hM i⟩ = a
          · subst ha; rw [ite_eq_left List.mem_cons_self]
            exact Perm.ofSubtype_apply_of_mem (f ⟨α i, hM i⟩) rfl
          · rw [ite_eq_right (by simp [ha, hmem])]
            exact Perm.ofSubtype_apply_of_not_mem (f a) fun h ↦ ha (Fin.ext h)
    rw [hlist (List.finRange M) (List.nodup_finRange M), ite_eq_left (List.mem_finRange _)]; rfl
  rw [hprod, map_list_prod, List.map_map]
  simp only [Function.comp_def, Perm.sign_ofSubtype]
  rw [← Finset.prod_coe_sort (univ : Finset (Fin M))]
  simpa using (List.prod_toFinset _ (List.nodup_finRange M)).symm

private theorem prod_Ioi_orderIso {α β M : Type*} [Fintype α] [Fintype β] [LinearOrder α]
    [LinearOrder β] [LocallyFiniteOrderTop α] [LocallyFiniteOrderTop β] [CommMonoid M]
    (e : α ≃o β) (f : β → β → M) :
    (∏ i : α, ∏ j ∈ Ioi i, f (e i) (e j)) = ∏ i : β, ∏ j ∈ Ioi i, f i j :=
  Fintype.prod_equiv e.toEquiv _ _ fun i ↦
    Finset.prod_bij (fun j _ ↦ e j) (fun j hj ↦ mem_Ioi.mpr (e.strictMono (mem_Ioi.mp hj)))
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, mem_Ioi.mpr (by simpa using e.symm.strictMono (mem_Ioi.mp hj)),
        e.apply_symm_apply j⟩) (fun _ _ ↦ rfl)

/-- **Block-stabilizer factorization of Macdonald's symmetrizer**: for any antitone `α : Fin n → ℕ`
bounded by `M`, `skewSymmetrize ((∏ i, X i ^ α i) * hlKernel n t)` factors out
`∏_{k < M} [|{i | α i = k}|]_t!` times the coset sum of `hlBlockFactor α t`. -/
theorem skewSymmetrize_mul_hlKernel_eq_mul_sum_quotient {R : Type*} [CommRing R] {n M : ℕ}
    (α : Fin n → ℕ) (hα : Antitone α) (hM : ∀ i, α i < M) (t : R)
    [Fintype (Perm (Fin n) ⧸ fiberSubgroup α)] :
    skewSymmetrize ((∏ i : Fin n, X i ^ α i) * hlKernel n t) =
      C (∏ k ∈ range M, QAnalogue.qFactorial t (univ.filter fun i : Fin n ↦ α i = k).card) *
        ∑ q : Perm (Fin n) ⧸ fiberSubgroup α,
          Perm.sign q.out • rename q.out (hlBlockFactor α t) := by
  classical
  let _ : Fintype (fiberSubgroup α) := Fintype.ofFinite _
  rw [skewSymmetrize_eq_sum_quotient (fiberSubgroup α)]
  let Pmon : MvPolynomial (Fin n) R := ∏ i : Fin n, X i ^ α i
  let Pcross : MvPolynomial (Fin n) R :=
    ∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j ≠ α i), (X i - C t * X j)
  let Psame (s : R) : MvPolynomial (Fin n) R :=
    ∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j = α i), (X i - C s * X j)
  have hker : hlKernel n t = Pcross * Psame t := by
    rw [hlKernel_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      (Finset.prod_filter_mul_prod_filter_not (Ioi i) (fun j : Fin n ↦ α j ≠ α i) _).symm.trans
        (by simp)
  have hinv_mon (u : fiberSubgroup α) : rename u.val Pmon = Pmon := by
    rw [map_prod]
    exact Fintype.prod_equiv u.val _ _ fun i ↦ by
      rw [map_pow, rename_X, ← mem_fiberSubgroup.mp u.property i]
  have hinv_cross (u : fiberSubgroup α) : rename u.val Pcross = Pcross := by
    have hu_prop := mem_fiberSubgroup.mp u.property
    have hlt_iff : ∀ a b : Fin n, α b < α a → a < b ∧ α b ≠ α a := fun a b h ↦
      ⟨lt_of_not_ge fun hge ↦ not_le_of_gt h (hα hge), h.ne⟩
    rw [map_prod]
    refine Fintype.prod_equiv u.val _ _ fun i ↦ by
      rw [map_prod]
      refine Finset.prod_bij (fun j _ ↦ u.val j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ u.val.injective h)
        (fun j hj ↦ ?_) (fun _ _ ↦ by simp)
      · rw [mem_filter, mem_Ioi] at hj ⊢; refine hlt_iff _ _ ?_
        rw [show α (u.val j) = α j from hu_prop j, show α (u.val i) = α i from hu_prop i]
        exact lt_of_le_of_ne (hα hj.1.le) hj.2
      · rw [mem_filter, mem_Ioi] at hj; refine ⟨u.val.symm j, ?_, u.val.apply_symm_apply j⟩
        rw [mem_filter, mem_Ioi]; refine hlt_iff _ _ ?_
        have hu1 : α (u.val (u.val.symm j)) = α (u.val.symm j) := hu_prop _
        rw [u.val.apply_symm_apply] at hu1
        rw [← hu1, ← hu_prop i]; exact lt_of_le_of_ne (hα hj.1.le) hj.2
  have hsplit_fib (s : R) : Psame s =
      ∏ k : Fin M, ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i, (X i.val - C s * X j.val) := by
    have h1 (k : Fin M) : (∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i,
          (X i.val - C s * X j.val : MvPolynomial (Fin n) R)) =
        ∏ i ∈ univ.filter (fun i : Fin n ↦ α i = k),
          ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j = α i), (X i - C s * X j) := by
      rw [← Finset.prod_coe_sort (univ.filter fun i : Fin n ↦ α i = k)]
      exact Finset.prod_bij (fun i _ ↦ ⟨i.val, mem_filter.mpr ⟨mem_univ _, i.property⟩⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun i _ ↦ ⟨⟨i.val, (mem_filter.mp i.property).2⟩, mem_univ _, rfl⟩) fun i _ ↦
        Finset.prod_bij (fun j _ ↦ j.val)
          (fun j hj ↦ mem_filter.mpr ⟨mem_Ioi.mpr (show i < j from mem_Ioi.mp hj),
            j.property.trans i.property.symm⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (mem_filter.mp hj).2.trans i.property⟩,
            mem_Ioi.mpr (show i.val < j from mem_Ioi.mp (mem_filter.mp hj).1), rfl⟩) (fun _ _ ↦ rfl)
    simp_rw [h1]; dsimp only [Psame]
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin n ↦ (⟨α i, hM i⟩ : Fin M))
      (fun _ _ ↦ mem_univ _)]
    exact Finset.prod_congr rfl fun k _ ↦
      Finset.prod_congr (by ext i; simp [Fin.ext_iff]) fun _ _ ↦ rfl
  have hinner : ∑ u : fiberSubgroup α, Perm.sign u.val • rename u.val (Psame t) =
      C (∏ k ∈ range M, QAnalogue.qFactorial t (univ.filter fun i : Fin n ↦ α i = k).card) *
        Psame 1 := by
    rw [hsplit_fib t, ← Equiv.sum_comp (fiberSubgroupFinEquiv α hM).symm]
    have hterm (f : ∀ k : Fin M, Perm {i : Fin n // α i = k}) :
        Perm.sign ((fiberSubgroupFinEquiv α hM).symm f).val •
          rename ((fiberSubgroupFinEquiv α hM).symm f).val
            (∏ k : Fin M, ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i, (X i.val - C t * X j.val)) =
        ∏ k : Fin M, Perm.sign (f k) •
          ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i,
            (X (f k i).val - C t * X (f k j).val : MvPolynomial (Fin n) R) := by
      rw [sign_fiberSubgroupFinEquiv_symm, map_prod, Units.smul_def, zsmul_eq_mul,
        ← map_intCast (C : R →+* MvPolynomial (Fin n) R), Units.coe_prod,
        Int.cast_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial (Fin n) R), map_prod]
      exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
        rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
          simp [show ((fiberSubgroupFinEquiv α hM).symm f).val i.val =
            (f k i).val from fiberEval_eq hM f k i,
            show ((fiberSubgroupFinEquiv α hM).symm f).val j.val =
              (f k j).val from fiberEval_eq hM f k j])
    simp_rw [hterm]
    have hps := (Finset.prod_univ_sum
      (t := fun k : Fin M ↦ (univ : Finset (Perm {i : Fin n // α i = k})))
      (f := fun k g ↦ Perm.sign g • ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i,
        (X (g i).val - C t * X (g j).val : MvPolynomial (Fin n) R))).symm
    rw [Fintype.piFinset_univ] at hps; rw [hps]
    have hblock (k : Fin M) :
        (∑ g : Perm {i : Fin n // α i = k}, Perm.sign g •
          ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i,
            (X (g i).val - C t * X (g j).val : MvPolynomial (Fin n) R)) =
        C (QAnalogue.qFactorial t (univ.filter fun i : Fin n ↦ α i = k).card) *
          ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i, (X i.val - X j.val) := by
      let m := (univ.filter fun i : Fin n ↦ α i = k).card
      let e : Fin m ≃o {i : Fin n // α i = k} :=
        Fintype.orderIsoFinOfCardEq (α := {i : Fin n // α i = k}) (Fintype.card_subtype _)
      have hker_m :=
        congrArg (rename (fun r : Fin m ↦ (e r).val)) (skewSymmetrize_hlKernel m t)
      rw [map_mul, rename_C, alternant_staircase_eq_prod, map_prod,
        show (∏ i : Fin m, rename (fun r : Fin m ↦ (e r).val)
            (∏ j ∈ Ioi i, (X i - X j : MvPolynomial (Fin m) R))) =
          ∏ i : {i : Fin n // α i = k}, ∏ j ∈ Ioi i, (X i.val - X j.val) by
          simpa [map_prod] using
            prod_Ioi_orderIso e (fun i j ↦ (X i.val - X j.val : MvPolynomial (Fin n) R))] at hker_m
      rw [← hker_m, skewSymmetrize_def, map_sum]
      refine Fintype.sum_equiv (Equiv.permCongr e.toEquiv).symm _ _ fun g ↦ ?_
      rw [show Perm.sign ((Equiv.permCongr e.toEquiv).symm g) = Perm.sign g by
        simp [Perm.sign_permCongr], Units.smul_def, Units.smul_def, map_zsmul]
      congr 1; rw [rename_rename, hlKernel_def, map_prod]
      simpa [map_prod, Equiv.permCongr_apply] using (prod_Ioi_orderIso e
        (fun i j ↦ (X (g i).val - C t * X (g j).val : MvPolynomial (Fin n) R))).symm
    simp_rw [hblock, Finset.prod_mul_distrib, ← map_prod]
    rw [Fin.prod_univ_eq_prod_range
      (fun k ↦ QAnalogue.qFactorial t (univ.filter fun i : Fin n ↦ α i = k).card) M]
    congr 1; simpa only [map_one, one_mul] using (hsplit_fib 1).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : ∑ u : fiberSubgroup α, Perm.sign u.val • rename u.val (Pmon * hlKernel n t) =
      C (∏ k ∈ range M, QAnalogue.qFactorial t (univ.filter fun i : Fin n ↦ α i = k).card) *
        hlBlockFactor α t := by
    rw [hker]
    have hmul (u : fiberSubgroup α) :
        Perm.sign u.val • rename u.val (Pmon * (Pcross * Psame t)) =
          (Pmon * Pcross) * (Perm.sign u.val • rename u.val (Psame t)) := by
      rw [map_mul, map_mul, hinv_mon u, hinv_cross u, ← mul_assoc, mul_smul_comm]
    simp_rw [hmul, ← Finset.mul_sum, hinner, show hlBlockFactor α t = Pmon * Pcross * Psame 1 by
      simp [hlBlockFactor, Pmon, Pcross, Psame]]; ring
  rw [h1, map_mul, rename_C, mul_smul_comm]

/-- Over `ℤ[t]`, `C (hlMultiplicityPoly n μ) * a_δ` divides
`hlSymmetrizer ℤ[X] n μ Polynomial.X`. -/
theorem hlMultiplicityPoly_mul_alternant_dvd_hlSymmetrizer (n : ℕ) (μ : YoungDiagram) :
    C (hlMultiplicityPoly n μ) * alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) ∣
      hlSymmetrizer ℤ[X] n μ Polynomial.X := by
  let _ : Fintype (Perm (Fin n) ⧸ fiberSubgroup (fun i : Fin n ↦ μ.rowLen i)) := Fintype.ofFinite _
  have hfact := skewSymmetrize_mul_hlKernel_eq_mul_sum_quotient (R := ℤ[X])
    (fun i : Fin n ↦ μ.rowLen i) (fun _ _ h ↦ μ.rowLen_anti _ _ h)
    (fun i ↦ Nat.lt_succ_of_le (μ.rowLen_anti 0 i (Nat.zero_le _))) Polynomial.X
  rw [hlSymmetrizer_def, hfact]
  refine mul_dvd_mul_left (C (hlMultiplicityPoly n μ)) ?_
  have hrev : alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      Perm.sign (Fin.revPerm (n := n)) •
        ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ[X]) := by
    rw [← alternant_fin_val_eq_vandermonde, ← alternant_rev_fin_val_eq_sign_smul]
    congr 1; funext j; simp [Fin.val_rev]; omega
  rw [hrev]
  suffices hdvd : (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ[X])) ∣
      ∑ q : Perm (Fin n) ⧸ fiberSubgroup (fun i : Fin n ↦ μ.rowLen i),
        Perm.sign q.out •
          rename q.out (hlBlockFactor (fun i : Fin n ↦ μ.rowLen i) Polynomial.X) by
    obtain ⟨u, hu⟩ := hdvd
    refine ⟨Perm.sign (Fin.revPerm (n := n)) • u, ?_⟩
    rw [hu, Units.smul_def, Units.smul_def, smul_mul_assoc, mul_smul_comm, ← mul_zsmul]
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := n))) with hs | hs <;> simp [hs]
  refine MvPolynomial.vandermonde_dvd_of_forall_dvd fun i j hij ↦ ?_
  rw [MvPolynomial.X_sub_X_dvd_iff]
  have h0 : rename (Function.update id j i) (hlSymmetrizer ℤ[X] n μ Polynomial.X) = 0 := by
    rw [hlSymmetrizer_def, MvPolynomial.rename_eq_aeval]
    exact aeval_skewSymmetrize_eq_zero_of_eq _ _ hij.ne (by simp [Function.update_of_ne hij.ne])
  rw [hlSymmetrizer_def, hfact, map_mul, rename_C] at h0
  exact (mul_eq_zero.mp h0).resolve_left fun hc ↦
    hlMultiplicityPoly_ne_zero n μ (MvPolynomial.C_eq_zero.mp hc)

/-- The universal Hall–Littlewood polynomial $P_\mu(x_0, \dots, x_{n-1}; t) \in \mathbb{Z}[t][x]$,
equal to `0` when $\ell(\mu) > n$. -/
noncomputable def hallLittlewoodPPoly (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℤ[X] :=
  if μ.colLen 0 ≤ n then Classical.choose (hlMultiplicityPoly_mul_alternant_dvd_hlSymmetrizer n μ)
  else 0

/-- Defining universal divisibility identity: for `μ.colLen 0 ≤ n`,
`v_μ(n; t) · a_δ(x) · P_μ(x; t) = R_μ(x; t)` in `ℤ[t][x_0, ..., x_{n-1}]`. -/
theorem hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    C (hlMultiplicityPoly n μ) * alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) *
        hallLittlewoodPPoly n μ =
      hlSymmetrizer ℤ[X] n μ Polynomial.X := by
  rw [hallLittlewoodPPoly, ite_eq_left hμ]
  exact (Classical.choose_spec (hlMultiplicityPoly_mul_alternant_dvd_hlSymmetrizer n μ)).symm

/-- **The Hall–Littlewood polynomial** $P_\mu(x_0, \dots, x_{n-1}; t)$ over any commutative ring
`R` and parameter `t : R`, obtained by universal base change from `hallLittlewoodPPoly`. -/
noncomputable def hallLittlewoodP (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t) (hallLittlewoodPPoly n μ)

/-- Definitional expansion of `TauCeti.hallLittlewoodP`. -/
theorem hallLittlewoodP_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    hallLittlewoodP R n μ t =
      MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)
        (hallLittlewoodPPoly n μ) := (rfl)

/-- If `μ` has more than `n` rows, then `P_μ(x_0, ..., x_{n-1}; t) = 0`. -/
theorem hallLittlewoodP_eq_zero_of_lt_colLen (R : Type*) [CommRing R] {n : ℕ} {μ : YoungDiagram}
    (h : n < μ.colLen 0) (t : R) : hallLittlewoodP R n μ t = 0 := by
  rw [hallLittlewoodP_def, hallLittlewoodPPoly, ite_eq_right (not_le.mpr h), map_zero]

/-- Ring homomorphisms commute with `hallLittlewoodP`. -/
@[simp] theorem map_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial.map f (hallLittlewoodP R n μ t) = hallLittlewoodP S n μ (f t) := by
  rw [hallLittlewoodP_def, hallLittlewoodP_def, MvPolynomial.map_map]
  refine congrArg (fun g : ℤ[X] →+* S ↦ MvPolynomial.map g (hallLittlewoodPPoly n μ))
    (Polynomial.ringHom_ext (fun z : ℤ ↦ by
      change f (Polynomial.eval₂ (Int.castRingHom R) t (Polynomial.C z)) =
        Polynomial.eval₂ (Int.castRingHom S) (f t) (Polynomial.C z)
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C, eq_intCast, eq_intCast, map_intCast]) (by
      change f (Polynomial.eval₂ (Int.castRingHom R) t Polynomial.X) =
        Polynomial.eval₂ (Int.castRingHom S) (f t) Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X]))

/-- At `R = ℤ[X]` and `t = Polynomial.X`, `hallLittlewoodP` recovers `hallLittlewoodPPoly`. -/
@[simp] theorem hallLittlewoodP_polyX (n : ℕ) (μ : YoungDiagram) :
    hallLittlewoodP ℤ[X] n μ Polynomial.X = hallLittlewoodPPoly n μ := by
  rw [hallLittlewoodP_def, show Polynomial.eval₂RingHom (Int.castRingHom ℤ[X]) Polynomial.X =
      RingHom.id ℤ[X] from Polynomial.ringHom_ext (fun z ↦ by
        change Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X (Polynomial.C z) = _
        rw [Polynomial.eval₂_C]; exact eq_intCast _ z) (Polynomial.eval₂_X _ _),
    MvPolynomial.map_id]

/-- **Division-free defining equation for `hallLittlewoodP`** over any commutative ring `R`:
for `μ.colLen 0 ≤ n`, `v_μ(n; t) · a_δ(x) · P_μ(x; t) = R_μ(x; t)`. -/
theorem hlMultiplicity_mul_alternant_mul_hallLittlewoodP (R : Type*) [CommRing R] {n : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (t : R) :
    C (hlMultiplicity R n μ t) * alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) *
        hallLittlewoodP R n μ t = hlSymmetrizer R n μ t := by
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have h := congrArg (MvPolynomial.map φ)
    (hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly hμ)
  rw [map_mul, map_mul, map_C, map_hlSymmetrizer, hlMultiplicityPoly_def, map_hlMultiplicity,
    show MvPolynomial.map φ (alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ))) =
      alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) by
      rw [alternant_staircase_eq_prod, alternant_staircase_eq_prod, map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_prod]; simp] at h
  simpa [φ, hallLittlewoodP_def] using h

private theorem hlMultiplicityPoly_mul_alternant_ne_zero (n : ℕ) (μ : YoungDiagram) :
    C (hlMultiplicityPoly n μ) * alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) ≠ 0 :=
  mul_ne_zero (fun hc ↦ hlMultiplicityPoly_ne_zero n μ (MvPolynomial.C_eq_zero.mp hc))
    (alternant_ne_zero_of_injective (injective_staircase n))

/-- **Hall–Littlewood polynomials are symmetric.** -/
theorem isSymmetric_hallLittlewoodP (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (hallLittlewoodP R n μ t).IsSymmetric := by
  suffices huniv : (hallLittlewoodPPoly n μ).IsSymmetric by
    intro σ; rw [hallLittlewoodP_def, ← map_rename, huniv σ]
  intro σ; by_cases hμ : μ.colLen 0 ≤ n
  · have h := congrArg (rename σ) (hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly hμ)
    rw [map_mul, map_mul, rename_C, rename_alternant, hlSymmetrizer_def, rename_skewSymmetrize,
      ← hlSymmetrizer_def, ← hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly hμ,
      Units.smul_def, Units.smul_def] at h
    have hmul := congrArg (fun x ↦ (Perm.sign σ : ℤ) • x)
      (by simpa only [smul_mul_assoc, mul_smul_comm] using h)
    rw [← mul_zsmul, ← mul_zsmul, show (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 by
      rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs],
      one_zsmul, one_zsmul] at hmul
    exact mul_left_cancel₀ (hlMultiplicityPoly_mul_alternant_ne_zero n μ) hmul
  · rw [hallLittlewoodPPoly, ite_eq_right hμ, map_zero]

/-- **Hall–Littlewood polynomials are homogeneous of degree `μ.card`.** -/
theorem isHomogeneous_hallLittlewoodP (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (hallLittlewoodP R n μ t).IsHomogeneous μ.card := by
  suffices huniv : (hallLittlewoodPPoly n μ).IsHomogeneous μ.card by
    rw [hallLittlewoodP_def]; exact huniv.map _
  by_cases hμ : μ.colLen 0 ≤ n
  · refine isHomogeneous_of_mul_isHomogeneous (hlMultiplicityPoly_mul_alternant_ne_zero n μ)
      (by rw [alternant_staircase_eq_prod]
          exact IsHomogeneous.C_mul
            (by simpa [hlKernel_def] using isHomogeneous_hlKernel (R := ℤ[X]) n 1) _) ?_
    rw [hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly hμ, hlSymmetrizer_def, add_comm]
    refine isHomogeneous_skewSymmetrize (IsHomogeneous.mul ?_ (isHomogeneous_hlKernel n _))
    rw [YoungDiagram.card_eq_sum_range_rowLen μ hμ, ← Fin.sum_univ_eq_sum_range]
    exact IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i (μ.rowLen i)
  · rw [hallLittlewoodPPoly, ite_eq_right hμ]; exact isHomogeneous_zero _ _ _

end HallLittlewoodDef
end TauCeti
