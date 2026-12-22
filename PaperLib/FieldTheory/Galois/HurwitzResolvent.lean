/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Splitting Field Symmetric Polynomials, Partial Derivative Chain Rule, and Hurwitz Resolvent Tools

This module provides foundational algebraic and Galois-theoretic tools used in constructive
resolvent and Galois group computations over characteristic-zero fields, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integer-lattice nonvanishing (`MvPolynomial.exists_nat_aeval_ne_zero`)**: over a field of
   characteristic zero, every nonzero multivariate polynomial in $n$ variables takes a nonzero
   value at some tuple of natural numbers $a \in \mathbb{N}^n$.
2. **Subfield membership of elementary symmetric polynomials
   (`Polynomial.esymm_mem_subfield_of_prod_eq_map`)**: if $\prod_{i=0}^{n-1} (X - x_i)$ has
   coefficients in a subfield $R \subseteq L$, then every elementary symmetric polynomial
   $e_k(x_0, \dots, x_{n-1})$ belongs to $R$.
3. **Multivariate partial derivative chain rule (`Polynomial.pderiv_eval_chain`)**: for a
   univariate polynomial $P(T) \in R[X_i][T]$ and $g \in R[X_i]$,
   $\partial_{X_k}(P(g)) = P'(g)\,\partial_{X_k} g + \sum_{j=0}^{\deg P} (\partial_{X_k} c_j)\,g^j$.
4. **Root factorization, separability, and Galois descent for splitting fields with distinct
   roots**: if $f \in K[X]$ has $\deg f = n$ and $n$ distinct roots $x_0, \dots, x_{n-1} \in L$,
   then $f$ factors over $L$ as $\mathrm{lc}(f)\prod_i (X - x_i)$ and is separable; when $L$ is a
   splitting field of $f$ over $K$ in characteristic zero, $K(x_0, \dots, x_{n-1}) = L$ and the
   monic root product $\prod_i (X - x_i)$ descends to $K[X]$.

## Main results

* `MvPolynomial.exists_nat_aeval_ne_zero`: nonvanishing of nonzero multivariate polynomials on
  $\mathbb{N}^n$ in characteristic zero.
* `Polynomial.esymm_mem_subfield_of_prod_eq_map`: Vieta descent of elementary symmetric polynomials
  into a subfield.
* `Polynomial.pderiv_eval_chain`: partial derivative chain rule for univariate polynomials over
  multivariate polynomial rings.
* `Polynomial.map_eq_prod_of_distinct_roots_natDegree_eq`: complete linear factorization over an
  extension from $n$ distinct roots when $\deg f = n$.
* `Polynomial.separable_of_distinct_roots_natDegree_eq`: separability from $n$ distinct roots when
  $\deg f = n$.
* `Polynomial.adjoin_range_eq_top_of_isSplittingField_distinct`: generation of a splitting field
  by an indexed family of distinct roots.
* `Polynomial.prod_X_sub_C_mem_subfield_of_distinct_roots`: Galois invariance and descent of the
  monic linear product over the roots in characteristic zero.
* `Polynomial.exists_distinct_roots_splittingField_witness`: concrete realization over $\mathbb{Q}$
  using the splitting field of $X^2 - 2$.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`, ISBN 978-0-387-95385-4.
* J.-P. Serre, *Topics in Galois Theory*, 2nd ed., Research Notes in Mathematics, A K Peters,
  Wellesley, MA, 2008, ISBN 978-1-56881-412-4, `MR2363329`, `Zbl 1128.12001`.
* N. Bourbaki, *Algebra. II. Chapters 4--7*, Springer-Verlag, Berlin, 1990, ISBN 3-540-19375-8,
  `MR1080964`.
* Math Dicker, *Adolf Hurwitz and the Fundamental Theorem of Galois Theorie: The Königsberg
  Lectures of 1890-1891*, arXiv:2604.16122 (2026) (source licensed under CC BY 4.0).

## Tags

Galois theory, splitting field, elementary symmetric polynomials, Vieta's formulas,
partial derivatives
-/

public section

namespace MvPolynomial

/-- Over a field `L` of characteristic zero, every nonzero multivariate polynomial
`P : MvPolynomial (Fin n) L` takes a nonzero value at some tuple `a : Fin n → ℕ` of natural
numbers. -/
theorem exists_nat_aeval_ne_zero {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (P : MvPolynomial (Fin n) L) (hP : P ≠ 0) :
    ∃ a : Fin n → ℕ, MvPolynomial.eval (fun k ↦ (a k : L)) P ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have hC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.eq_C_of_isEmpty P
    rw [hC, MvPolynomial.eval_C]
    exact fun h0 ↦ hP (hC.trans (by simp [h0]))
  | succ n ih =>
    -- Step 1: View `P` in `L[X₁, ..., Xₙ][X₀]` and pick a nonzero coefficient `Q.coeff k`.
    let e := MvPolynomial.finSuccEquiv L n
    let Q : Polynomial (MvPolynomial (Fin n) L) := e P
    have hQ : Q ≠ 0 := fun h0 ↦ hP (e.injective (h0.trans (map_zero e).symm))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ (AddMonoidAlgebra.ext (Finsupp.ext hall))
    -- Step 2: Apply the induction hypothesis to `Q.coeff k` and avoid roots of the specialized `q`.
    obtain ⟨a', ha'⟩ := ih (Q.coeff k) hk
    let ev' : MvPolynomial (Fin n) L →+* L := MvPolynomial.eval (fun i ↦ (a' i : L))
    let q : Polynomial L := Q.map ev'
    have hq : q ≠ 0 := fun h0 ↦ ha' (by
      have hck : q.coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
      rwa [Polynomial.coeff_map] at hck)
    have hex₀ : ∃ a₀ : ℕ, q.eval (a₀ : L) ≠ 0 := by
      classical
      by_contra hall₀
      push Not at hall₀
      have hmem : ∀ a₀ : ℕ, (a₀ : L) ∈ q.roots.toFinset := fun a₀ ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (hall₀ a₀))
      have hinj : Function.Injective (fun a₀ : ℕ ↦ (⟨(a₀ : L), hmem a₀⟩ :
          {x : L // x ∈ q.roots.toFinset})) := fun m₁ m₂ hm ↦
        Nat.cast_injective (congrArg Subtype.val hm)
      have instFinNat : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    -- Step 3: Assemble `a = Fin.cons a₀ a'` and match `MvPolynomial.eval a P = q.eval (a₀ : L)`.
    obtain ⟨a₀, ha₀⟩ := hex₀
    let a : Fin (n + 1) → ℕ := Fin.cons a₀ a'
    refine ⟨a, ?_⟩
    let lhsHom : MvPolynomial (Fin (n + 1)) L →+* L :=
      MvPolynomial.eval (fun i ↦ (a i : L))
    let rhsHom : MvPolynomial (Fin (n + 1)) L →+* L :=
      (Polynomial.evalRingHom (a₀ : L)).comp ((Polynomial.mapRingHom ev').comp e.toRingHom)
    have hhom_eq : lhsHom = rhsHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc : e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
          e.commutes c
        simp [lhsHom, rhsHom, hc, ev']
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [lhsHom, rhsHom, a, e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [lhsHom, rhsHom, a, e, ev', MvPolynomial.finSuccEquiv_X_succ]
    have heval : lhsHom P = q.eval (a₀ : L) := by
      rw [hhom_eq]
      rfl
    exact heval ▸ ha₀

end MvPolynomial

namespace Polynomial

/-- If the monic polynomial `∏ i : Fin n, (X - C (x i))` over a field `L` is the image of a
polynomial `g` over a subfield `R : Subfield L`, then every elementary symmetric polynomial
`MvPolynomial.esymm (Fin n) L k` evaluated at `x` lies in `R`. -/
theorem esymm_mem_subfield_of_prod_eq_map {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    {x : Fin n → L} {g : Polynomial ↥R}
    (hg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) = g.map R.subtype) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R := by
  let s : Multiset L := Finset.univ.val.map x
  have hcard : Multiset.card s = n := by
    simp [s]
  have heval : MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) = s.esymm k :=
    MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) L k x
  rw [heval]
  by_cases hk : k ≤ n
  · have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) =
        (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
    have hcoeff := Multiset.prod_X_sub_C_coeff s (k := n - k) (by omega)
    rw [hcard, Nat.sub_sub_self hk] at hcoeff
    have hcoeff_eq : ((-1 : L) ^ k) * s.esymm k = R.subtype (g.coeff (n - k)) := by
      rw [← hcoeff, ← hprod, hg, Polynomial.coeff_map]
    have hsign : (-1 : L) ^ k * ((-1 : L) ^ k * s.esymm k) = s.esymm k := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← hsign, hcoeff_eq]
    exact R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) k) (g.coeff (n - k)).property
  · have hzero : s.esymm k = 0 := by
      rw [Multiset.esymm]
      refine Multiset.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨t, ht, _⟩ := Multiset.mem_map.mp hr
      obtain ⟨ht_sub, ht_card⟩ := Multiset.mem_powersetCard.mp ht
      have hle : Multiset.card t ≤ Multiset.card s := Multiset.card_le_card ht_sub
      omega
    rw [hzero]
    exact R.zero_mem

/-- Chain rule for the multivariate partial derivative `MvPolynomial.pderiv k` applied to the
evaluation `P.eval g` of a univariate polynomial `P : Polynomial (MvPolynomial σ A)` at
`g : MvPolynomial σ A`. -/
theorem pderiv_eval_chain {σ A : Type*} [CommRing A] (k : σ)
    (P : Polynomial (MvPolynomial σ A)) (g : MvPolynomial σ A) :
    MvPolynomial.pderiv k (P.eval g) =
      P.derivative.eval g * MvPolynomial.pderiv k g +
        ∑ j ∈ Finset.range (P.natDegree + 1), MvPolynomial.pderiv k (P.coeff j) * g ^ j := by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.pderiv k (P.coeff j * g ^ j) =
        (P.coeff j * (j : MvPolynomial σ A) * g ^ (j - 1)) * MvPolynomial.pderiv k g +
          MvPolynomial.pderiv k (P.coeff j) * g ^ j := by
    intro j _
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, add_comm]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  congr 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_derivative_le P))]
  cases hd : P.natDegree with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      zero_tsub, pow_zero, mul_one, Nat.succ_eq_add_one, Polynomial.coeff_derivative]
    have hlt : P.natDegree < 1 := by omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
  | succ m =>
    rw [Finset.sum_range_succ']
    simp [Polynomial.coeff_derivative]

/-- If `f : Polynomial K` has `f.natDegree = n` and admits `n` pairwise distinct roots
`x : Fin n → L` in a field extension `L / K`, then `f.map (algebraMap K L)` factors completely
as `C (algebraMap K L f.leadingCoeff) * ∏ i : Fin n, (X - C (x i))`. -/
theorem map_eq_prod_of_distinct_roots_natDegree_eq {n : ℕ} {K L : Type*} [Field K] [Field L]
    [Algebra K L] (f : Polynomial K) (hf_deg : f.natDegree = n) {x : Fin n → L}
    (hx_inj : Function.Injective x) (hx_root : ∀ i, Polynomial.aeval (x i) f = 0) :
    f.map (algebraMap K L) =
      Polynomial.C (algebraMap K L f.leadingCoeff) *
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := by
  by_cases hf0 : f = 0
  · subst hf0
    simp
  · let F : Polynomial L := f.map (algebraMap K L)
    let G : Polynomial L := ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))
    have hF_ne : F ≠ 0 := Polynomial.map_ne_zero hf0
    have hF_deg : F.natDegree = n := by
      rw [Polynomial.natDegree_map, hf_deg]
    have hF_lc : F.leadingCoeff = algebraMap K L f.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective (RingHom.injective _) f
    have hG_monic : G.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (x i)
    have hG_ne : G ≠ 0 := hG_monic.ne_zero
    have hG_deg : G.natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (x i)]
      simp
    have hdvd : G ∣ F := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 (x i - x j) (sub_ne_zero.mpr (hx_inj.ne hij)))
      · intro i _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map,
          ← Polynomial.aeval_def]
        exact hx_root i
    obtain ⟨Q, hFQ⟩ := hdvd
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_ne (by simp [hFQ, h0])
    have hQ_deg : Q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hFQ
      rw [hF_deg, Polynomial.natDegree_mul hG_ne hQ_ne, hG_deg] at hdeg
      omega
    have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
    have hlc_eq : F.leadingCoeff = Q.coeff 0 := by
      have hlc := congrArg Polynomial.leadingCoeff hFQ
      rw [hQ_eq, Polynomial.leadingCoeff_mul, hG_monic.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at hlc
      exact hlc
    calc
      F = G * Q := hFQ
      _ = Polynomial.C F.leadingCoeff * G := by
        rw [hQ_eq, ← hlc_eq, mul_comm]
      _ = Polynomial.C (algebraMap K L f.leadingCoeff) * G := by
        rw [hF_lc]

/-- A nonzero polynomial `f : Polynomial K` with `f.natDegree = n` that admits `n` pairwise
distinct roots `x : Fin n → L` in a field extension `L / K` is separable. -/
theorem separable_of_distinct_roots_natDegree_eq {n : ℕ} {K L : Type*} [Field K] [Field L]
    [Algebra K L] (f : Polynomial K) (hf_ne : f ≠ 0) (hf_deg : f.natDegree = n) {x : Fin n → L}
    (hx_inj : Function.Injective x) (hx_root : ∀ i, Polynomial.aeval (x i) f = 0) :
    f.Separable := by
  rw [← Polynomial.separable_map (algebraMap K L)]
  rw [map_eq_prod_of_distinct_roots_natDegree_eq f hf_deg hx_inj hx_root]
  have hlc : algebraMap K L f.leadingCoeff ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
  have hlc_unit : IsUnit (algebraMap K L f.leadingCoeff) := IsUnit.mk0 _ hlc
  obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr hlc_unit
  have hcop : IsCoprime (Polynomial.C (algebraMap K L f.leadingCoeff))
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) :=
    ⟨↑u⁻¹, 0, by simp [← hu]⟩
  exact Polynomial.Separable.mul ((Polynomial.separable_C _).mpr hlc_unit)
    (Polynomial.separable_prod_X_sub_C_iff.mpr hx_inj) hcop

/-- If `L` is a splitting field of `f : Polynomial K` and `f.rootSet L = Set.range x`, then
adjoining `Set.range x` to `K` generates the whole field `L`. -/
theorem adjoin_range_eq_top_of_isSplittingField_distinct {n : ℕ} {K L : Type*} [Field K] [Field L]
    [Algebra K L] (f : Polynomial K) (hsf : Polynomial.IsSplittingField K L f)
    {x : Fin n → L} (hx_roots : f.rootSet L = Set.range x) :
    IntermediateField.adjoin K (Set.range x) = ⊤ := by
  rw [← hx_roots]
  exact (isSplittingField_iff_intermediateField.mp hsf).2

/-- In characteristic zero, if `L` is a splitting field of a nonzero polynomial `f : Polynomial K`
whose root set is the image of an injective family `x : Fin n → L`, then the monic root product
`∏ i : Fin n, (X - C (x i))` descends to `Polynomial K`. -/
theorem prod_X_sub_C_mem_subfield_of_distinct_roots {n : ℕ} {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] (f : Polynomial K) (hf_ne : f ≠ 0)
    (hsf : Polynomial.IsSplittingField K L f) {x : Fin n → L} (hx_inj : Function.Injective x)
    (hx_roots : f.rootSet L = Set.range x) :
    ∃ g : Polynomial K,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) = g.map (algebraMap K L) := by
  classical
  -- Step 1: Establish `IsGalois K L` and show every `τ : L ≃ₐ[K] L` preserves `P`.
  have instSF : Polynomial.IsSplittingField K L f := hsf
  have instFD : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L f
  have instNormal : Normal K L := Normal.of_isSplittingField f
  have instGalois : IsGalois K L := {}
  let P : Polynomial L := ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))
  have hP_inv : ∀ τ : L ≃ₐ[K] L, P.map τ.toRingHom = P := by
    intro τ
    have hmap : P.map τ.toRingHom = ∏ i : Fin n, (Polynomial.X - Polynomial.C (τ (x i))) := by
      simp [P, Polynomial.map_prod]
    rw [hmap]
    have hperm : ∀ i : Fin n, ∃ j : Fin n, x j = τ (x i) := by
      intro i
      have hxi : x i ∈ f.rootSet L := hx_roots ▸ Set.mem_range_self i
      have hroot_i : Polynomial.aeval (x i) f = 0 :=
        (Polynomial.mem_rootSet_of_ne hf_ne).mp hxi
      have hroot_τ : Polynomial.aeval (τ (x i)) f = 0 := by
        rw [Polynomial.aeval_algHom_apply, hroot_i, map_zero]
      have hτxi : τ (x i) ∈ f.rootSet L :=
        (Polynomial.mem_rootSet_of_ne hf_ne).mpr hroot_τ
      rw [hx_roots] at hτxi
      exact hτxi
    choose σ hσ using hperm
    have hσ_inj : Function.Injective σ := by
      intro i j hij
      have h1 : τ (x i) = τ (x j) := by rw [← hσ i, ← hσ j, hij]
      exact hx_inj (τ.injective h1)
    let e : Fin n ≃ Fin n := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hprod_eq : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x (e i)))) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) :=
      Equiv.prod_comp e (fun i ↦ Polynomial.X - Polynomial.C (x i))
    simpa only [e, Equiv.ofBijective_apply, hσ] using hprod_eq
  -- Step 2: Descend coefficients via `IsGalois.fixedField_top` and assemble `g : Polynomial K`.
  have hcoeff_mem : ∀ k : ℕ, ∃ c : K, algebraMap K L c = P.coeff k := by
    intro k
    have hfix : P.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      intro ⟨τ, _⟩
      have hc := congrArg (fun q : Polynomial L ↦ q.coeff k) (hP_inv τ)
      simpa [Polynomial.coeff_map] using hc
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
    exact hfix
  choose c hc using hcoeff_mem
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (c k), ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · exact (hc k).symm
  · have hlt : P.natDegree < k := Nat.not_lt.mp hk
    rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- Non-vacuity witness for splitting fields with distinct roots in characteristic zero:
the splitting field of `X ^ 2 - C 2` over `ℚ` admits an injective pair of roots spanning its
root set. -/
theorem exists_distinct_roots_splittingField_witness :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra ℚ L) (f : Polynomial ℚ)
      (x : Fin 2 → L),
      f ≠ 0 ∧ Polynomial.IsSplittingField ℚ L f ∧ Function.Injective x ∧
        f.rootSet L = Set.range x := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
    norm_num [f] at hc
  let L : Type := f.SplittingField
  have hsplits : (f.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits f
  have hdeg : (f.map (algebraMap ℚ L)).natDegree = 2 := by
    rw [Polynomial.natDegree_map]
    dsimp [f]
    compute_degree!
  have hcard : Multiset.card (f.map (algebraMap ℚ L)).roots = 2 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdeg]
  have hne_empty : (f.map (algebraMap ℚ L)).roots ≠ 0 := by
    intro h0
    simp [h0] at hcard
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne_empty
  have hα_root : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot]
    exact Polynomial.isRoot_of_mem_roots hα
  have hα_sq : α ^ 2 = 2 := by
    have h1 : α ^ 2 - 2 = 0 := by
      simpa [f] using hα_root
    exact sub_eq_zero.mp h1
  have hα_ne : α ≠ -α := by
    intro heq
    have h2α : (2 : L) * α = 0 := by
      calc
        (2 : L) * α = α + α := two_mul α
        _ = α + -α := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel α
    have hα0 : α = 0 := (mul_eq_zero.mp h2α).resolve_left two_ne_zero
    rw [hα0] at hα_sq
    norm_num at hα_sq
  let x : Fin 2 → L := ![α, -α]
  refine ⟨L, inferInstance, inferInstance, inferInstance, f, x, hf_ne, inferInstance, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hα_ne hij)
    · exact False.elim (hα_ne hij.symm)
    · rfl
  · ext y
    rw [Polynomial.mem_rootSet_of_ne hf_ne]
    constructor
    · intro hy
      have hy2 : y ^ 2 = α ^ 2 := by
        have h1 : y ^ 2 - 2 = 0 := by
          simpa [f] using hy
        rw [sub_eq_zero.mp h1, hα_sq]
      have hfac : (y - α) * (y + α) = 0 := by
        calc
          (y - α) * (y + α) = y ^ 2 - α ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr hy2
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact ⟨0, by simp [x, sub_eq_zero.mp hsub]⟩
      · exact ⟨1, by simp [x, eq_neg_of_add_eq_zero_left hadd]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · simp [x, f, hα_sq]
      · simp [x, f, hα_sq]

end Polynomial
