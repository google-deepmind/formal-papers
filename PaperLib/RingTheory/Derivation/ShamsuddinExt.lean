/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Ring.Rat

/-!
# Shamsuddin Extensions and Simplicity of Shamsuddin Derivations

This module develops one-variable Shamsuddin polynomial extensions and multi-variable Shamsuddin
derivations over commutative rings and fields of characteristic zero, proving the Shamsuddin
simplicity criterion and its inductive multi-variable characterization:

1. **One-variable Shamsuddin extensions**: given an $R$-derivation $d : A \to A$ and parameters
   $a, b \in A$, the unique $R$-derivation $D$ on $A[X]$ extending $d$ on constants $C(c)$ with
   $D(X) = C(a) X + C(b)$ preserves degree bounds, descends simplicity to $d$, and — when $A$ is
   a $\mathbb{Q}$-algebra and $(A, d)$ is a simple differential ring — yields a simple differential
   ring $(A[X], D)$ if and only if the affine differential equation $d(h) = a h + b$ has no
   solution $h \in A$.
2. **Multi-variable Shamsuddin derivations**: on `MvPolynomial (Option ι) R` with base variable
   `X none` ($X$) and fiber variables `X (some i)` ($Y_i$), the derivation sending $X \mapsto 1$
   and $Y_i \mapsto a_i(X) Y_i + b_i(X)$ splits inductively at `Fin (n + 1)` as a one-variable
   Shamsuddin extension over `Fin n`. Over any characteristic-zero field $K$, simplicity is
   equivalent both to the absence of solutions $h \in K[X, Y_0, \dots, Y_{i-1}]$ and to the
   absence of solutions $h \in K[X, Y_j : j \ne i]$ to $D(h) = a_i(X) h + b_i(X)$.
3. **Explicit examples over $\mathbb{Q}$**: the derivation
   $\partial_X + (X Y + 1)\partial_Y$ on $\mathbb{Q}[X, Y]$ is simple, whereas
   $\partial_X + (X Y_0 + 1)\partial_{Y_0} + (X Y_1 + 1)\partial_{Y_1}$ on
   $\mathbb{Q}[X, Y_0, Y_1]$ is not simple even though $h' = X h + 1$ has no solution in
   $\mathbb{Q}[X]$.

## Main definitions

- `Derivation.shamsuddinExtend`: the one-variable Shamsuddin extension of $d : A \to A$ to $A[X]$
  with parameters $a, b \in A$.
- `Derivation.shamsuddinDerivation`: the multi-variable Shamsuddin derivation on
  `MvPolynomial (Option ι) R` sending `X none ↦ 1` and `X (some i) ↦ a_i(X) Y_i + b_i(X)`.
- `Derivation.shamsuddinSuccEquiv`: the canonical $R$-algebra equivalence identifying
  `MvPolynomial (Option (Fin (n + 1))) R` with `(MvPolynomial (Option (Fin n)) R)[X]`.

## Main results

- `Derivation.shamsuddinExtend_def`, `Derivation.shamsuddinExtend_C`,
  `Derivation.shamsuddinExtend_X`, `Derivation.coeff_shamsuddinExtend`,
  `Derivation.eq_shamsuddinExtend_of_C_of_X`, `Derivation.natDegree_shamsuddinExtend_le`,
  `Derivation.coeff_shamsuddinExtend_of_natDegree_le`,
  `Derivation.isSimpleDifferentialRing_of_shamsuddinExtend`: evaluation, uniqueness, degree bounds,
  and simplicity descent for one-variable Shamsuddin extensions.
- `Derivation.isDifferential_span_X_sub_C_shamsuddinExtend`,
  `Derivation.not_isSimpleDifferentialRing_shamsuddinExtend_of_exists`,
  `Derivation.isSimpleDifferentialRing_shamsuddinExtend_iff`: Shamsuddin's simplicity criterion
  for one-variable extensions over simple differential $\mathbb{Q}$-algebras.
- `Derivation.shamsuddinDerivation_def`, `Derivation.shamsuddinDerivation_X_none`,
  `Derivation.shamsuddinDerivation_X_some`, `Derivation.shamsuddinDerivation_aeval_X_none`,
  `Derivation.eq_shamsuddinDerivation_of_X`, `Derivation.shamsuddinSuccEquiv_def`,
  `Derivation.shamsuddinSuccEquiv_shamsuddinDerivation`: evaluation, uniqueness, and inductive
  intertwining of multi-variable Shamsuddin derivations.
- `Derivation.isDifferential_span_X_some_sub_shamsuddinDerivation`,
  `Derivation.not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists`,
  `Derivation.isSimpleDifferentialRing_shamsuddinDerivation_zero`,
  `Derivation.isSimpleDifferentialRing_shamsuddinDerivation_succ_iff`,
  `Derivation.isSimpleDifferentialRing_shamsuddinDerivation_iff_forall_not_exists_lt`,
  `Derivation.isSimpleDifferentialRing_shamsuddinDerivation_iff`: inductive, lower-index, and
  omitted-variable simplicity criteria for multi-variable Shamsuddin derivations over
  characteristic-zero fields.
- `Derivation.not_exists_derivative_eq_X_mul_add_one_rat`,
  `Derivation.isSimpleDifferentialRing_shamsuddinExtend_rat_X_one`,
  `Derivation.not_isSimpleDifferentialRing_shamsuddinExtend_rat_zero`,
  `Derivation.isSimpleDifferentialRing_shamsuddinDerivation_rat_one`,
  `Derivation.not_isSimpleDifferentialRing_shamsuddinDerivation_rat_two_same`: explicit simple and
  non-simple examples over $\mathbb{Q}$.

## References

- A. Nowicki, *Polynomial Derivations and Their Rings of Constants*, Nicolaus Copernicus
  University, Toruń (1994), doi:10.13140/2.1.3906.3844 (surveying Shamsuddin's 1977/1982
  simplicity criterion).
- P. Brumatti, Y. Lequain, and D. Levcovitz, *Differential simplicity in polynomial rings and
  algebraic independence of power series*, J. London Math. Soc. **68** (2003), 615–630,
  doi:10.1112/s0024610703004708.
- Y. Lequain, *Simple Shamsuddin derivations of $K[X; Y_1, \dots, Y_n]$: An algorithmic
  characterization*, J. Pure Appl. Algebra (2008), doi:10.1016/j.jpaa.2007.07.012.
- R. Baltazar, *On simple Shamsuddin derivations in two variables*, An. Acad. Bras. Ciênc.
  (2016), doi:10.1590/0001-3765201620140718.
- D. Yan, *On Shamsuddin derivations and the isotropy groups*, J. Algebra (2023),
  doi:10.1016/j.jalgebra.2023.09.023.
* Angelo Bianchi, Adriana Freitas, Marcelo Veloso, *On the tame isotropy group of a derivation*,
  arXiv:2501.10520 (2025) (source licensed under CC BY 4.0).

## Tags

differential ring, simple differential ring, derivation, Shamsuddin extension, polynomial ring
-/

public section

open scoped Polynomial

namespace Derivation

/-! ### Part 1: One-variable Shamsuddin extensions -/

section ShamsuddinExtendSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

private noncomputable def polyCoeffFun (d : Derivation R A A) (p : A[X]) : A[X] :=
  p.sum fun n c ↦ Polynomial.monomial n (d c)

private lemma coeff_polyCoeffFun (d : Derivation R A A) (p : A[X]) (k : ℕ) :
    (polyCoeffFun d p).coeff k = d (p.coeff k) := by
  classical
  rw [polyCoeffFun, Polynomial.coeff_sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Polynomial.sum_def]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk.symm]
    · intro hnot
      exact absurd hk hnot
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    · intro b hb
      split_ifs with hbk
      · exact absurd (hbk ▸ hb) hk
      · rfl

private noncomputable def polyCoeffDeriv (d : Derivation R A A) : Derivation R A[X] A[X] where
  toFun := polyCoeffFun d
  map_add' p q := by
    ext k
    simp [coeff_polyCoeffFun, map_add]
  map_smul' r p := by
    ext k
    simp [coeff_polyCoeffFun, map_smul]
  map_one_eq_zero' := by
    ext k
    simp [coeff_polyCoeffFun, Polynomial.coeff_one, apply_ite d]
  leibniz' p q := by
    ext k
    change (polyCoeffFun d (p * q)).coeff k =
      (p • polyCoeffFun d q + q • polyCoeffFun d p).coeff k
    simp only [coeff_polyCoeffFun, Polynomial.coeff_add, smul_eq_mul, Polynomial.coeff_mul,
      map_sum, d.leibniz]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.Nat.sum_antidiagonal_swap (f := fun x ↦ q.coeff x.1 * d (p.coeff x.2))

/-- The one-variable Shamsuddin extension of an $R$-derivation $d : A \to A$ with parameters
$a, b \in A$: the unique $R$-derivation $D$ on $A[X]$ extending $d$ on constant polynomials
$C(c)$ and satisfying $D(X) = C(a) X + C(b)$. -/
noncomputable def shamsuddinExtend (d : Derivation R A A) (a b : A) : Derivation R A[X] A[X] :=
  polyCoeffDeriv d +
    (Polynomial.C a * Polynomial.X + Polynomial.C b) •
      (Polynomial.derivative' : Derivation A A[X] A[X]).restrictScalars R

/-- Explicit formula for `Derivation.shamsuddinExtend` applied to a polynomial $p \in A[X]$. -/
theorem shamsuddinExtend_def (d : Derivation R A A) (a b : A) (p : A[X]) :
    shamsuddinExtend d a b p =
      p.sum (fun n c ↦ Polynomial.monomial n (d c)) +
        (Polynomial.C a * Polynomial.X + Polynomial.C b) * p.derivative := by
  rfl

/-- Coefficient $k$ of `Derivation.shamsuddinExtend d a b p`. -/
@[simp, grind =]
theorem coeff_shamsuddinExtend (d : Derivation R A A) (a b : A) (p : A[X]) (k : ℕ) :
    (shamsuddinExtend d a b p).coeff k =
      d (p.coeff k) + (k : A) * a * p.coeff k + ((k + 1 : ℕ) : A) * b * p.coeff (k + 1) := by
  have h1 : (shamsuddinExtend d a b p).coeff k =
      d (p.coeff k) + (Polynomial.C a * Polynomial.X * p.derivative).coeff k +
        (Polynomial.C b * p.derivative).coeff k := by
    rw [shamsuddinExtend_def, add_mul, Polynomial.coeff_add, Polynomial.coeff_add, ← add_assoc]
    exact congrArg (· + _ + _) (coeff_polyCoeffFun d p k)
  rw [h1]
  congr 1
  · congr 1
    rw [mul_assoc, Polynomial.coeff_C_mul]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- Action of `Derivation.shamsuddinExtend` on a constant polynomial `Polynomial.C c`. -/
@[simp, grind =]
theorem shamsuddinExtend_C (d : Derivation R A A) (a b c : A) :
    shamsuddinExtend d a b (Polynomial.C c) = Polynomial.C (d c) := by
  ext k
  rcases k with _ | k <;> simp

/-- Action of `Derivation.shamsuddinExtend` on the indeterminate `Polynomial.X`. -/
@[simp, grind =]
theorem shamsuddinExtend_X (d : Derivation R A A) (a b : A) :
    shamsuddinExtend d a b Polynomial.X = Polynomial.C a * Polynomial.X + Polynomial.C b := by
  rw [shamsuddinExtend_def, Polynomial.derivative_X, mul_one]
  have hsum : (Polynomial.X : A[X]).sum (fun n c ↦ Polynomial.monomial n (d c)) = 0 := by
    ext k
    change (polyCoeffFun d Polynomial.X).coeff k = 0
    rw [coeff_polyCoeffFun, Polynomial.coeff_X]
    split_ifs <;> simp
  rw [hsum, zero_add]

/-- Uniqueness of `Derivation.shamsuddinExtend`: any $R$-derivation on $A[X]$ acting by $d$ on
constants $C(c)$ and sending $X$ to $C(a) X + C(b)$ equals `shamsuddinExtend d a b`. -/
theorem eq_shamsuddinExtend_of_C_of_X {d : Derivation R A A} {a b : A}
    {D : Derivation R A[X] A[X]} (hC : ∀ c : A, D (Polynomial.C c) = Polynomial.C (d c))
    (hX : D Polynomial.X = Polynomial.C a * Polynomial.X + Polynomial.C b) :
    D = shamsuddinExtend d a b := by
  refine Derivation.ext fun p ↦ ?_
  induction p using Polynomial.induction_on with
  | C c => rw [hC, shamsuddinExtend_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c _ =>
    rw [D.leibniz, (shamsuddinExtend d a b).leibniz, hC, shamsuddinExtend_C,
      D.leibniz_pow, (shamsuddinExtend d a b).leibniz_pow, hX, shamsuddinExtend_X]

/-- `Derivation.shamsuddinExtend` never increases `Polynomial.natDegree`. -/
theorem natDegree_shamsuddinExtend_le (d : Derivation R A A) (a b : A) (p : A[X]) :
    (shamsuddinExtend d a b p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_shamsuddinExtend, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_trans hk (Nat.lt_succ_self k))]
  simp

/-- At any degree bound $m \ge \deg(p)$, the degree-$m$ coefficient of `shamsuddinExtend d a b p`
equals $d(p_m) + m a p_m$. -/
theorem coeff_shamsuddinExtend_of_natDegree_le (d : Derivation R A A) (a b : A) {p : A[X]}
    {m : ℕ} (hm : p.natDegree ≤ m) :
    (shamsuddinExtend d a b p).coeff m = d (p.coeff m) + (m : A) * a * p.coeff m := by
  rw [coeff_shamsuddinExtend,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hm), mul_zero, add_zero]

/-- If a one-variable Shamsuddin extension `shamsuddinExtend d a b` on $A[X]$ is a simple
differential ring, then the base differential ring $(A, d)$ is also simple. -/
theorem isSimpleDifferentialRing_of_shamsuddinExtend {d : Derivation R A A} {a b : A}
    (hS : (shamsuddinExtend d a b).IsSimpleDifferentialRing) : d.IsSimpleDifferentialRing := by
  rw [isSimpleDifferentialRing_iff]
  have hntA : Nontrivial A := by
    have := hS.nontrivial
    exact nontrivial_of_ne (0 : A) 1 fun h01 ↦
      zero_ne_one (α := A[X]) (by rw [← Polynomial.C_0, ← Polynomial.C_1, h01])
  refine ⟨hntA, fun J hJ ↦ ?_⟩
  have hmap_diff : (J.map Polynomial.C).IsDifferential (shamsuddinExtend d a b) := by
    rw [Ideal.map, Ideal.isDifferential_span_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [shamsuddinExtend_C]
    exact Ideal.subset_span ⟨d x, hJ hx, rfl⟩
  rcases hS.eq_bot_or_eq_top hmap_diff with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hCx : Polynomial.C x = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem Polynomial.C hx)
    exact Polynomial.C_eq_zero.mp hCx
  · right
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : A[X]) ∈ J.map Polynomial.C := htop ▸ Submodule.mem_top
    have h1' : Polynomial.constantCoeff (1 : A[X]) ∈
        (J.map Polynomial.C).map Polynomial.constantCoeff :=
      Ideal.mem_map_of_mem Polynomial.constantCoeff h1
    have hcomp : Polynomial.constantCoeff.comp (Polynomial.C : A →+* A[X]) = RingHom.id A := by
      ext x
      simp
    rw [Ideal.map_map, hcomp, Ideal.map_id, map_one] at h1'
    exact h1'

end ShamsuddinExtendSemiring

section ShamsuddinExtendRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If $h \in A$ solves $d(h) = a h + b$, then the principal ideal $(X - C(h)) \subseteq A[X]$ is
differential for `shamsuddinExtend d a b`. -/
theorem isDifferential_span_X_sub_C_shamsuddinExtend {d : Derivation R A A} {a b h : A}
    (hh : d h = a * h + b) :
    (Ideal.span {(Polynomial.X - Polynomial.C h : A[X])}).IsDifferential
      (shamsuddinExtend d a b) := by
  refine Ideal.isDifferential_span_singleton_of_mem ?_
  have heq : shamsuddinExtend d a b (Polynomial.X - Polynomial.C h) =
      Polynomial.C a * (Polynomial.X - Polynomial.C h) := by
    rw [map_sub, shamsuddinExtend_X, shamsuddinExtend_C, hh, map_add, map_mul]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ (Polynomial.C a) (Ideal.subset_span (Set.mem_singleton _))

/-- If $A$ is nontrivial and the affine differential equation $d(h) = a h + b$ has a solution
$h \in A$, then `shamsuddinExtend d a b` is not a simple differential ring. -/
theorem not_isSimpleDifferentialRing_shamsuddinExtend_of_exists [Nontrivial A]
    {d : Derivation R A A} {a b : A} (hex : ∃ h : A, d h = a * h + b) :
    ¬ (shamsuddinExtend d a b).IsSimpleDifferentialRing := by
  obtain ⟨h, hh⟩ := hex
  intro hS
  rcases hS.eq_bot_or_eq_top (isDifferential_span_X_sub_C_shamsuddinExtend hh) with hbot | htop
  · have hmem : (Polynomial.X - Polynomial.C h : A[X]) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    have hc1 := congrArg (fun p : A[X] ↦ p.coeff 1) hmem
    simp at hc1
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (htop ▸ Submodule.mem_top : (1 : A[X]) ∈ Ideal.span {Polynomial.X - Polynomial.C h})
    have hev := congrArg (Polynomial.eval h) hq
    simp at hev

private lemma derivation_map_algebraMap_rat [Algebra ℚ A] (d : Derivation R A A) (q : ℚ) :
    d (algebraMap ℚ A q) = 0 := by
  have hmul : ((q.den : ℕ) : A) * algebraMap ℚ A q = (q.num : A) := by
    have hmap := congrArg (algebraMap ℚ A) (Rat.den_mul_eq_num q)
    rw [map_mul, _root_.map_natCast, _root_.map_intCast] at hmap
    exact hmap
  have hd := congrArg d hmul
  rw [d.leibniz, d.map_natCast, d.map_intCast, smul_zero, add_zero, smul_eq_mul] at hd
  have hinv : algebraMap ℚ A (q.den : ℚ)⁻¹ * ((q.den : ℕ) : A) = 1 := by
    rw [← _root_.map_natCast (algebraMap ℚ A) q.den, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz), map_one]
  calc
    d (algebraMap ℚ A q) = 1 * d (algebraMap ℚ A q) := (one_mul _).symm
    _ = (algebraMap ℚ A (q.den : ℚ)⁻¹ * ((q.den : ℕ) : A)) * d (algebraMap ℚ A q) := by
      rw [hinv]
    _ = algebraMap ℚ A (q.den : ℚ)⁻¹ * (((q.den : ℕ) : A) * d (algebraMap ℚ A q)) :=
      mul_assoc _ _ _
    _ = 0 := by rw [hd, mul_zero]

/-- **Shamsuddin's Theorem**: Let $A$ be a commutative $R$-algebra that is a $\mathbb{Q}$-algebra,
and let $d : A \to A$ be an $R$-derivation such that $(A, d)$ is a simple differential ring. For
any $a, b \in A$, the one-variable Shamsuddin extension `shamsuddinExtend d a b` on $A[X]$ is a
simple differential ring if and only if there is no element $h \in A$ satisfying
$d(h) = a h + b$. -/
theorem isSimpleDifferentialRing_shamsuddinExtend_iff [Algebra ℚ A]
    {d : Derivation R A A} (hd : d.IsSimpleDifferentialRing) (a b : A) :
    (shamsuddinExtend d a b).IsSimpleDifferentialRing ↔ ¬ ∃ h : A, d h = a * h + b := by
  have hntA : Nontrivial A := hd.nontrivial
  refine ⟨fun hS hex ↦ not_isSimpleDifferentialRing_shamsuddinExtend_of_exists hex hS,
    fun hno ↦ ?_⟩
  classical
  rw [isSimpleDifferentialRing_iff]
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    -- Step 1: Pick a nonzero polynomial p₀ ∈ I of minimal degree m.
    set S : Set ℕ := {n : ℕ | ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n}
    have hSne : S.Nonempty := by
      obtain ⟨p, hpI, hp0⟩ := (Submodule.ne_bot_iff I).mp hbot
      exact ⟨p.natDegree, p, hpI, hp0, rfl⟩
    set m : ℕ := sInf S
    obtain ⟨p₀, hp₀I, hp₀0, hp₀deg⟩ : m ∈ S := Nat.sInf_mem hSne
    have hm_min : ∀ q ∈ I, q ≠ 0 → m ≤ q.natDegree := fun q hqI hq0 ↦
      Nat.sInf_le ⟨q, hqI, hq0, rfl⟩
    cases hm : m with
    | zero =>
      -- Step 2a: If m = 0, contract I to a nonzero d-differential ideal of A.
      rw [hm] at hp₀deg
      have hp₀C : p₀ = Polynomial.C (p₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp₀deg
      have hc0 : p₀.coeff 0 ≠ 0 := fun hc ↦ hp₀0 (by rw [hp₀C, hc, map_zero])
      let J : Ideal A := I.comap Polynomial.C
      have hJdiff : J.IsDifferential d := fun x hx ↦ by
        change Polynomial.C (d x) ∈ I
        rw [← shamsuddinExtend_C d a b x]
        exact hI hx
      have hcJ : p₀.coeff 0 ∈ J := by
        change Polynomial.C (p₀.coeff 0) ∈ I
        rwa [← hp₀C]
      have hJne : J ≠ ⊥ := fun hJbot ↦ hc0 (Ideal.mem_bot.mp (hJbot ▸ hcJ))
      have h1J : (1 : A) ∈ J := (hd.eq_top_of_ne_bot hJdiff hJne) ▸ Submodule.mem_top
      exact (Ideal.eq_top_iff_one I).mpr (by simpa [J] using h1J)
    | succ m' =>
      -- Step 2b: If m = m' + 1, show the degree-m leading coefficients form a nonzero ideal L = ⊤.
      let L : Ideal A :=
        { carrier := {c : A | ∃ p ∈ I, p.natDegree ≤ m ∧ p.coeff m = c}
          add_mem' := fun {c₁ c₂} ⟨p₁, hp₁I, hp₁d, hp₁c⟩ ⟨p₂, hp₂I, hp₂d, hp₂c⟩ ↦
            ⟨p₁ + p₂, I.add_mem hp₁I hp₂I,
              (Polynomial.natDegree_add_le p₁ p₂).trans (max_le hp₁d hp₂d),
              by rw [Polynomial.coeff_add, hp₁c, hp₂c]⟩
          zero_mem' := ⟨0, I.zero_mem, Nat.zero_le m, Polynomial.coeff_zero m⟩
          smul_mem' := fun r {c} ⟨p, hpI, hpd, hpc⟩ ↦
            ⟨Polynomial.C r * p, I.mul_mem_left (Polynomial.C r) hpI,
              (Polynomial.natDegree_C_mul_le r p).trans hpd,
              by rw [Polynomial.coeff_C_mul, hpc, smul_eq_mul]⟩ }
      have hLdiff : L.IsDifferential d := by
        intro c ⟨p, hpI, hpd, hpc⟩
        refine ⟨shamsuddinExtend d a b p - Polynomial.C ((m : A) * a) * p,
          I.sub_mem (hI hpI) (I.mul_mem_left _ hpI), ?_, ?_⟩
        · exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le ((natDegree_shamsuddinExtend_le d a b p).trans hpd)
              ((Polynomial.natDegree_C_mul_le _ p).trans hpd))
        · rw [Polynomial.coeff_sub, coeff_shamsuddinExtend_of_natDegree_le d a b hpd,
            Polynomial.coeff_C_mul, hpc]
          ring
      have hLne : L ≠ ⊥ := by
        intro hLbot
        have hlc0 : p₀.coeff m = 0 :=
          Ideal.mem_bot.mp (hLbot ▸ (⟨p₀, hp₀I, hp₀deg.le, rfl⟩ : p₀.coeff m ∈ L))
        exact Polynomial.leadingCoeff_ne_zero.mpr hp₀0
          (by rw [Polynomial.leadingCoeff, hp₀deg, hlc0])
      -- Step 3: Extract a monic P ∈ I of degree m and produce a solution to d h = a h + b.
      obtain ⟨P, hPI, hPd, hPc⟩ : (1 : A) ∈ L :=
        (hd.eq_top_of_ne_bot hLdiff hLne) ▸ Submodule.mem_top
      set Q : A[X] := shamsuddinExtend d a b P - Polynomial.C ((m : A) * a) * P
      have hQI : Q ∈ I := I.sub_mem (hI hPI) (I.mul_mem_left _ hPI)
      have hQd : Q.natDegree ≤ m :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((natDegree_shamsuddinExtend_le d a b P).trans hPd)
            ((Polynomial.natDegree_C_mul_le _ P).trans hPd))
      have hQc : Q.coeff m = 0 := by
        rw [Polynomial.coeff_sub, coeff_shamsuddinExtend_of_natDegree_le d a b hPd,
          Polynomial.coeff_C_mul, hPc, d.map_one_eq_zero]
        ring
      have hQ0 : Q = 0 := by
        by_contra hQne
        have hQeq_deg : Q.natDegree = m := le_antisymm hQd (hm_min Q hQI hQne)
        exact Polynomial.leadingCoeff_ne_zero.mpr hQne
          (by rw [Polynomial.leadingCoeff, hQeq_deg, hQc])
      have hDP : shamsuddinExtend d a b P = Polynomial.C ((m : A) * a) * P := sub_eq_zero.mp hQ0
      have hcm' := congrArg (fun p : A[X] ↦ p.coeff m') hDP
      rw [coeff_shamsuddinExtend, Polynomial.coeff_C_mul, ← hm, hPc, mul_one] at hcm'
      set c : A := P.coeff m'
      have hdc : d c = a * c - ((m' + 1 : ℕ) : A) * b := by
        have hcast : (m : A) = (m' : A) + 1 := by rw [hm, Nat.cast_succ]
        have hcast' : ((m' + 1 : ℕ) : A) = (m' : A) + 1 := by rw [Nat.cast_succ]
        rw [hcast] at hcm'
        rw [hcast']
        linear_combination hcm'
      set u : A := algebraMap ℚ A ((m' + 1 : ℕ) : ℚ)⁻¹
      have hdu : d u = 0 := derivation_map_algebraMap_rat d _
      have hu_mul : u * ((m' + 1 : ℕ) : A) = 1 := by
        rw [← _root_.map_natCast (algebraMap ℚ A) (m' + 1), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')), map_one]
      exfalso
      refine hno ⟨-(u * c), ?_⟩
      rw [map_neg, d.leibniz, hdu, smul_zero, add_zero, smul_eq_mul, hdc]
      linear_combination b * hu_mul

end ShamsuddinExtendRing

/-! ### Part 2: Multi-variable Shamsuddin derivations -/

section ShamsuddinDerivationSemiring

variable {R ι : Type*} [CommSemiring R]

/-- The multi-variable Shamsuddin derivation on $R[X, Y_i]_{i \in \iota}$, modeled as
`MvPolynomial (Option ι) R` with `X none` representing the base variable $X$ and `X (some i)`
representing the fiber variable $Y_i$: the unique $R$-derivation sending $X \mapsto 1$ and
$Y_i \mapsto a_i(X) Y_i + b_i(X)$. -/
noncomputable def shamsuddinDerivation (a b : ι → R[X]) :
    Derivation R (MvPolynomial (Option ι) R) (MvPolynomial (Option ι) R) :=
  MvPolynomial.mkDerivation R fun v ↦
    match v with
    | none => 1
    | some i =>
        Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.X (some i) +
          Polynomial.aeval (MvPolynomial.X none) (b i)

/-- Definitional formula for `Derivation.shamsuddinDerivation`. -/
theorem shamsuddinDerivation_def (a b : ι → R[X]) :
    shamsuddinDerivation a b =
      MvPolynomial.mkDerivation R fun v ↦
        match v with
        | none => 1
        | some i =>
            Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.X (some i) +
              Polynomial.aeval (MvPolynomial.X none) (b i) := by
  rfl

/-- Action of `Derivation.shamsuddinDerivation` on the base variable `MvPolynomial.X none`. -/
@[simp, grind =]
theorem shamsuddinDerivation_X_none (a b : ι → R[X]) :
    shamsuddinDerivation a b (MvPolynomial.X none) = 1 := by
  rw [shamsuddinDerivation_def, MvPolynomial.mkDerivation_X]

/-- Action of `Derivation.shamsuddinDerivation` on a fiber variable `MvPolynomial.X (some i)`. -/
@[simp, grind =]
theorem shamsuddinDerivation_X_some (a b : ι → R[X]) (i : ι) :
    shamsuddinDerivation a b (MvPolynomial.X (some i)) =
      Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.X (some i) +
        Polynomial.aeval (MvPolynomial.X none) (b i) := by
  rw [shamsuddinDerivation_def, MvPolynomial.mkDerivation_X]

/-- On univariate polynomials in the base variable `MvPolynomial.X none`,
`Derivation.shamsuddinDerivation` acts as the formal polynomial derivative. -/
theorem shamsuddinDerivation_aeval_X_none (a b : ι → R[X]) (p : R[X]) :
    shamsuddinDerivation a b (Polynomial.aeval (MvPolynomial.X none) p) =
      Polynomial.aeval (MvPolynomial.X none) p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, hp, hq]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      (shamsuddinDerivation a b).leibniz, (shamsuddinDerivation a b).map_algebraMap,
      smul_zero, add_zero, smul_eq_mul, (shamsuddinDerivation a b).leibniz_pow,
      shamsuddinDerivation_X_none, smul_eq_mul, mul_one, map_mul, _root_.map_natCast,
      nsmul_eq_mul]
    ring

/-- Uniqueness of `Derivation.shamsuddinDerivation`: any $R$-derivation on
`MvPolynomial (Option ι) R` sending `X none ↦ 1` and
`X (some i) ↦ a_i(X) Y_i + b_i(X)` equals `shamsuddinDerivation a b`. -/
theorem eq_shamsuddinDerivation_of_X {a b : ι → R[X]}
    {D : Derivation R (MvPolynomial (Option ι) R) (MvPolynomial (Option ι) R)}
    (hnone : D (MvPolynomial.X none) = 1)
    (hsome : ∀ i : ι, D (MvPolynomial.X (some i)) =
      Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.X (some i) +
        Polynomial.aeval (MvPolynomial.X none) (b i)) :
    D = shamsuddinDerivation a b := by
  apply MvPolynomial.derivation_ext
  rintro (_ | i)
  · rw [hnone, shamsuddinDerivation_X_none]
  · rw [hsome, shamsuddinDerivation_X_some]

end ShamsuddinDerivationSemiring

section ShamsuddinSuccEquiv

private def optionFinSuccEquiv (n : ℕ) : Option (Fin (n + 1)) ≃ Option (Option (Fin n)) where
  toFun
    | none => some none
    | some j => Fin.lastCases none (fun i ↦ some (some i)) j
  invFun
    | none => some (Fin.last n)
    | some none => none
    | some (some i) => some i.castSucc
  left_inv v := by
    cases v with
    | none => rfl
    | some j =>
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp
  right_inv v := by
    cases v with
    | none => simp
    | some w =>
      cases w with
      | none => rfl
      | some i => simp

/-- The canonical $R$-algebra isomorphism identifying `MvPolynomial (Option (Fin (n + 1))) R`
with `(MvPolynomial (Option (Fin n)) R)[X]` by isolating the last fiber variable
`X (some (Fin.last n))` as `Polynomial.X`. -/
noncomputable def shamsuddinSuccEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (Fin (n + 1))) R ≃ₐ[R] (MvPolynomial (Option (Fin n)) R)[X] :=
  (MvPolynomial.renameEquiv R (optionFinSuccEquiv n)).trans
    (MvPolynomial.optionEquivLeft R (Option (Fin n)))

/-- Action of `Derivation.shamsuddinSuccEquiv` on the base variable `X none`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_X_none (R : Type*) [CommSemiring R] (n : ℕ) :
    shamsuddinSuccEquiv R n (MvPolynomial.X none) = Polynomial.C (MvPolynomial.X none) := by
  simp [shamsuddinSuccEquiv, optionFinSuccEquiv]

/-- Action of `Derivation.shamsuddinSuccEquiv` on an earlier fiber variable
`X (some i.castSucc)`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_X_some_castSucc (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) :
    shamsuddinSuccEquiv R n (MvPolynomial.X (some i.castSucc)) =
      Polynomial.C (MvPolynomial.X (some i)) := by
  simp [shamsuddinSuccEquiv, optionFinSuccEquiv]

/-- Action of `Derivation.shamsuddinSuccEquiv` on the last fiber variable
`X (some (Fin.last n))`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_X_some_last (R : Type*) [CommSemiring R] (n : ℕ) :
    shamsuddinSuccEquiv R n (MvPolynomial.X (some (Fin.last n))) = Polynomial.X := by
  simp [shamsuddinSuccEquiv, optionFinSuccEquiv]

/-- Characterization of `(Derivation.shamsuddinSuccEquiv R n).toAlgHom` via
`MvPolynomial.aeval`. -/
theorem shamsuddinSuccEquiv_def (R : Type*) [CommSemiring R] (n : ℕ) :
    (shamsuddinSuccEquiv R n).toAlgHom =
      MvPolynomial.aeval fun v : Option (Fin (n + 1)) ↦
        match v with
        | none => Polynomial.C (MvPolynomial.X none)
        | some j =>
            Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (MvPolynomial.X (some i))) j := by
  apply MvPolynomial.algHom_ext
  rintro (_ | j)
  · simp
  · induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- Action of `Derivation.shamsuddinSuccEquiv` on univariate polynomials in `X none`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_aeval_X_none (R : Type*) [CommSemiring R] (n : ℕ) (p : R[X]) :
    shamsuddinSuccEquiv R n (Polynomial.aeval (MvPolynomial.X none) p) =
      Polynomial.C (Polynomial.aeval (MvPolynomial.X none) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.commutes,
      shamsuddinSuccEquiv_X_none]
    rfl

/-- Inverse action of `Derivation.shamsuddinSuccEquiv` on `Polynomial.C (X none)`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_symm_C_X_none (R : Type*) [CommSemiring R] (n : ℕ) :
    (shamsuddinSuccEquiv R n).symm (Polynomial.C (MvPolynomial.X none)) =
      MvPolynomial.X none := by
  rw [← shamsuddinSuccEquiv_X_none R n, AlgEquiv.symm_apply_apply]

/-- Inverse action of `Derivation.shamsuddinSuccEquiv` on `Polynomial.C (X (some i))`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_symm_C_X_some (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) :
    (shamsuddinSuccEquiv R n).symm (Polynomial.C (MvPolynomial.X (some i))) =
      MvPolynomial.X (some i.castSucc) := by
  rw [← shamsuddinSuccEquiv_X_some_castSucc R i, AlgEquiv.symm_apply_apply]

/-- Inverse action of `Derivation.shamsuddinSuccEquiv` on `Polynomial.X`. -/
@[simp, grind =]
theorem shamsuddinSuccEquiv_symm_X (R : Type*) [CommSemiring R] (n : ℕ) :
    (shamsuddinSuccEquiv R n).symm Polynomial.X = MvPolynomial.X (some (Fin.last n)) := by
  rw [← shamsuddinSuccEquiv_X_some_last R n, AlgEquiv.symm_apply_apply]

/-- `Derivation.shamsuddinSuccEquiv` intertwines the $(n + 1)$-variable Shamsuddin derivation
with the one-variable Shamsuddin extension of the $n$-variable Shamsuddin derivation. -/
theorem shamsuddinSuccEquiv_shamsuddinDerivation {R : Type*} [CommSemiring R] {n : ℕ}
    (a b : Fin (n + 1) → R[X]) (P : MvPolynomial (Option (Fin (n + 1))) R) :
    shamsuddinSuccEquiv R n (shamsuddinDerivation a b P) =
      shamsuddinExtend
        (shamsuddinDerivation (a ∘ Fin.castSucc) (b ∘ Fin.castSucc))
        (Polynomial.aeval (MvPolynomial.X none) (a (Fin.last n)))
        (Polynomial.aeval (MvPolynomial.X none) (b (Fin.last n)))
        (shamsuddinSuccEquiv R n P) := by
  set D := shamsuddinDerivation a b
  set E := shamsuddinExtend
    (shamsuddinDerivation (a ∘ Fin.castSucc) (b ∘ Fin.castSucc))
    (Polynomial.aeval (MvPolynomial.X none) (a (Fin.last n)))
    (Polynomial.aeval (MvPolynomial.X none) (b (Fin.last n)))
  have hgen : ∀ v : Option (Fin (n + 1)),
      shamsuddinSuccEquiv R n (D (MvPolynomial.X v)) =
        E (shamsuddinSuccEquiv R n (MvPolynomial.X v)) := by
    rintro (_ | j)
    · simp [D, E]
    · induction j using Fin.lastCases with
      | last =>
        simp [D, E]
      | cast i =>
        simp [D, E, Function.comp]
  induction P using MvPolynomial.induction_on with
  | C r =>
    have hC : shamsuddinSuccEquiv R n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      change (shamsuddinSuccEquiv R n) (algebraMap R _ r) = _
      rw [AlgEquiv.commutes]
      rfl
    rw [← MvPolynomial.algebraMap_eq, D.map_algebraMap, map_zero,
      MvPolynomial.algebraMap_eq, hC, shamsuddinExtend_C,
      ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      map_mul, E.leibniz, smul_eq_mul, smul_eq_mul, hp, hgen v]

end ShamsuddinSuccEquiv

section ShamsuddinDerivationRing

variable {R ι : Type*} [CommRing R]

/-- If $i \in \iota$ and $h$ is a polynomial solving $D(h) = a_i(X) h + b_i(X)$, then the
principal ideal $(Y_i - h)$ is differential for `shamsuddinDerivation a b`. -/
theorem isDifferential_span_X_some_sub_shamsuddinDerivation {a b : ι → R[X]} {i : ι}
    {h : MvPolynomial (Option ι) R}
    (hh : shamsuddinDerivation a b h =
      Polynomial.aeval (MvPolynomial.X none) (a i) * h +
        Polynomial.aeval (MvPolynomial.X none) (b i)) :
    (Ideal.span {(MvPolynomial.X (some i) - h : MvPolynomial (Option ι) R)}).IsDifferential
      (shamsuddinDerivation a b) := by
  refine Ideal.isDifferential_span_singleton_of_mem ?_
  have heq : shamsuddinDerivation a b (MvPolynomial.X (some i) - h) =
      Polynomial.aeval (MvPolynomial.X none) (a i) * (MvPolynomial.X (some i) - h) := by
    rw [map_sub, shamsuddinDerivation_X_some, hh]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma aeval_eq_of_mem_adjoin_X_compl {S : Type*} [CommSemiring S] [Algebra R S]
    {v₀ : Option ι} {f g : Option ι → S} (hfg : ∀ v ≠ v₀, f v = g v)
    {h : MvPolynomial (Option ι) R}
    (hh : h ∈ Algebra.adjoin R (MvPolynomial.X '' ({v₀}ᶜ : Set (Option ι)))) :
    MvPolynomial.aeval f h = MvPolynomial.aeval g h := by
  have hle : Algebra.adjoin R (MvPolynomial.X '' ({v₀}ᶜ : Set (Option ι))) ≤
      AlgHom.equalizer (MvPolynomial.aeval f) (MvPolynomial.aeval g) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, hv, rfl⟩
    change MvPolynomial.aeval f (MvPolynomial.X v) = MvPolynomial.aeval g (MvPolynomial.X v)
    simp only [MvPolynomial.aeval_X]
    exact hfg v hv
  exact hle hh

/-- Over a nontrivial commutative ring $R$, if for some $i \in \iota$ there exists a polynomial
$h$ in the variables other than $Y_i$ satisfying $D(h) = a_i(X) h + b_i(X)$, then
`shamsuddinDerivation a b` is not a simple differential ring. -/
theorem not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists [Nontrivial R]
    {a b : ι → R[X]} {i : ι} {h : MvPolynomial (Option ι) R}
    (hh_mem : h ∈ Algebra.adjoin R (MvPolynomial.X '' ({some i}ᶜ : Set (Option ι))))
    (hh_eq : shamsuddinDerivation a b h =
      Polynomial.aeval (MvPolynomial.X none) (a i) * h +
        Polynomial.aeval (MvPolynomial.X none) (b i)) :
    ¬ (shamsuddinDerivation a b).IsSimpleDifferentialRing := by
  classical
  intro hS
  have hI := isDifferential_span_X_some_sub_shamsuddinDerivation hh_eq
  rcases hS.eq_bot_or_eq_top hI with hbot | htop
  · have hf0 : MvPolynomial.X (some i) - h = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))
    have hXeq : MvPolynomial.X (some i) = h := sub_eq_zero.mp hf0
    let f₀ : Option ι → R := fun _ ↦ 0
    let f₁ : Option ι → R := fun v ↦ if v = some i then 1 else 0
    have hfg : MvPolynomial.aeval f₀ h = MvPolynomial.aeval f₁ h :=
      aeval_eq_of_mem_adjoin_X_compl (fun v hv ↦ by simp [f₀, f₁, hv]) hh_mem
    rw [← hXeq, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hfg
    simp [f₀, f₁] at hfg
  · have h1 : (1 : MvPolynomial (Option ι) R) ∈
        Ideal.span {(MvPolynomial.X (some i) - h : MvPolynomial (Option ι) R)} :=
      htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    let ψ : MvPolynomial (Option ι) R →ₐ[R] MvPolynomial (Option ι) R :=
      MvPolynomial.aeval fun v ↦ if v = some i then h else MvPolynomial.X v
    have hψh : ψ h = h := by
      have h1' : ψ h = MvPolynomial.aeval MvPolynomial.X h :=
        aeval_eq_of_mem_adjoin_X_compl (fun v hv ↦ by simp [hv]) hh_mem
      rw [h1', MvPolynomial.aeval_X_left_apply]
    have hψf : ψ (MvPolynomial.X (some i) - h) = 0 := by
      rw [map_sub, hψh]
      simp [ψ]
    have hcon := congrArg ψ hq
    rw [map_mul, hψf, zero_mul, map_one] at hcon
    exact zero_ne_one hcon.symm

end ShamsuddinDerivationRing

section ShamsuddinEmbed

private noncomputable def shamsuddinEmbed (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Option (Fin n)) K →ₐ[K] MvPolynomial (Option (Fin (n + 1))) K :=
  MvPolynomial.rename (Option.map Fin.castSucc)

private lemma shamsuddinEmbed_X_none {K : Type*} [CommSemiring K] (n : ℕ) :
    shamsuddinEmbed K n (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [shamsuddinEmbed]

private lemma shamsuddinEmbed_X_some {K : Type*} [CommSemiring K] {n : ℕ} (i : Fin n) :
    shamsuddinEmbed K n (MvPolynomial.X (some i)) = MvPolynomial.X (some i.castSucc) := by
  simp [shamsuddinEmbed]

private lemma shamsuddinEmbed_aeval_X_none {K : Type*} [CommSemiring K] (n : ℕ) (p : K[X]) :
    shamsuddinEmbed K n (Polynomial.aeval (MvPolynomial.X none) p) =
      Polynomial.aeval (MvPolynomial.X none) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k r =>
    simp [Polynomial.aeval_monomial, shamsuddinEmbed_X_none]

private lemma shamsuddinDerivation_shamsuddinEmbed {K : Type*} [CommSemiring K] {n : ℕ}
    (a b : Fin (n + 1) → K[X]) (P : MvPolynomial (Option (Fin n)) K) :
    shamsuddinDerivation a b (shamsuddinEmbed K n P) =
      shamsuddinEmbed K n (shamsuddinDerivation (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    congr 2
    rcases v with _ | i
    · rw [shamsuddinEmbed_X_none, shamsuddinDerivation_X_none, shamsuddinDerivation_X_none,
        map_one]
    · rw [shamsuddinEmbed_X_some, shamsuddinDerivation_X_some, shamsuddinDerivation_X_some,
        map_add, map_mul, shamsuddinEmbed_X_some, Function.comp_apply, Function.comp_apply,
        shamsuddinEmbed_aeval_X_none, shamsuddinEmbed_aeval_X_none]

private lemma adjoin_range_X_eq_top {K σ : Type*} [CommSemiring K] :
    Algebra.adjoin K (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq => exact add_mem hp hq
  | mul_X p v hp => exact mul_mem hp (Algebra.subset_adjoin ⟨v, rfl⟩)

end ShamsuddinEmbed

section ShamsuddinDerivationField

private noncomputable def shamsuddinEmptyEquiv (K : Type*) [CommSemiring K] :
    MvPolynomial (Option (Fin 0)) K ≃ₐ[K] K[X] :=
  (MvPolynomial.optionEquivLeft K (Fin 0)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))

private lemma shamsuddinEmptyEquiv_X_none (K : Type*) [CommSemiring K] :
    shamsuddinEmptyEquiv K (MvPolynomial.X none) = Polynomial.X := by
  simp [shamsuddinEmptyEquiv]

private lemma shamsuddinEmptyEquiv_shamsuddinDerivation {K : Type*} [CommRing K]
    (a b : Fin 0 → K[X]) (P : MvPolynomial (Option (Fin 0)) K) :
    shamsuddinEmptyEquiv K (shamsuddinDerivation a b P) =
      (Polynomial.derivative' : Derivation K K[X] K[X]) (shamsuddinEmptyEquiv K P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero,
      AlgEquiv.commutes, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rcases v with _ | i
    · rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
        shamsuddinDerivation_X_none, map_one, shamsuddinEmptyEquiv_X_none]
      simp only [Polynomial.derivative'_apply, Polynomial.derivative_X]
    · exact Fin.elim0 i

private lemma adjoin_lt_le_adjoin_compl_some (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    Algebra.adjoin K ((MvPolynomial.X : Option (Fin n) → MvPolynomial (Option (Fin n)) K) ''
        ({none} ∪ (some '' {j : Fin n | j < i}))) ≤
      Algebra.adjoin K ((MvPolynomial.X : Option (Fin n) → MvPolynomial (Option (Fin n)) K) ''
        ({some i}ᶜ : Set (Option (Fin n)))) := by
  refine Algebra.adjoin_mono (Set.image_mono ?_)
  rintro v (rfl | ⟨j, hj, rfl⟩)
  · simp
  · simp [ne_of_lt (show j < i from hj)]

variable {K : Type*} [Field K] [CharZero K]

/-- Base case $n = 0$: on `MvPolynomial (Option (Fin 0)) K` ($\cong K[X]$), the Shamsuddin
derivation is simple over any field $K$ of characteristic zero. -/
theorem isSimpleDifferentialRing_shamsuddinDerivation_zero (a b : Fin 0 → K[X]) :
    (shamsuddinDerivation a b).IsSimpleDifferentialRing :=
  ((shamsuddinEmptyEquiv K).isSimpleDifferentialRing_iff
    (shamsuddinEmptyEquiv_shamsuddinDerivation a b)).mpr
      Polynomial.isSimpleDifferentialRing_derivative'

/-- Inductive simplicity criterion for multi-variable Shamsuddin derivations: over a field $K$ of
characteristic zero, the $(n + 1)$-variable Shamsuddin derivation is simple if and only if its
$n$-variable prefix is simple and admits no solution $h \in K[X, Y_0, \dots, Y_{n-1}]$ to
$D(h) = a_n(X) h + b_n(X)$. -/
theorem isSimpleDifferentialRing_shamsuddinDerivation_succ_iff {n : ℕ}
    (a b : Fin (n + 1) → K[X]) :
    (shamsuddinDerivation a b).IsSimpleDifferentialRing ↔
      (shamsuddinDerivation (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).IsSimpleDifferentialRing ∧
        ¬ ∃ h : MvPolynomial (Option (Fin n)) K,
          shamsuddinDerivation (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) h =
            Polynomial.aeval (MvPolynomial.X none) (a (Fin.last n)) * h +
              Polynomial.aeval (MvPolynomial.X none) (b (Fin.last n)) := by
  rw [(shamsuddinSuccEquiv K n).isSimpleDifferentialRing_iff
    (shamsuddinSuccEquiv_shamsuddinDerivation a b)]
  constructor
  · intro hS
    have hprev := isSimpleDifferentialRing_of_shamsuddinExtend hS
    exact ⟨hprev, (isSimpleDifferentialRing_shamsuddinExtend_iff hprev _ _).mp hS⟩
  · rintro ⟨hprev, hno⟩
    exact (isSimpleDifferentialRing_shamsuddinExtend_iff hprev _ _).mpr hno

private lemma isSimpleDifferentialRing_shamsuddinDerivation_of_forall_lt :
    ∀ {n : ℕ} (a b : Fin n → K[X]),
      (∀ i : Fin n, ¬ ∃ h ∈ Algebra.adjoin K
        (MvPolynomial.X '' ({none} ∪ (some '' {j : Fin n | j < i}))),
        shamsuddinDerivation a b h =
          Polynomial.aeval (MvPolynomial.X none) (a i) * h +
            Polynomial.aeval (MvPolynomial.X none) (b i)) →
      (shamsuddinDerivation a b).IsSimpleDifferentialRing
  | 0, a, b, _ => isSimpleDifferentialRing_shamsuddinDerivation_zero a b
  | n + 1, a, b, hno => by
    rw [isSimpleDifferentialRing_shamsuddinDerivation_succ_iff]
    refine ⟨isSimpleDifferentialRing_shamsuddinDerivation_of_forall_lt
      (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) fun i ⟨h, hh_mem, hh_eq⟩ ↦ ?_, fun ⟨h, hh_eq⟩ ↦ ?_⟩
    · refine hno i.castSucc ⟨shamsuddinEmbed K n h, ?_, ?_⟩
      · have hmem_map : shamsuddinEmbed K n h ∈
            (Algebra.adjoin K (MvPolynomial.X ''
              ({none} ∪ (some '' {j : Fin n | j < i})))).map (shamsuddinEmbed K n) :=
          Subalgebra.mem_map.mpr ⟨h, hh_mem, rfl⟩
        rw [← Algebra.adjoin_image] at hmem_map
        refine Algebra.adjoin_mono ?_ hmem_map
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        rcases hv with rfl | ⟨j, hj, rfl⟩
        · exact ⟨none, Or.inl rfl, (shamsuddinEmbed_X_none (K := K) n).symm⟩
        · exact ⟨some j.castSucc, Or.inr ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, rfl⟩,
            (shamsuddinEmbed_X_some (K := K) j).symm⟩
      · rw [shamsuddinDerivation_shamsuddinEmbed, hh_eq, map_add, map_mul,
          Function.comp_apply, Function.comp_apply,
          shamsuddinEmbed_aeval_X_none, shamsuddinEmbed_aeval_X_none]
    · refine hno (Fin.last n) ⟨shamsuddinEmbed K n h, ?_, ?_⟩
      · have hmem_top : h ∈ Algebra.adjoin K
            (Set.range (MvPolynomial.X : Option (Fin n) → MvPolynomial (Option (Fin n)) K)) := by
          rw [adjoin_range_X_eq_top]
          trivial
        have hmem_map : shamsuddinEmbed K n h ∈
            (Algebra.adjoin K (Set.range (MvPolynomial.X :
              Option (Fin n) → MvPolynomial (Option (Fin n)) K))).map (shamsuddinEmbed K n) :=
          Subalgebra.mem_map.mpr ⟨h, hmem_top, rfl⟩
        rw [← Algebra.adjoin_image] at hmem_map
        refine Algebra.adjoin_mono ?_ hmem_map
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        rcases v with _ | j
        · exact ⟨none, Or.inl rfl, (shamsuddinEmbed_X_none (K := K) n).symm⟩
        · exact ⟨some j.castSucc, Or.inr ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩,
            (shamsuddinEmbed_X_some (K := K) j).symm⟩
      · rw [shamsuddinDerivation_shamsuddinEmbed, hh_eq, map_add, map_mul,
          shamsuddinEmbed_aeval_X_none, shamsuddinEmbed_aeval_X_none]

/-- **Multi-variable Shamsuddin Simplicity Criterion (lower-index form)**: over a field $K$ of
characteristic zero, the Shamsuddin derivation $D = \partial_X + \sum_{i} (a_i(X) Y_i + b_i(X))
\partial_{Y_i}$ on $K[X, Y_0, \dots, Y_{n-1}]$ is simple if and only if for every $i \in
\mathrm{Fin}\, n$ there is no polynomial $h \in K[X, Y_0, \dots, Y_{i-1}]$ satisfying
$D(h) = a_i(X) h + b_i(X)$. -/
theorem isSimpleDifferentialRing_shamsuddinDerivation_iff_forall_not_exists_lt {n : ℕ}
    (a b : Fin n → K[X]) :
    (shamsuddinDerivation a b).IsSimpleDifferentialRing ↔
      ∀ i : Fin n, ¬ ∃ h ∈ Algebra.adjoin K
        (MvPolynomial.X '' ({none} ∪ (some '' {j : Fin n | j < i}))),
        shamsuddinDerivation a b h =
          Polynomial.aeval (MvPolynomial.X none) (a i) * h +
            Polynomial.aeval (MvPolynomial.X none) (b i) :=
  ⟨fun hS i ⟨h, hh_mem, hh_eq⟩ ↦
      not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists (i := i) (h := h)
        (adjoin_lt_le_adjoin_compl_some K i hh_mem) hh_eq hS,
    isSimpleDifferentialRing_shamsuddinDerivation_of_forall_lt a b⟩

/-- **Multi-variable Shamsuddin Simplicity Criterion (omitted-variable form)**: over a field $K$
of characteristic zero, the Shamsuddin derivation $D = \partial_X + \sum_{i} (a_i(X) Y_i + b_i(X))
\partial_{Y_i}$ on $K[X, Y_0, \dots, Y_{n-1}]$ is simple if and only if for every $i \in
\mathrm{Fin}\, n$ there is no polynomial $h$ in the variables other than $Y_i$ satisfying
$D(h) = a_i(X) h + b_i(X)$. -/
theorem isSimpleDifferentialRing_shamsuddinDerivation_iff {n : ℕ} (a b : Fin n → K[X]) :
    (shamsuddinDerivation a b).IsSimpleDifferentialRing ↔
      ∀ i : Fin n, ¬ ∃ h ∈ Algebra.adjoin K
        (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n)))),
        shamsuddinDerivation a b h =
          Polynomial.aeval (MvPolynomial.X none) (a i) * h +
            Polynomial.aeval (MvPolynomial.X none) (b i) :=
  ⟨fun hS i ⟨h, hh_mem, hh_eq⟩ ↦
      not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists (i := i) (h := h)
        hh_mem hh_eq hS,
    fun hno ↦ isSimpleDifferentialRing_shamsuddinDerivation_of_forall_lt a b
      fun i ⟨h, hh_mem, hh_eq⟩ ↦ hno i ⟨h, adjoin_lt_le_adjoin_compl_some K i hh_mem, hh_eq⟩⟩

end ShamsuddinDerivationField

/-! ### Part 3: Explicit examples over `ℚ` -/

section Witnesses

/-- Over $\mathbb{Q}$, the affine polynomial ODE $h'(X) = X h(X) + 1$ has no solution
$h \in \mathbb{Q}[X]$. -/
theorem not_exists_derivative_eq_X_mul_add_one_rat :
    ¬ ∃ h : ℚ[X], h.derivative = Polynomial.X * h + 1 := by
  rintro ⟨h, hh⟩
  by_cases h0 : h = 0
  · subst h0
    simp at hh
  · have hdeg_mul : (Polynomial.X * h).natDegree = h.natDegree + 1 := by
      rw [Polynomial.natDegree_X_mul h0]
    have hdeg_rhs : (Polynomial.X * h + 1).natDegree = h.natDegree + 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_mul
      · rw [Polynomial.natDegree_one, hdeg_mul]
        exact Nat.succ_pos _
    have hdeg_lhs : h.derivative.natDegree ≤ h.natDegree :=
      (Polynomial.natDegree_derivative_le h).trans (Nat.sub_le _ _)
    rw [hh, hdeg_rhs] at hdeg_lhs
    omega

/-- Extending $\frac{d}{dX}$ on $\mathbb{Q}[X]$ by $Y \mapsto X Y + 1$ yields a simple
differential ring on $(\mathbb{Q}[X])[Y]$. -/
theorem isSimpleDifferentialRing_shamsuddinExtend_rat_X_one :
    (shamsuddinExtend (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])
      Polynomial.X 1).IsSimpleDifferentialRing := by
  rw [isSimpleDifferentialRing_shamsuddinExtend_iff
    Polynomial.isSimpleDifferentialRing_derivative']
  simpa only [Polynomial.derivative'_apply] using not_exists_derivative_eq_X_mul_add_one_rat

/-- Extending $\frac{d}{dX}$ on $\mathbb{Q}[X]$ by $Y \mapsto 0$ does not yield a simple
differential ring (since $h = 0$ solves $h' = 0$). -/
theorem not_isSimpleDifferentialRing_shamsuddinExtend_rat_zero :
    ¬ (shamsuddinExtend (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])
      0 0).IsSimpleDifferentialRing :=
  not_isSimpleDifferentialRing_shamsuddinExtend_of_exists ⟨0, by simp⟩

/-- The derivation $D = \partial_X + (X Y + 1)\partial_Y$ on $\mathbb{Q}[X, Y]$ is a simple
differential ring. -/
theorem isSimpleDifferentialRing_shamsuddinDerivation_rat_one :
    (shamsuddinDerivation (fun _ : Fin 1 ↦ (Polynomial.X : ℚ[X]))
      (fun _ : Fin 1 ↦ (1 : ℚ[X]))).IsSimpleDifferentialRing := by
  rw [isSimpleDifferentialRing_shamsuddinDerivation_succ_iff]
  refine ⟨isSimpleDifferentialRing_shamsuddinDerivation_zero _ _, fun ⟨h, hh⟩ ↦ ?_⟩
  have hmap := congrArg (shamsuddinEmptyEquiv ℚ) hh
  rw [shamsuddinEmptyEquiv_shamsuddinDerivation, Polynomial.derivative'_apply, map_add, map_mul,
    Polynomial.aeval_X, Polynomial.aeval_one, shamsuddinEmptyEquiv_X_none, map_one] at hmap
  exact not_exists_derivative_eq_X_mul_add_one_rat ⟨shamsuddinEmptyEquiv ℚ h, hmap⟩

/-- The derivation $D = \partial_X + (X Y_0 + 1)\partial_{Y_0} + (X Y_1 + 1)\partial_{Y_1}$ on
$\mathbb{Q}[X, Y_0, Y_1]$ is not simple (witnessed by $h = Y_0$, for which
$D(Y_1 - Y_0) = X(Y_1 - Y_0)$), even though the univariate equation $h' = X h + 1$ has no
solution in $\mathbb{Q}[X]$. -/
theorem not_isSimpleDifferentialRing_shamsuddinDerivation_rat_two_same :
    ¬ (shamsuddinDerivation (fun _ : Fin 2 ↦ (Polynomial.X : ℚ[X]))
      (fun _ : Fin 2 ↦ (1 : ℚ[X]))).IsSimpleDifferentialRing := by
  refine not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists (i := (1 : Fin 2))
    (h := MvPolynomial.X (some (0 : Fin 2))) ?_ ?_
  · exact Algebra.subset_adjoin ⟨some (0 : Fin 2), by decide, rfl⟩
  · rw [shamsuddinDerivation_X_some]

end Witnesses

end Derivation
