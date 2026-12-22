/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.EventualStability
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Dynamical Stability of Polynomials (Odoni Stability)

This module develops the general theory of dynamically stable univariate polynomials in the sense of
Odoni (1985): a polynomial $f \in R[X]$ is *dynamically stable* (`Polynomial.IsDynamicallyStable`)
if every composition iterate $f^{[n]}$ (`Polynomial.polyIterate`) is irreducible in $R[X]$.

We establish the foundational API for `Polynomial.IsDynamicallyStable`, compatibility of
`Polynomial.polyIterate` with ring homomorphisms and monicity, invariance of dynamical stability
under invertible linear conjugations over a field, the bridge from dynamical stability to bounded
irreducible-factor counts (`Polynomial.IsEventuallyStablePair` at $0$), and Odoni's Eisenstein
iteration theorem showing that every positive iterate of a monic Eisenstein polynomial of degree at
least $2$ remains Eisenstein (yielding dynamically stable polynomials over fraction fields of
integrally closed domains). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.IsDynamicallyStable`: Odoni dynamical stability predicate for univariate polynomials
  $f \in R[X]$, asserting that every composition iterate $f^{[n]}$ is irreducible in $R[X]$.

## Main results

* `Polynomial.isDynamicallyStable_def`, `Polynomial.isDynamicallyStable_iff`,
  `Polynomial.isDynamicallyStable_iff_forall_one_le`,
  `Polynomial.IsDynamicallyStable.irreducible_polyIterate`,
  `Polynomial.IsDynamicallyStable.irreducible`, `Polynomial.IsDynamicallyStable.ne_zero`,
  `Polynomial.IsDynamicallyStable.polyIterate`, `Polynomial.IsDynamicallyStable.one_le_natDegree`:
  characterizations and core algebraic closure properties of dynamical stability.
* `Polynomial.irreducible_of_irreducible_map`, `Polynomial.IsDynamicallyStable.of_map`:
  descent of irreducibility and dynamical stability from $L[X]$ to $K[X]$ along any field extension
  $K \to L$.
* `Polynomial.irreducible_affine_comp_iff`, `Polynomial.irreducible_C_inv_mul_comp_C_mul_X_iff`,
  `Polynomial.polyIterate_C_inv_mul_comp_C_mul_X`,
  `Polynomial.isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff`: invariance of irreducibility and
  dynamical stability under invertible affine substitution and linear conjugation over a field.
* `Polynomial.IsDynamicallyStable.irredFactorCount_polyIterate_eq_one`,
  `Polynomial.IsDynamicallyStable.isEventuallyStablePair_zero`: every dynamically stable polynomial
  over a field has `irredFactorCount = 1` on all iterates and satisfies eventual stability at $0$.
* `Polynomial.IsEisensteinAt.polyIterate`,
  `Polynomial.IsEisensteinAt.irreducible_polyIterate_of_monic`,
  `Polynomial.IsEisensteinAt.isDynamicallyStable_map_fractionRing`: Odoni's theorem that every
  positive iterate of a monic Eisenstein polynomial of degree at least $2$ is again Eisenstein,
  yielding irreducible iterates over prime-ideal domains and dynamical stability over fraction
  fields of integrally closed domains.
* `Polynomial.isDynamicallyStable_C_mul_X_add_C`, `Polynomial.isDynamicallyStable_X`,
  `Polynomial.not_isDynamicallyStable_X_pow`: affine-linear and monomial benchmarks.

## References

* R. W. K. Odoni, *The Galois theory of iterates and composites of polynomials*, Proceedings of the
  London Mathematical Society (3) **51** (1985), 385--414.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, New York, 2007, Chapter 3.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. IV
  (Sections 1--3), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Mohamed Ayad, Boualem Benseba, Mohamed Madi, *Stability of binomials over finite fields*,
  arXiv:2212.10518 (2022) (source licensed under CC BY 4.0).

## Tags

dynamical stability, Odoni stability, polynomial iteration, Eisenstein criterion, irreducibility
-/

public section

namespace Polynomial

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

private lemma map_polyIterate_local (φ : R →+* S) (f : R[X]) (n : ℕ) :
    (f.polyIterate n).map φ = (f.map φ).polyIterate n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyIterate_succ, map_comp, ih, ← polyIterate_succ]

private lemma monic_polyIterate_and_natDegree {f : R[X]} [Nontrivial R] (hf : f.Monic)
    (hd : 1 ≤ f.natDegree) (n : ℕ) :
    (f.polyIterate n).Monic ∧ (f.polyIterate n).natDegree = f.natDegree ^ n := by
  induction n with
  | zero =>
    rw [polyIterate_zero]
    exact ⟨monic_X, natDegree_X⟩
  | succ n ih =>
    rw [polyIterate_succ]
    have hdeg_pos : (f.polyIterate n).natDegree ≠ 0 := by
      rw [ih.2]
      exact pow_ne_zero n (Nat.pos_iff_ne_zero.mp hd)
    refine ⟨hf.comp ih.1 hdeg_pos, ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero, ih.2, pow_succ']
    rw [hf.leadingCoeff, ih.1.leadingCoeff, one_pow, mul_one]
    exact one_ne_zero

private lemma monic_polyIterate_local {f : R[X]} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (n : ℕ) :
    (f.polyIterate n).Monic := by
  nontriviality R
  exact (monic_polyIterate_and_natDegree hf hd n).1

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A polynomial $f \in R[X]$ over a commutative semiring $R$ is *dynamically stable* (in the sense
of Odoni) if every composition iterate $f^{[n]}$ (`Polynomial.polyIterate`) is irreducible in
$R[X]$. -/
@[expose] def IsDynamicallyStable (f : R[X]) : Prop :=
  ∀ n : ℕ, Irreducible (f.polyIterate n)

/-- Definitional unfolding of `Polynomial.IsDynamicallyStable`. -/
theorem isDynamicallyStable_def (f : R[X]) :
    f.IsDynamicallyStable = ∀ n : ℕ, Irreducible (f.polyIterate n) := by
  rw [IsDynamicallyStable]

/-- Equivalence characterization of `Polynomial.IsDynamicallyStable` over a commutative semiring. -/
theorem isDynamicallyStable_iff {f : R[X]} :
    f.IsDynamicallyStable ↔ ∀ n : ℕ, Irreducible (f.polyIterate n) := by
  rw [IsDynamicallyStable]

/-- Every composition iterate $f^{[n]}$ of a dynamically stable polynomial $f \in R[X]$ is
irreducible. -/
theorem IsDynamicallyStable.irreducible_polyIterate {f : R[X]} (hf : f.IsDynamicallyStable)
    (n : ℕ) : Irreducible (f.polyIterate n) :=
  hf n

/-- Any dynamically stable polynomial $f \in R[X]$ is itself irreducible (taking $n = 1$). -/
theorem IsDynamicallyStable.irreducible {f : R[X]} (hf : f.IsDynamicallyStable) :
    Irreducible f := by
  simpa only [polyIterate_one] using hf.irreducible_polyIterate 1

/-- Any dynamically stable polynomial $f \in R[X]$ is nonzero. -/
theorem IsDynamicallyStable.ne_zero {f : R[X]} (hf : f.IsDynamicallyStable) :
    f ≠ 0 :=
  hf.irreducible.ne_zero

/-- Every composition iterate $f^{[k]}$ of a dynamically stable polynomial $f \in R[X]$ is again
dynamically stable. -/
theorem IsDynamicallyStable.polyIterate {f : R[X]} (hf : f.IsDynamicallyStable) (k : ℕ) :
    (f.polyIterate k).IsDynamicallyStable := by
  rw [isDynamicallyStable_iff]
  intro n
  rw [← polyIterate_mul]
  exact hf.irreducible_polyIterate (k * n)

end CommSemiring

section Field

variable {K L : Type*} [Field K] [Field L]

/-- Over a field $K$, since $f^{[0]} = X$ is automatically irreducible, `f.IsDynamicallyStable`
holds if and only if $f^{[n]}$ is irreducible for every $n \ge 1$. -/
@[simp, grind =]
theorem isDynamicallyStable_iff_forall_one_le {f : K[X]} :
    f.IsDynamicallyStable ↔ ∀ n : ℕ, 1 ≤ n → Irreducible (f.polyIterate n) := by
  refine ⟨fun hf n _ ↦ hf.irreducible_polyIterate n, fun hf n ↦ ?_⟩
  rcases n with _ | m
  · rw [polyIterate_zero]
    exact irreducible_X
  · exact hf (m + 1) (Nat.succ_pos m)

/-- Over a field $K$, any dynamically stable polynomial $f \in K[X]$ has positive degree
($1 \le \mathrm{natDegree}(f)$). -/
theorem IsDynamicallyStable.one_le_natDegree {f : K[X]} (hf : f.IsDynamicallyStable) :
    1 ≤ f.natDegree :=
  hf.irreducible.natDegree_pos

/-- If $f \in K[X]$ maps to an irreducible polynomial under a field homomorphism
$\varphi : K \to L$, then $f$ is irreducible in $K[X]$. -/
theorem irreducible_of_irreducible_map (φ : K →+* L) {f : K[X]} (hf : Irreducible (f.map φ)) :
    Irreducible f := by
  have hunit_of_map : ∀ {p : K[X]}, IsUnit (p.map φ) → IsUnit p := fun {p} hp ↦ by
    have hdeg : p.natDegree = 0 := by
      simpa only [natDegree_map] using natDegree_eq_zero_of_isUnit hp
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
    rw [eq_C_of_natDegree_eq_zero hdeg] at hp0 ⊢
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hp0))
  refine ⟨fun hu ↦ hf.not_isUnit (hu.map (mapRingHom φ)), fun a b hab ↦ ?_⟩
  have hmap : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  exact (hf.isUnit_or_isUnit hmap).imp hunit_of_map hunit_of_map

/-- If the image of $f \in K[X]$ under a field homomorphism $\varphi : K \to L$ is dynamically
stable over $L$, then $f$ is dynamically stable over $K$. -/
theorem IsDynamicallyStable.of_map (φ : K →+* L) {f : K[X]}
    (hf : (f.map φ).IsDynamicallyStable) : f.IsDynamicallyStable := by
  rw [isDynamicallyStable_iff]
  intro n
  exact irreducible_of_irreducible_map φ (by simpa only [map_polyIterate_local] using hf n)

private noncomputable def affineCompRingEquiv {a : K} (ha : a ≠ 0) (b : K) : K[X] ≃+* K[X] where
  toFun p := p.comp (C a * X + C b)
  invFun p := p.comp (C a⁻¹ * (X - C b))
  left_inv p := by
    dsimp only
    have hlin : (C a * X + C b).comp (C a⁻¹ * (X - C b)) = X := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    rw [comp_assoc, hlin, comp_X]
  right_inv p := by
    dsimp only
    have hlin : (C a⁻¹ * (X - C b)).comp (C a * X + C b) = X := by
      rw [mul_comp, C_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc,
        ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [comp_assoc, hlin, comp_X]
  map_mul' p q := mul_comp p q _
  map_add' _ _ := add_comp

/-- Over a field $K$, precomposing $f \in K[X]$ with an invertible affine polynomial $a X + b$
($a \neq 0$) preserves irreducibility in $K[X]$. -/
theorem irreducible_affine_comp_iff {a : K} (ha : a ≠ 0) (b : K) (f : K[X]) :
    Irreducible (f.comp (C a * X + C b)) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (affineCompRingEquiv ha b).toMulEquiv

/-- Over a field $K$, linear conjugation $f(X) \mapsto u^{-1} f(u X)$ for $u \neq 0$ preserves
irreducibility in $K[X]$. -/
theorem irreducible_C_inv_mul_comp_C_mul_X_iff {u : K} (hu : u ≠ 0) (f : K[X]) :
    Irreducible (C u⁻¹ * f.comp (C u * X)) ↔ Irreducible f := by
  have hunit : IsUnit (C u⁻¹ : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hu))
  have hassoc : Associated (f.comp (C u * X)) (C u⁻¹ * f.comp (C u * X)) :=
    ⟨hunit.unit, mul_comm _ _⟩
  have h0 : C u * X = C u * X + C (0 : K) := by simp
  rw [← hassoc.irreducible_iff, h0, irreducible_affine_comp_iff hu 0]

/-- Over a field $K$, the $n$-th iterate of $u^{-1} f(u X)$ ($u \neq 0$) equals
$u^{-1} f^{[n]}(u X)$. -/
theorem polyIterate_C_inv_mul_comp_C_mul_X (f : K[X]) {u : K} (hu : u ≠ 0) (n : ℕ) :
    (C u⁻¹ * f.comp (C u * X)).polyIterate n = C u⁻¹ * (f.polyIterate n).comp (C u * X) := by
  have hconj := polyIterate_affine_conj f (inv_ne_zero hu) 0 n
  have h1 : (C u⁻¹ * X + C (0 : K)).comp (f.comp (C (u⁻¹)⁻¹ * (X - C 0))) =
      C u⁻¹ * f.comp (C u * X) := by
    simp [inv_inv, mul_comp]
  have h2 : (C u⁻¹ * X + C (0 : K)).comp ((f.polyIterate n).comp (C (u⁻¹)⁻¹ * (X - C 0))) =
      C u⁻¹ * (f.polyIterate n).comp (C u * X) := by
    simp [inv_inv, mul_comp]
  rwa [h1, h2] at hconj

/-- Over a field $K$, for any $f \in K[X]$ and nonzero $u \in K^\times$, the linearly conjugated
polynomial $g(X) = u^{-1} f(u X)$ is dynamically stable if and only if $f$ is dynamically
stable. -/
theorem isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff (f : K[X]) {u : K} (hu : u ≠ 0) :
    (C u⁻¹ * f.comp (C u * X)).IsDynamicallyStable ↔ f.IsDynamicallyStable := by
  simp only [isDynamicallyStable_iff, polyIterate_C_inv_mul_comp_C_mul_X f hu,
    irreducible_C_inv_mul_comp_C_mul_X_iff hu]

/-- Over a field $K$, every iterate $f^{[n]}$ of a dynamically stable polynomial $f \in K[X]$ has
exact irreducible-factor count $1$. -/
theorem IsDynamicallyStable.irredFactorCount_polyIterate_eq_one {f : K[X]}
    (hf : f.IsDynamicallyStable) (n : ℕ) :
    (f.polyIterate n).irredFactorCount = 1 :=
  irredFactorCount_of_irreducible (hf.irreducible_polyIterate n)

/-- Over a field $K$, every dynamically stable polynomial $f \in K[X]$ satisfies eventual stability
at $0 \in \mathbb{P}^1(K)$ (`IsEventuallyStablePair f.natDegree f 1 (P1.finite 0)`). -/
theorem IsDynamicallyStable.isEventuallyStablePair_zero {f : K[X]}
    (hf : f.IsDynamicallyStable) :
    IsEventuallyStablePair f.natDegree f 1 (P1.finite 0) := by
  rw [isEventuallyStablePair_iff]
  refine ⟨1, fun n _ ↦ ?_⟩
  rw [iteratedPreimagePoly_one_right_finite le_rfl, map_zero, sub_zero,
    hf.irredFactorCount_polyIterate_eq_one n]

/-- Over any field $K$, every non-constant affine linear polynomial $a X + b$ ($a \neq 0$) is
dynamically stable. -/
theorem isDynamicallyStable_C_mul_X_add_C {a : K} (ha : a ≠ 0) (b : K) :
    (C a * X + C b).IsDynamicallyStable := by
  rw [isDynamicallyStable_iff]
  intro n
  have hdeg : ((C a * X + C b).polyIterate n).natDegree = 1 := by
    rw [natDegree_polyIterate, natDegree_add_C, natDegree_C_mul_X _ ha, one_pow]
  have hne0 : (C a * X + C b).polyIterate n ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hd1 : ((C a * X + C b).polyIterate n).degree = 1 := by
    rw [degree_eq_natDegree hne0, hdeg, Nat.cast_one]
  exact irreducible_of_degree_eq_one hd1

/-- Over any field $K$, the indeterminate $X \in K[X]$ is dynamically stable. -/
theorem isDynamicallyStable_X : (X : K[X]).IsDynamicallyStable := by
  simpa using isDynamicallyStable_C_mul_X_add_C (one_ne_zero : (1 : K) ≠ 0) 0

/-- Over any field $K$, the monomial $X^d \in K[X]$ is not dynamically stable whenever $2 \le d$. -/
theorem not_isDynamicallyStable_X_pow {d : ℕ} (hd : 2 ≤ d) :
    ¬ (X ^ d : K[X]).IsDynamicallyStable := by
  intro h
  have hirr : Irreducible (X ^ d : K[X]) := h.irreducible
  have hsplit : (X ^ d : K[X]) = X * X ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rcases hirr.isUnit_or_isUnit hsplit with hu | hu
  · exact not_isUnit_X hu
  · exact not_isUnit_X ((isUnit_pow_iff (by omega : d - 1 ≠ 0)).mp hu)

end Field

section Eisenstein

private lemma map_quotient_eq_X_pow_of_isEisensteinAt {R : Type*} [CommRing R] {𝓟 : Ideal R}
    {p : R[X]} (hp : p.IsEisensteinAt 𝓟) (hmon : p.Monic) :
    p.map (Ideal.Quotient.mk 𝓟) = X ^ p.natDegree := by
  ext i
  rw [coeff_map, coeff_X_pow]
  split_ifs with hi
  · subst hi
    rw [coeff_natDegree, hmon.leadingCoeff, map_one]
  · exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hp.coeff_mem hi)

private lemma eval_sub_coeff_zero_mem_sq_of_isEisensteinAt {R : Type*} [CommRing R] {𝓟 : Ideal R}
    {f : R[X]} (hf : f.IsEisensteinAt 𝓟) (hd : 2 ≤ f.natDegree) {b : R} (hbP : b ∈ 𝓟) :
    f.eval b - f.coeff 0 ∈ 𝓟 ^ 2 := by
  rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  refine Submodule.sum_mem (𝓟 ^ 2) fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rcases lt_or_eq_of_le (show j + 1 ≤ f.natDegree by omega) with hlt | heq
  · have hcj : f.coeff (j + 1) ∈ 𝓟 := hf.mem hlt
    have hbj : b ^ (j + 1) ∈ 𝓟 := Ideal.pow_mem_of_mem 𝓟 hbP _ (Nat.succ_pos j)
    rw [sq]
    exact Submodule.mul_mem_mul hcj hbj
  · rw [heq]
    have hb_pow : b ^ f.natDegree = b * b * b ^ (f.natDegree - 2) := by
      conv_lhs => rw [show f.natDegree = 2 + (f.natDegree - 2) by omega]
      rw [pow_add, sq]
    rw [hb_pow, sq]
    exact Ideal.mul_mem_left _ _
      (Ideal.mul_mem_right _ _ (Submodule.mul_mem_mul hbP hbP))

/-- **Odoni's Eisenstein Iteration Theorem**: over a commutative ring $R$, if $f \in R[X]$ is monic
of degree $d \ge 2$ and Eisenstein at a proper ideal $\mathcal{P} \subsetneq R$, then every positive
composition iterate $f^{[n]}$ ($n \ge 1$) is also Eisenstein at $\mathcal{P}$. -/
theorem IsEisensteinAt.polyIterate {R : Type*} [CommRing R] {𝓟 : Ideal R} {f : R[X]}
    (hf : f.IsEisensteinAt 𝓟) (hmon : f.Monic) (hd : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    (f.polyIterate n).IsEisensteinAt 𝓟 := by
  have htop : 𝓟 ≠ ⊤ := fun h ↦ hf.leading (h ▸ Submodule.mem_top)
  have : Nontrivial R :=
    not_subsingleton_iff_nontrivial.mp fun _ ↦ htop (Subsingleton.elim 𝓟 ⊤)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simpa only [zero_add, polyIterate_one] using hf
  | succ m ih =>
    set g := f.polyIterate (m + 1)
    have hg_pair := monic_polyIterate_and_natDegree hmon (by omega) (m + 1)
    have hg_mon : g.Monic := hg_pair.1
    have hg_deg : g.natDegree = f.natDegree ^ (m + 1) := hg_pair.2
    have hfg_mon : (f.polyIterate (m + 2)).Monic :=
      (monic_polyIterate_and_natDegree hmon (by omega) (m + 2)).1
    have hstep : f.polyIterate (m + 2) = f.comp g := polyIterate_succ f (m + 1)
    -- Step 1: Identify `(f.comp g).map (Ideal.Quotient.mk 𝓟)` as `X ^ (f.comp g).natDegree`.
    have hf_quot := map_quotient_eq_X_pow_of_isEisensteinAt hf hmon
    have hg_quot := map_quotient_eq_X_pow_of_isEisensteinAt ih hg_mon
    have hfg_deg : (f.comp g).natDegree = f.natDegree * g.natDegree := by
      apply natDegree_comp_eq_of_mul_ne_zero
      rw [hmon.leadingCoeff, hg_mon.leadingCoeff, one_pow, mul_one]
      exact one_ne_zero
    have hfg_quot : (f.comp g).map (Ideal.Quotient.mk 𝓟) = X ^ (f.comp g).natDegree := by
      rw [map_comp, hf_quot, hg_quot, X_pow_comp, ← pow_mul, mul_comm, hfg_deg]
    rw [hstep]
    refine (hstep ▸ hfg_mon).isEisensteinAt_of_mem_of_notMem htop (fun {i} hi ↦ ?_) ?_
    -- Step 2: Deduce that all non-leading coefficients of `f.comp g` belong to `𝓟`.
    · apply (Ideal.Quotient.eq_zero_iff_mem).mp
      have hci := congr_arg (fun p ↦ p.coeff i) hfg_quot
      rw [coeff_map, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim] at hci
      exact hci
    -- Step 3: Show `(f.comp g).coeff 0 ∉ 𝓟 ^ 2` via `f.eval (g.coeff 0) - f.coeff 0 ∈ 𝓟 ^ 2`.
    · have hc0 : (f.comp g).coeff 0 = f.eval (g.coeff 0) := by
        rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero]
      rw [hc0]
      have hbP : g.coeff 0 ∈ 𝓟 := ih.mem (by
        rw [hg_deg]
        exact Nat.one_le_pow (m + 1) f.natDegree (by omega))
      have hdiff_mem := eval_sub_coeff_zero_mem_sq_of_isEisensteinAt hf hd hbP
      intro hmem2
      apply hf.notMem
      have hsub := Submodule.sub_mem (𝓟 ^ 2) hmem2 hdiff_mem
      simpa only [sub_sub_cancel] using hsub

/-- Over an integral domain $R$, any monic polynomial $f \in R[X]$ of degree $d \ge 2$ that is
Eisenstein at a prime ideal $\mathcal{P}$ has irreducible iterates $f^{[n]}$ for all $n \ge 1$. -/
theorem IsEisensteinAt.irreducible_polyIterate_of_monic {R : Type*} [CommRing R] [IsDomain R]
    {𝓟 : Ideal R} (hprime : 𝓟.IsPrime) {f : R[X]} (hf : f.IsEisensteinAt 𝓟) (hmon : f.Monic)
    (hd : 2 ≤ f.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (f.polyIterate n) := by
  have heis := hf.polyIterate hmon hd hn
  have hmon_n : (f.polyIterate n).Monic := monic_polyIterate_local hmon (by omega) n
  have hdeg_pos : 0 < (f.polyIterate n).natDegree := by
    rw [natDegree_polyIterate]
    exact Nat.pos_of_ne_zero (pow_ne_zero n (by omega))
  exact heis.irreducible hprime hmon_n.isPrimitive hdeg_pos

/-- **Odoni's Eisenstein Stability Theorem over Fraction Fields**: over an integrally closed domain
$R$ (in particular, any unique factorization domain) with fraction field $K$, if $f \in R[X]$ is
monic of degree $d \ge 2$ and Eisenstein at a prime ideal $\mathcal{P} \triangleleft R$, then
$f$ mapped into $K[X]$ is dynamically stable over $K$. -/
theorem IsEisensteinAt.isDynamicallyStable_map_fractionRing {R K : Type*} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {𝓟 : Ideal R} (hprime : 𝓟.IsPrime) {f : R[X]} (hf : f.IsEisensteinAt 𝓟) (hmon : f.Monic)
    (hd : 2 ≤ f.natDegree) :
    (f.map (algebraMap R K)).IsDynamicallyStable := by
  rw [isDynamicallyStable_iff_forall_one_le]
  intro n hn
  rw [← map_polyIterate_local]
  have hmon_n : (f.polyIterate n).Monic := monic_polyIterate_local hmon (by omega) n
  exact (hmon_n.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (hf.irreducible_polyIterate_of_monic hprime hmon hd hn)

end Eisenstein

end Polynomial
