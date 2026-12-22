/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PaperLib.Algebra.Polynomial.Parity
public import TauCeti.LinearAlgebra.Charpoly.Projective

import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Anticommuting Endomorphisms, Characteristic-Polynomial Parity, and Odd-Rank Obstructions

This module develops the conjugation, characteristic-polynomial, trace, determinant, and
invertibility theory of anticommuting linear endomorphisms ($f \circ g = -(g \circ f)$,
equivalently $f * g + g * f = 0$ in $\mathrm{End}_R(M)$).

Over an arbitrary ring $R$, conjugating an endomorphism $f \in \mathrm{End}_R(M)$ by a linear
equivalence $e : M \simeq_R M$ anticommuting with $f$ negates $f$ and scales every power $f^k$ by
$(-1)^k$. Over a commutative ring $R$, this conjugation symmetry forces invariance under negation
and sign-reflection laws for both the reversed characteristic polynomial $P_f(X) = \det(1 - X f)$
on finitely generated projective modules (`LinearMap.projectiveCharpolyRev`) and the characteristic
polynomial $\chi_f(X)$ on finitely generated free modules (`LinearMap.charpoly`), yielding
$2$-torsion vanishing of opposite-parity coefficients and polynomial parity (`Polynomial.IsEven`,
`Polynomial.IsOdd`) over $2$-torsion-free rings.

For any anticommuting pair $(f, g)$ with $g$ bijective on a $K$-module $V$, the trace of $f$ (and
of every odd power $f^m$) is $2$-torsion regardless of the rank parity; when $V$ is free of odd
finite rank (`Odd (Module.finrank K V)` without requiring a separate `[Module.Finite K V]`
hypothesis), $2 \det(f) = 0$, forcing $\det(f) = 0$ and $\chi_f(0) = 0$ when $2$ is a unit or $K$
has no nonzero $2$-torsion, nontrivial kernel and zero eigenvalue over integral domains of
characteristic $\neq 2$, and non-bijectivity and non-invertibility over nontrivial commutative
rings in which $2$ is a unit or $2$-torsion vanishes. Concrete witnesses in even rank $2$ over
$\mathbb{Z}$, in characteristic $2$ on $\mathbb{Z}/2\mathbb{Z}$, and in odd rank $3$ over
$\mathbb{Q}$ demonstrate sharpness and non-vacuity. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LinearMap.anticommReflIntProd`, `LinearMap.anticommSwapIntProd`: concrete even-rank
  anticommuting $\mathbb{Z}$-linear involutions on $\mathbb{Z} \times \mathbb{Z}$.
* `LinearMap.anticommOddRankEndoRat`, `LinearMap.anticommOddRankAutoRat`: concrete odd-rank
  nonzero $\mathbb{Q}$-linear endomorphism and anticommuting automorphism on
  $(\mathbb{Q} \times \mathbb{Q}) \times \mathbb{Q}$.

## Main results

* `Module.End.comp_eq_neg_comp_iff_mul_add_mul_eq_zero`,
  `LinearEquiv.comp_comp_symm_eq_neg_of_comp_eq_neg_comp`,
  `LinearEquiv.symm_comp_comp_eq_neg_of_comp_eq_neg_comp`,
  `LinearEquiv.conjRingEquiv_eq_neg_of_comp_eq_neg_comp`,
  `LinearEquiv.symm_conjRingEquiv_eq_neg_of_comp_eq_neg_comp`,
  `LinearEquiv.conjRingEquiv_pow_of_comp_eq_neg_comp`: bridge between composition negation and
  additive anticommutation over general rings, together with conjugation negation and iterate sign
  laws via `LinearEquiv.conjRingEquiv`.
* `LinearEquiv.conj_eq_neg_of_comp_eq_neg_comp`,
  `LinearEquiv.symm_conj_eq_neg_of_comp_eq_neg_comp`,
  `LinearEquiv.conj_pow_of_comp_eq_neg_comp`,
  `LinearEquiv.conj_pow_eq_neg_of_comp_eq_neg_comp_of_odd`,
  `LinearEquiv.conj_pow_eq_self_of_comp_eq_neg_comp_of_even`: conjugation negation and iterate
  parity for `LinearEquiv.conj` over commutative rings.
* `Matrix.charpolyRev_neg`, `LinearMap.projectiveCharpolyRev_neg`,
  `LinearEquiv.projectiveCharpolyRev_conj`,
  `LinearMap.projectiveCharpolyRev_neg_eq_of_comp_eq_neg_comp`,
  `LinearMap.projectiveCharpolyRev_comp_neg_X_of_comp_eq_neg_comp`,
  `LinearMap.two_mul_coeff_projectiveCharpolyRev_eq_zero_of_comp_eq_neg_comp_of_odd`,
  `LinearMap.isEven_projectiveCharpolyRev_of_comp_eq_neg_comp`,
  `LinearMap.isEven_projectiveCharpolyRev_of_comp_eq_neg_comp'`: sign reflection and evenness of
  the reversed characteristic polynomial on finitely generated projective modules.
* `LinearMap.charpoly_neg_eq_of_comp_eq_neg_comp`,
  `LinearMap.charpoly_comp_neg_X_of_comp_eq_neg_comp`,
  `LinearMap.eval_charpoly_neg_of_comp_eq_neg_comp`,
  `LinearMap.two_mul_coeff_charpoly_eq_zero_of_comp_eq_neg_comp`,
  `LinearMap.coeff_charpoly_eq_zero_of_comp_eq_neg_comp`,
  `LinearMap.isEven_charpoly_of_comp_eq_neg_comp_of_even_finrank`,
  `LinearMap.exists_charpoly_eq_comp_X_sq_of_comp_eq_neg_comp_of_even_finrank`,
  `LinearMap.isOdd_charpoly_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.exists_charpoly_eq_X_mul_comp_X_sq_of_comp_eq_neg_comp_of_odd_finrank`: sign
  reflection, evaluation parity, coefficient torsion/vanishing, and even/odd polynomial parity of
  `LinearMap.charpoly` on finitely generated free modules.
* `LinearMap.two_mul_trace_pow_odd_eq_zero_of_comp_eq_neg_comp`,
  `LinearMap.two_mul_trace_eq_zero_of_comp_eq_neg_comp`,
  `LinearMap.trace_eq_zero_of_comp_eq_neg_comp`,
  `LinearMap.trace_eq_zero_of_comp_eq_neg_comp'`: universal trace $2$-torsion
  and trace vanishing for anticommuting endomorphisms.
* `LinearMap.two_mul_det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank'`,
  `LinearMap.eval_zero_charpoly_eq_zero_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.eval_zero_charpoly_eq_zero_of_comp_eq_neg_comp_of_odd_finrank'`,
  `LinearMap.bot_lt_ker_of_comp_eq_neg_comp_of_odd_finrank`,
  `Module.End.hasEigenvalue_zero_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.not_bijective_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.not_bijective_of_comp_eq_neg_comp_of_odd_finrank'`,
  `LinearMap.not_isUnit_of_comp_eq_neg_comp_of_odd_finrank`,
  `LinearMap.not_isUnit_of_comp_eq_neg_comp_of_odd_finrank'`: odd-rank
  determinant, kernel, eigenvalue, non-bijectivity, and non-invertibility obstructions.
* `LinearMap.exists_bijective_anticomm_even_finrank_intProd`,
  `LinearMap.exists_bijective_isUnit_anticomm_odd_finrank_zmodTwo`,
  `LinearMap.exists_ne_zero_anticomm_odd_finrank_rat`: concrete sharpness and non-vacuity
  witnesses in rank $2$ over $\mathbb{Z}$, rank $1$ over $\mathbb{Z}/2\mathbb{Z}$, and odd rank
  $3$ over $\mathbb{Q}$.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Elements of Mathematics, Springer-Verlag, Berlin, 1998
  (2nd printing 1989), ISBN 3-540-64243-9.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company, New York, 1984
  (original 1959).
* L. B. Drissi, S. Lounis, E. H. Saidi, *Higher order topological matter and fractional chiral
  states*, arXiv:2211.02362 (2022) (source licensed under CC BY 4.0).

## Tags

anticommuting endomorphisms, characteristic polynomial, trace, determinant, parity
-/

public section

open Polynomial Module

/-! ### 1. Conjugation negation and iterate parity over general and commutative rings -/

section AnticommutingConjugationRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma neg_pow_eq_neg_one_pow_zsmul {A : Type*} [Ring A] (a : A) (k : ℕ) :
    (-a) ^ k = (-1 : ℤ) ^ k • a ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_pow, hk.neg_one_pow, one_smul]
  · rw [hk.neg_pow, hk.neg_one_pow, neg_one_smul]

/-- Over any ring $R$, two module endomorphisms $f, g \in \mathrm{End}_R(M)$ satisfy
$f \circ g = -(g \circ f)$ if and only if $f * g + g * f = 0$ in $\mathrm{End}_R(M)$. -/
theorem Module.End.comp_eq_neg_comp_iff_mul_add_mul_eq_zero {f g : Module.End R M} :
    f ∘ₗ g = -(g ∘ₗ f) ↔ f * g + g * f = 0 := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, eq_neg_iff_add_eq_zero]

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with a linear equivalence
$e : M \simeq_R M$ ($f \circ e = -(e \circ f)$), then $e \circ f \circ e^{-1} = -f$. -/
theorem LinearEquiv.comp_comp_symm_eq_neg_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : M →ₗ[R] M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) :
    e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap = -f := by
  ext x
  have hx := LinearMap.congr_fun hanti (e.symm x)
  simp only [LinearMap.coe_comp, Function.comp_apply, coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.neg_apply] at hx
  simpa only [LinearMap.coe_comp, coe_toLinearMap, Function.comp_apply,
    LinearMap.neg_apply] using neg_eq_iff_eq_neg.mp hx.symm

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with a linear equivalence
$e : M \simeq_R M$ ($f \circ e = -(e \circ f)$), then $e^{-1} \circ f \circ e = -f$. -/
theorem LinearEquiv.symm_comp_comp_eq_neg_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : M →ₗ[R] M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) :
    e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap = -f := by
  ext x
  apply e.injective
  have hx := LinearMap.congr_fun hanti x
  simpa only [LinearMap.coe_comp, coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.neg_apply, map_neg] using hx

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$, then the
ring automorphism `e.conjRingEquiv` sends $f$ to $-f$. -/
theorem LinearEquiv.conjRingEquiv_eq_neg_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : Module.End R M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) :
    e.conjRingEquiv f = -f :=
  e.comp_comp_symm_eq_neg_of_comp_eq_neg_comp hanti

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$, then
`e.symm.conjRingEquiv` sends $f$ to $-f$. -/
theorem LinearEquiv.symm_conjRingEquiv_eq_neg_of_comp_eq_neg_comp (e : M ≃ₗ[R] M)
    {f : Module.End R M} (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) :
    e.symm.conjRingEquiv f = -f :=
  e.symm_comp_comp_eq_neg_of_comp_eq_neg_comp hanti

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$, then
`e.conjRingEquiv (f ^ k) = (-1 : ℤ) ^ k • f ^ k` for every $k \in \mathbb{N}$. -/
theorem LinearEquiv.conjRingEquiv_pow_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : Module.End R M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) (k : ℕ) :
    e.conjRingEquiv (f ^ k) = (-1 : ℤ) ^ k • f ^ k := by
  rw [map_pow, e.conjRingEquiv_eq_neg_of_comp_eq_neg_comp hanti, neg_pow_eq_neg_one_pow_zsmul]

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$, then
odd powers of $f$ are negated under `e.conjRingEquiv`. -/
theorem LinearEquiv.conjRingEquiv_pow_eq_neg_of_comp_eq_neg_comp_of_odd (e : M ≃ₗ[R] M)
    {f : Module.End R M} (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) {k : ℕ}
    (hk : Odd k) :
    e.conjRingEquiv (f ^ k) = -(f ^ k) := by
  rw [e.conjRingEquiv_pow_of_comp_eq_neg_comp hanti k, hk.neg_one_pow, neg_one_smul]

/-- Over any ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$, then
even powers of $f$ are fixed under `e.conjRingEquiv`. -/
theorem LinearEquiv.conjRingEquiv_pow_eq_self_of_comp_eq_neg_comp_of_even (e : M ≃ₗ[R] M)
    {f : Module.End R M} (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) {k : ℕ}
    (hk : Even k) :
    e.conjRingEquiv (f ^ k) = f ^ k := by
  rw [e.conjRingEquiv_pow_of_comp_eq_neg_comp hanti k, hk.neg_one_pow, one_smul]

end AnticommutingConjugationRing

section AnticommutingConjugationCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If a linear endomorphism $f \in \mathrm{End}_R(M)$ over a commutative ring $R$ anticommutes
with a linear equivalence $e : M \simeq_R M$ ($f \circ e = -(e \circ f)$), then conjugating $f$
by $e$ negates $f$: `e.conj f = -f`. -/
theorem LinearEquiv.conj_eq_neg_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : M →ₗ[R] M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) :
    e.conj f = -f :=
  e.comp_comp_symm_eq_neg_of_comp_eq_neg_comp hanti

/-- If a linear endomorphism $f \in \mathrm{End}_R(M)$ over a commutative ring $R$ anticommutes
with a linear equivalence $e : M \simeq_R M$ ($f \circ e = -(e \circ f)$), then conjugating $f$
by $e^{-1}$ negates $f$: `e.symm.conj f = -f`. -/
theorem LinearEquiv.symm_conj_eq_neg_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : M →ₗ[R] M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) :
    e.symm.conj f = -f :=
  e.symm_comp_comp_eq_neg_of_comp_eq_neg_comp hanti

/-- Over a commutative ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$,
then `e.conj (f ^ k) = (-1 : ℤ) ^ k • f ^ k` for every $k \in \mathbb{N}$. -/
theorem LinearEquiv.conj_pow_of_comp_eq_neg_comp (e : M ≃ₗ[R] M) {f : Module.End R M}
    (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) (k : ℕ) :
    e.conj (f ^ k) = (-1 : ℤ) ^ k • f ^ k :=
  e.conjRingEquiv_pow_of_comp_eq_neg_comp hanti k

/-- Over a commutative ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$,
then odd powers of $f$ are negated under conjugation by $e$: `e.conj (f ^ k) = -(f ^ k)`. -/
theorem LinearEquiv.conj_pow_eq_neg_of_comp_eq_neg_comp_of_odd (e : M ≃ₗ[R] M)
    {f : Module.End R M} (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) {k : ℕ}
    (hk : Odd k) :
    e.conj (f ^ k) = -(f ^ k) :=
  e.conjRingEquiv_pow_eq_neg_of_comp_eq_neg_comp_of_odd hanti hk

/-- Over a commutative ring $R$, if $f \in \mathrm{End}_R(M)$ anticommutes with $e : M \simeq_R M$,
then even powers of $f$ are fixed under conjugation by $e$: `e.conj (f ^ k) = f ^ k`. -/
theorem LinearEquiv.conj_pow_eq_self_of_comp_eq_neg_comp_of_even (e : M ≃ₗ[R] M)
    {f : Module.End R M} (hanti : f ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ f)) {k : ℕ}
    (hk : Even k) :
    e.conj (f ^ k) = f ^ k :=
  e.conjRingEquiv_pow_eq_self_of_comp_eq_neg_comp_of_even hanti hk

end AnticommutingConjugationCommRing

/-! ### 2. Reversed characteristic polynomial and characteristic polynomial parity -/

section MatrixCharpolyRevNeg

/-- The reversed characteristic polynomial $\det(1 - X A)$ of $-A$ is obtained from that of $A$ by
substituting $-X$: `(-A).charpolyRev = A.charpolyRev.comp (-X)`. -/
theorem Matrix.charpolyRev_neg {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) :
    (-A).charpolyRev = A.charpolyRev.comp (-X) := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

end MatrixCharpolyRevNeg

section ProjectiveCharpolyRevParity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]

/-- On a finitely generated projective $R$-module $M$, the reversed characteristic polynomial
$P_{-f}(X) = \det(1 + X f)$ of $-f$ equals $P_f(-X)$. -/
theorem LinearMap.projectiveCharpolyRev_neg (f : Module.End R M) :
    projectiveCharpolyRev (-f) = (projectiveCharpolyRev f).comp (-X) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun R (Fin n)) π σ h,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun R (Fin n)) π σ h,
    LinearMap.neg_comp, LinearMap.comp_neg, map_neg, Matrix.charpolyRev_neg]

/-- Conjugation invariance of `LinearMap.projectiveCharpolyRev` under any linear equivalence
$e : M \simeq_R N$ between finitely generated projective $R$-modules. -/
@[simp]
theorem LinearEquiv.projectiveCharpolyRev_conj {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N) (f : Module.End R M) :
    LinearMap.projectiveCharpolyRev (e.conj f) = LinearMap.projectiveCharpolyRev f := by
  simpa only [Polynomial.map_id] using
    LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id R) (θ' := RingHom.id R) e
      (g := e.conj f) (fun x ↦ by simp)

/-- On a finitely generated projective $R$-module $M$, if $f, g \in \mathrm{End}_R(M)$ anticommute
($f \circ g = -(g \circ f)$) and $g$ is bijective, then $P_{-f}(X) = P_f(X)$. -/
theorem LinearMap.projectiveCharpolyRev_neg_eq_of_comp_eq_neg_comp {f g : Module.End R M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    projectiveCharpolyRev (-f) = projectiveCharpolyRev f := by
  let e : M ≃ₗ[R] M := LinearEquiv.ofBijective g hg
  have he : e.toLinearMap = g := rfl
  rw [← e.conj_eq_neg_of_comp_eq_neg_comp (he.symm ▸ hanti), e.projectiveCharpolyRev_conj]

/-- On a finitely generated projective $R$-module $M$, if $f, g \in \mathrm{End}_R(M)$ anticommute
($f \circ g = -(g \circ f)$) and $g$ is bijective, then $P_f(-X) = P_f(X)$. -/
theorem LinearMap.projectiveCharpolyRev_comp_neg_X_of_comp_eq_neg_comp {f g : Module.End R M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    (projectiveCharpolyRev f).comp (-X) = projectiveCharpolyRev f := by
  rw [← projectiveCharpolyRev_neg, projectiveCharpolyRev_neg_eq_of_comp_eq_neg_comp hanti hg]

/-- On a finitely generated projective $R$-module $M$, if $f, g \in \mathrm{End}_R(M)$ anticommute
and $g$ is bijective, then every odd-degree coefficient of $P_f(X)$ is $2$-torsion. -/
theorem LinearMap.two_mul_coeff_projectiveCharpolyRev_eq_zero_of_comp_eq_neg_comp_of_odd
    {f g : Module.End R M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g)
    {k : ℕ} (hk : Odd k) :
    (2 : R) * (projectiveCharpolyRev f).coeff k = 0 := by
  have hc := congrArg (fun p ↦ p.coeff k)
    (projectiveCharpolyRev_comp_neg_X_of_comp_eq_neg_comp hanti hg)
  rw [Polynomial.comp_neg_X_coeff, hk.neg_one_pow, neg_one_mul] at hc
  linear_combination -hc

/-- On a finitely generated projective $R$-module $M$ over a ring $R$ with no nonzero $2$-torsion,
if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then $P_f(X)$ is an even
polynomial (`Polynomial.IsEven`). -/
theorem LinearMap.isEven_projectiveCharpolyRev_of_comp_eq_neg_comp
    (h2 : ∀ a : R, (2 : R) * a = 0 → a = 0) {f g : Module.End R M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    (projectiveCharpolyRev f).IsEven := fun _ hk ↦
  h2 _ (two_mul_coeff_projectiveCharpolyRev_eq_zero_of_comp_eq_neg_comp_of_odd hanti hg hk)

/-- On a finitely generated projective $R$-module $M$ over an $\mathbb{N}$-torsion-free commutative
ring $R$ (`[NoZeroSMulDivisors ℕ R]`), if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is
bijective, then $P_f(X)$ is an even polynomial (`Polynomial.IsEven`). -/
theorem LinearMap.isEven_projectiveCharpolyRev_of_comp_eq_neg_comp' [NoZeroSMulDivisors ℕ R]
    {f g : Module.End R M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    (projectiveCharpolyRev f).IsEven :=
  Polynomial.isEven_of_comp_neg_X (projectiveCharpolyRev_comp_neg_X_of_comp_eq_neg_comp hanti hg)

end ProjectiveCharpolyRevParity

section FreeCharpolyParity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- On a finitely generated free $R$-module $M$, if $f, g \in \mathrm{End}_R(M)$ anticommute
($f \circ g = -(g \circ f)$) and $g$ is bijective, then $-f$ and $f$ have the same characteristic
polynomial: $\chi_{-f} = \chi_f$. -/
theorem LinearMap.charpoly_neg_eq_of_comp_eq_neg_comp {f g : M →ₗ[R] M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    (-f).charpoly = f.charpoly := by
  let e : M ≃ₗ[R] M := LinearEquiv.ofBijective g hg
  have he : e.toLinearMap = g := rfl
  rw [← e.conj_eq_neg_of_comp_eq_neg_comp (he.symm ▸ hanti), e.charpoly_conj]

/-- On a finitely generated free $R$-module $M$ of rank $n = \mathrm{rank}_R(M)$, if
$f, g \in \mathrm{End}_R(M)$ anticommute ($f \circ g = -(g \circ f)$) and $g$ is bijective, then
$\chi_f(-X) = (-1)^n \chi_f(X)$. -/
theorem LinearMap.charpoly_comp_neg_X_of_comp_eq_neg_comp {f g : M →ₗ[R] M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    f.charpoly.comp (-X) = (-1) ^ Module.finrank R M * f.charpoly := by
  have hneg := LinearMap.charpoly_neg f
  rw [charpoly_neg_eq_of_comp_eq_neg_comp hanti hg] at hneg
  calc
    f.charpoly.comp (-X)
      = (-1) ^ Module.finrank R M * ((-1) ^ Module.finrank R M * f.charpoly.comp (-X)) := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1) ^ Module.finrank R M * f.charpoly := by rw [← hneg]

/-- On a finitely generated free $R$-module $M$, if $f, g \in \mathrm{End}_R(M)$ anticommute
($f \circ g = -(g \circ f)$) and $g$ is bijective, then $\chi_f(-t) = (-1)^{\mathrm{rank}_R(M)}
\chi_f(t)$ for every $t \in R$. -/
theorem LinearMap.eval_charpoly_neg_of_comp_eq_neg_comp {f g : M →ₗ[R] M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) (t : R) :
    f.charpoly.eval (-t) = (-1) ^ Module.finrank R M * f.charpoly.eval t := by
  have hcomp := congrArg (Polynomial.eval t)
    (charpoly_comp_neg_X_of_comp_eq_neg_comp hanti hg)
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one] using hcomp

/-- On a finitely generated free $R$-module $M$, if $f, g \in \mathrm{End}_R(M)$ anticommute and
$g$ is bijective, then $(2 : R) * (\chi_f)_k = 0$ for every degree $k \in \mathbb{N}$ whose parity
differs from `Module.finrank R M`. -/
theorem LinearMap.two_mul_coeff_charpoly_eq_zero_of_comp_eq_neg_comp {f g : M →ₗ[R] M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) {k : ℕ}
    (hpar : ¬ (Even k ↔ Even (Module.finrank R M))) :
    (2 : R) * f.charpoly.coeff k = 0 := by
  have hc := congrArg (fun p ↦ p.coeff k) (charpoly_comp_neg_X_of_comp_eq_neg_comp hanti hg)
  rw [Polynomial.comp_neg_X_coeff, ← C_1, ← C_neg, ← C_pow, coeff_C_mul] at hc
  rcases Nat.even_or_odd k with hk | hk <;>
    rcases Nat.even_or_odd (Module.finrank R M) with hn | hn
  · exact absurd (iff_of_true hk hn) hpar
  · rw [hk.neg_one_pow, hn.neg_one_pow, one_mul, neg_one_mul] at hc
    linear_combination hc
  · rw [hk.neg_one_pow, hn.neg_one_pow, neg_one_mul, one_mul] at hc
    linear_combination -hc
  · exact absurd (iff_of_false (Nat.not_even_iff_odd.mpr hk) (Nat.not_even_iff_odd.mpr hn)) hpar

/-- On a finitely generated free $R$-module $M$ over a ring $R$ with no nonzero $2$-torsion, if
$f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then $(\chi_f)_k = 0$ whenever $k$
and `Module.finrank R M` have opposite parity. -/
theorem LinearMap.coeff_charpoly_eq_zero_of_comp_eq_neg_comp
    (h2 : ∀ a : R, (2 : R) * a = 0 → a = 0) {f g : M →ₗ[R] M}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) {k : ℕ}
    (hpar : ¬ (Even k ↔ Even (Module.finrank R M))) :
    f.charpoly.coeff k = 0 :=
  h2 _ (two_mul_coeff_charpoly_eq_zero_of_comp_eq_neg_comp hanti hg hpar)

/-- On a finitely generated free $R$-module $M$ over an $\mathbb{N}$-torsion-free commutative ring
$R$ (`[NoZeroSMulDivisors ℕ R]`), if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is
bijective, then $(\chi_f)_k = 0$ whenever $k$ and `Module.finrank R M` have opposite parity. -/
theorem LinearMap.coeff_charpoly_eq_zero_of_comp_eq_neg_comp' [NoZeroSMulDivisors ℕ R]
    {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) {k : ℕ}
    (hpar : ¬ (Even k ↔ Even (Module.finrank R M))) :
    f.charpoly.coeff k = 0 := by
  refine coeff_charpoly_eq_zero_of_comp_eq_neg_comp (fun a ha ↦ ?_) hanti hg hpar
  have hsmul : (2 : ℕ) • a = 0 := by rwa [two_nsmul, ← two_mul]
  exact (smul_eq_zero.mp hsmul).resolve_left (by decide)

/-- On a finitely generated free $R$-module $M$ of even rank over a $2$-torsion-free commutative
ring $R$, if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then $\chi_f$ is an
even polynomial (`Polynomial.IsEven`). -/
theorem LinearMap.isEven_charpoly_of_comp_eq_neg_comp_of_even_finrank
    (h2 : ∀ a : R, (2 : R) * a = 0 → a = 0) (heven : Even (Module.finrank R M))
    {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    f.charpoly.IsEven := fun _ hk ↦
  coeff_charpoly_eq_zero_of_comp_eq_neg_comp h2 hanti hg fun hiff ↦
    Nat.not_even_iff_odd.mpr hk (hiff.mpr heven)

/-- On a finitely generated free $R$-module $M$ of even rank over an $\mathbb{N}$-torsion-free
commutative ring $R$, if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then
$\chi_f$ is an even polynomial (`Polynomial.IsEven`). -/
theorem LinearMap.isEven_charpoly_of_comp_eq_neg_comp_of_even_finrank' [NoZeroSMulDivisors ℕ R]
    (heven : Even (Module.finrank R M)) {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    f.charpoly.IsEven := by
  refine Polynomial.isEven_of_comp_neg_X ?_
  rw [charpoly_comp_neg_X_of_comp_eq_neg_comp hanti hg, heven.neg_one_pow, one_mul]

/-- On a finitely generated free $R$-module $M$ of even rank over a $2$-torsion-free commutative
ring $R$, if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then $\chi_f(X) =
r(X^2)$ for some $r \in R[X]$. -/
theorem LinearMap.exists_charpoly_eq_comp_X_sq_of_comp_eq_neg_comp_of_even_finrank
    (h2 : ∀ a : R, (2 : R) * a = 0 → a = 0) (heven : Even (Module.finrank R M))
    {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    ∃ r : R[X], f.charpoly = r.comp (X ^ 2) :=
  (isEven_charpoly_of_comp_eq_neg_comp_of_even_finrank h2 heven hanti hg).exists_eq_comp_X_sq

/-- On a finitely generated free $R$-module $M$ of odd rank over a $2$-torsion-free commutative
ring $R$, if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then $\chi_f$ is an
odd polynomial (`Polynomial.IsOdd`). -/
theorem LinearMap.isOdd_charpoly_of_comp_eq_neg_comp_of_odd_finrank
    (h2 : ∀ a : R, (2 : R) * a = 0 → a = 0) (hodd : Odd (Module.finrank R M))
    {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    f.charpoly.IsOdd := fun _ hk ↦
  coeff_charpoly_eq_zero_of_comp_eq_neg_comp h2 hanti hg fun hiff ↦
    Nat.not_even_iff_odd.mpr hodd (hiff.mp hk)

/-- On a finitely generated free $R$-module $M$ of odd rank over an $\mathbb{N}$-torsion-free
commutative ring $R$, if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then
$\chi_f$ is an odd polynomial (`Polynomial.IsOdd`). -/
theorem LinearMap.isOdd_charpoly_of_comp_eq_neg_comp_of_odd_finrank' [NoZeroSMulDivisors ℕ R]
    (hodd : Odd (Module.finrank R M)) {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    f.charpoly.IsOdd := by
  refine Polynomial.isOdd_of_comp_neg_X ?_
  rw [charpoly_comp_neg_X_of_comp_eq_neg_comp hanti hg, hodd.neg_one_pow, neg_one_mul]

/-- On a finitely generated free $R$-module $M$ of odd rank over a $2$-torsion-free commutative
ring $R$, if $f, g \in \mathrm{End}_R(M)$ anticommute and $g$ is bijective, then $\chi_f(X) =
X r(X^2)$ for some $r \in R[X]$. -/
theorem LinearMap.exists_charpoly_eq_X_mul_comp_X_sq_of_comp_eq_neg_comp_of_odd_finrank
    (h2 : ∀ a : R, (2 : R) * a = 0 → a = 0) (hodd : Odd (Module.finrank R M))
    {f g : M →ₗ[R] M} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    ∃ r : R[X], f.charpoly = X * r.comp (X ^ 2) :=
  (isOdd_charpoly_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg).exists_eq_X_mul_comp_X_sq

end FreeCharpolyParity

/-! ### 3. Universal trace torsion and odd-rank determinantal and invertibility obstructions -/

section TraceTorsion

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Regardless of the rank of $V$, if $f, g \in \mathrm{End}_K(V)$ anticommute
($f \circ g = -(g \circ f)$) and $g$ is bijective, then $2 \, \mathrm{tr}_K(f^m) = 0$ for every
odd exponent $m \in \mathbb{N}$. -/
theorem LinearMap.two_mul_trace_pow_odd_eq_zero_of_comp_eq_neg_comp {f g : Module.End K V}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) {m : ℕ} (hm : Odd m) :
    (2 : K) * LinearMap.trace K V (f ^ m) = 0 := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective g hg
  have he : e.toLinearMap = g := rfl
  have htr : LinearMap.trace K V (f ^ m) = -LinearMap.trace K V (f ^ m) := by
    calc
      LinearMap.trace K V (f ^ m) = LinearMap.trace K V (e.conj (f ^ m)) :=
        (LinearMap.trace_conj' (f ^ m) e).symm
      _ = LinearMap.trace K V (-(f ^ m)) := by
        rw [e.conj_pow_eq_neg_of_comp_eq_neg_comp_of_odd (he.symm ▸ hanti) hm]
      _ = -LinearMap.trace K V (f ^ m) := map_neg (LinearMap.trace K V) (f ^ m)
  linear_combination htr

/-- Regardless of the rank of $V$, if $f, g \in \mathrm{End}_K(V)$ anticommute
($f \circ g = -(g \circ f)$) and $g$ is bijective, then $2 \, \mathrm{tr}_K(f) = 0$ in $K$. -/
theorem LinearMap.two_mul_trace_eq_zero_of_comp_eq_neg_comp {f g : V →ₗ[K] V}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    (2 : K) * LinearMap.trace K V f = 0 := by
  simpa only [pow_one] using
    two_mul_trace_pow_odd_eq_zero_of_comp_eq_neg_comp (f := f) hanti hg odd_one

/-- Over a commutative ring $K$ in which $2 \in K^\times$ is a unit, if $f, g \in \mathrm{End}_K(V)$
anticommute and $g$ is bijective, then $\mathrm{tr}_K(f) = 0$. -/
theorem LinearMap.trace_eq_zero_of_comp_eq_neg_comp (h2 : IsUnit (2 : K)) {f g : V →ₗ[K] V}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    LinearMap.trace K V f = 0 :=
  h2.mul_right_eq_zero.mp (two_mul_trace_eq_zero_of_comp_eq_neg_comp hanti hg)

/-- Over a commutative ring $K$ with no nonzero $2$-torsion, if $f, g \in \mathrm{End}_K(V)$
anticommute and $g$ is bijective, then $\mathrm{tr}_K(f) = 0$. -/
theorem LinearMap.trace_eq_zero_of_comp_eq_neg_comp'
    (h2 : ∀ a : K, (2 : K) * a = 0 → a = 0) {f g : V →ₗ[K] V}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    LinearMap.trace K V f = 0 :=
  h2 _ (two_mul_trace_eq_zero_of_comp_eq_neg_comp hanti hg)

end TraceTorsion

section OddRankObstructions

/-- Over a commutative ring $K$, if $V$ is a free $K$-module of odd finite rank (`Module.finrank`
is odd, which automatically implies `Module.Finite K V`) and $f, g \in \mathrm{End}_K(V)$
anticommute ($f \circ g = -(g \circ f)$) with $g$ bijective, then $2 \det(f) = 0$. -/
theorem LinearMap.two_mul_det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*}
    [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V]
    (hodd : Odd (Module.finrank K V)) {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    (2 : K) * LinearMap.det f = 0 := by
  have hdet := congrArg LinearMap.det hanti
  rw [LinearMap.det_comp, ← neg_one_smul K, LinearMap.det_smul, LinearMap.det_comp,
    hodd.neg_one_pow, mul_comm (LinearMap.det g)] at hdet
  have h2eq : (2 : K) * LinearMap.det f * LinearMap.det g = 0 := by linear_combination hdet
  exact (LinearEquiv.ofBijective g hg).isUnit_det'.mul_left_eq_zero.mp h2eq

/-- Over a commutative ring $K$ in which $2 \in K^\times$ is a unit, if $V$ is a free $K$-module of
odd finite rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then
$\det(f) = 0$. -/
theorem LinearMap.det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [Module.Free K V] (h2 : IsUnit (2 : K))
    (hodd : Odd (Module.finrank K V)) {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    LinearMap.det f = 0 :=
  h2.mul_right_eq_zero.mp
    (two_mul_det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank hodd hanti hg)

/-- Over a commutative ring $K$ with no nonzero $2$-torsion, if $V$ is a free $K$-module of odd
finite rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then $\det(f) = 0$. -/
theorem LinearMap.det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank'
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V]
    (h2 : ∀ a : K, (2 : K) * a = 0 → a = 0) (hodd : Odd (Module.finrank K V))
    {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    LinearMap.det f = 0 :=
  h2 _ (two_mul_det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank hodd hanti hg)

/-- Over a commutative ring $K$ in which $2 \in K^\times$ is a unit, if $V$ is a finite free
$K$-module of odd rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then
$\chi_f(0) = 0$. -/
theorem LinearMap.eval_zero_charpoly_eq_zero_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*}
    [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    (h2 : IsUnit (2 : K)) (hodd : Odd (Module.finrank K V)) {f g : V →ₗ[K] V}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    f.charpoly.eval 0 = 0 := by
  rw [LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul K, LinearMap.det_smul,
    det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg, mul_zero]

/-- Over a commutative ring $K$ with no nonzero $2$-torsion, if $V$ is a finite free $K$-module of
odd rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then $\chi_f(0) = 0$. -/
theorem LinearMap.eval_zero_charpoly_eq_zero_of_comp_eq_neg_comp_of_odd_finrank'
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    (h2 : ∀ a : K, (2 : K) * a = 0 → a = 0) (hodd : Odd (Module.finrank K V))
    {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    f.charpoly.eval 0 = 0 := by
  rw [LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul K, LinearMap.det_smul,
    det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank' h2 hodd hanti hg, mul_zero]

/-- Over an integral domain $K$ with $2 \neq 0$, if $V$ is a free $K$-module of odd finite rank and
$f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then $\ker(f)$ is strictly larger than
the zero submodule. -/
theorem LinearMap.bot_lt_ker_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*} [CommRing K]
    [IsDomain K] [AddCommGroup V] [Module K V] [Module.Free K V] (h2 : (2 : K) ≠ 0)
    (hodd : Odd (Module.finrank K V)) {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    ⊥ < LinearMap.ker f := by
  have hdet : LinearMap.det f = 0 :=
    (mul_eq_zero.mp
      (two_mul_det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank hodd hanti hg)).resolve_left h2
  exact LinearMap.bot_lt_ker_of_det_eq_zero hdet

/-- Over an integral domain $K$ with $2 \neq 0$, if $V$ is a free $K$-module of odd finite rank and
$f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then $0$ is an eigenvalue of $f$
(`f.HasEigenvalue 0`). -/
theorem Module.End.hasEigenvalue_zero_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*}
    [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V] [Module.Free K V]
    (h2 : (2 : K) ≠ 0) (hodd : Odd (Module.finrank K V)) {f g : Module.End K V}
    (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    f.HasEigenvalue 0 := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero]
  exact (LinearMap.bot_lt_ker_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg).ne'

/-- Over a nontrivial commutative ring $K$ in which $2 \in K^\times$ is a unit, if $V$ is a free
$K$-module of odd finite rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then
$f$ is not bijective. -/
theorem LinearMap.not_bijective_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*} [CommRing K]
    [Nontrivial K] [AddCommGroup V] [Module K V] [Module.Free K V] (h2 : IsUnit (2 : K))
    (hodd : Odd (Module.finrank K V)) {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    ¬ Function.Bijective f := fun hf ↦
  (LinearEquiv.ofBijective f hf).isUnit_det'.ne_zero
    (det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg)

/-- Over a nontrivial commutative ring $K$ with no nonzero $2$-torsion, if $V$ is a free $K$-module
of odd finite rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then $f$ is not
bijective. -/
theorem LinearMap.not_bijective_of_comp_eq_neg_comp_of_odd_finrank'
    {K V : Type*} [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V] [Module.Free K V]
    (h2 : ∀ a : K, (2 : K) * a = 0 → a = 0) (hodd : Odd (Module.finrank K V))
    {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    ¬ Function.Bijective f := fun hf ↦
  (LinearEquiv.ofBijective f hf).isUnit_det'.ne_zero
    (det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank' h2 hodd hanti hg)

/-- Over a nontrivial commutative ring $K$ in which $2 \in K^\times$ is a unit, if $V$ is a free
$K$-module of odd finite rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then
$f$ is not a unit in $\mathrm{End}_K(V)$. -/
theorem LinearMap.not_isUnit_of_comp_eq_neg_comp_of_odd_finrank {K V : Type*} [CommRing K]
    [Nontrivial K] [AddCommGroup V] [Module K V] [Module.Free K V] (h2 : IsUnit (2 : K))
    (hodd : Odd (Module.finrank K V)) {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f))
    (hg : Function.Bijective g) :
    ¬ IsUnit f := by
  have : Module.Finite K V := Module.finite_of_finrank_pos hodd.pos
  rw [LinearMap.isUnit_iff_isUnit_det]
  intro hu
  exact hu.ne_zero (det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg)

/-- Over a nontrivial commutative ring $K$ with no nonzero $2$-torsion, if $V$ is a free $K$-module
of odd finite rank and $f, g \in \mathrm{End}_K(V)$ anticommute with $g$ bijective, then $f$ is not
a unit in $\mathrm{End}_K(V)$. -/
theorem LinearMap.not_isUnit_of_comp_eq_neg_comp_of_odd_finrank' {K V : Type*}
    [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V] [Module.Free K V]
    (h2 : ∀ a : K, (2 : K) * a = 0 → a = 0) (hodd : Odd (Module.finrank K V))
    {f g : V →ₗ[K] V} (hanti : f ∘ₗ g = -(g ∘ₗ f)) (hg : Function.Bijective g) :
    ¬ IsUnit f := by
  have : Module.Finite K V := Module.finite_of_finrank_pos hodd.pos
  rw [LinearMap.isUnit_iff_isUnit_det]
  intro hu
  exact hu.ne_zero
    (det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank' h2 hodd hanti hg)

end OddRankObstructions

/-! ### 4. Concrete sharpness and non-vacuity witnesses -/

section ConcreteWitnesses

namespace LinearMap

/-- The $\mathbb{Z}$-linear reflection $(x, y) \mapsto (x, -y)$ on $\mathbb{Z} \times \mathbb{Z}$,
serving as the even-rank sharpness witness in rank $2$. -/
@[expose] def anticommReflIntProd : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- Definitional expansion of `LinearMap.anticommReflIntProd`. -/
theorem anticommReflIntProd_def :
    anticommReflIntProd = LinearMap.prodMap LinearMap.id (-LinearMap.id) := rfl

/-- Evaluation formula for `LinearMap.anticommReflIntProd`. -/
@[simp, grind =]
theorem anticommReflIntProd_apply (p : ℤ × ℤ) :
    anticommReflIntProd p = (p.1, -p.2) := rfl

/-- The $\mathbb{Z}$-linear coordinate swap $(x, y) \mapsto (y, x)$ on $\mathbb{Z} \times
\mathbb{Z}$. -/
@[expose] def anticommSwapIntProd : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap

/-- Definitional expansion of `LinearMap.anticommSwapIntProd`. -/
theorem anticommSwapIntProd_def :
    anticommSwapIntProd = (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap := rfl

/-- Evaluation formula for `LinearMap.anticommSwapIntProd`. -/
@[simp, grind =]
theorem anticommSwapIntProd_apply (p : ℤ × ℤ) :
    anticommSwapIntProd p = (p.2, p.1) := rfl

/-- Even-rank sharpness on $\mathbb{Z} \times \mathbb{Z}$ (rank $2$): the involutions
$f(x, y) = (x, -y)$ and $g(x, y) = (y, x)$ satisfy $f \circ g = -(g \circ f)$, both $f$ and $g$
are bijective, $\det(f) = -1 \neq 0$, and $\chi_f(X) = X^2 - 1$. -/
theorem exists_bijective_anticomm_even_finrank_intProd :
    Even (Module.finrank ℤ (ℤ × ℤ)) ∧
      anticommReflIntProd ∘ₗ anticommSwapIntProd =
        -(anticommSwapIntProd ∘ₗ anticommReflIntProd) ∧
      Function.Bijective anticommReflIntProd ∧
      Function.Bijective anticommSwapIntProd ∧
      LinearMap.det anticommReflIntProd = -1 ∧
      anticommReflIntProd.charpoly = X ^ 2 - 1 := by
  let b := (Module.Basis.singleton Unit ℤ).prod (Module.Basis.singleton Unit ℤ)
  have hmat : LinearMap.toMatrix b b anticommReflIntProd =
      Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (1 : ℤ)) (fun _ : Unit ↦ (-1 : ℤ))) := by
    ext i j
    rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
      simp [b, anticommReflIntProd, LinearMap.toMatrix_apply]
  refine ⟨by simp, ?_, ?_, (LinearEquiv.prodComm ℤ ℤ ℤ).bijective, ?_, ?_⟩
  · ext <;> simp
  · refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ ?_, fun ⟨x, y⟩ ↦ ⟨(x, -y), by simp⟩⟩
    simp only [anticommReflIntProd_apply, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
    simp
  · rw [← LinearMap.charpoly_toMatrix anticommReflIntProd b, hmat, Matrix.charpoly_diagonal]
    simp only [Int.reduceNeg, eq_intCast, Fintype.prod_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Sum.elim_inl, Int.cast_one, Finset.prod_const, Finset.card_singleton,
      pow_one, Sum.elim_inr, Int.cast_neg, sub_neg_eq_add]
    ring

/-- Characteristic-$2$ sharpness in odd rank $1$ on $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`): the
identity endomorphisms $f = g = \mathrm{id}$ anticommute and are bijective units, showing that the
$2$-torsion / characteristic-$\neq 2$ hypotheses cannot be omitted in odd rank. -/
theorem exists_bijective_isUnit_anticomm_odd_finrank_zmodTwo :
    ∃ f g : Module.End (ZMod 2) (ZMod 2),
      Odd (Module.finrank (ZMod 2) (ZMod 2)) ∧
        f ∘ₗ g = -(g ∘ₗ f) ∧
        Function.Bijective f ∧
        Function.Bijective g ∧
        IsUnit f := by
  refine ⟨LinearMap.id, LinearMap.id, by simp, ?_, Function.bijective_id,
    Function.bijective_id, isUnit_one⟩
  have h0 : (2 : ZMod 2) = 0 := by decide
  refine LinearMap.ext fun x ↦ eq_neg_iff_add_eq_zero.mpr ?_
  calc
    (LinearMap.id ∘ₗ LinearMap.id) x + (LinearMap.id ∘ₗ LinearMap.id) x
      = x + x := rfl
    _ = (2 : ZMod 2) * x := (two_mul x).symm
    _ = 0 := by rw [h0, zero_mul]

/-- Nonzero $\mathbb{Q}$-linear endomorphism $((x, y), z) \mapsto ((x, -y), 0)$ on the odd-rank
space $(\mathbb{Q} \times \mathbb{Q}) \times \mathbb{Q}$ of dimension $3$. -/
@[expose] def anticommOddRankEndoRat : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] (ℚ × ℚ) × ℚ :=
  LinearMap.prodMap (LinearMap.prodMap LinearMap.id (-LinearMap.id)) 0

/-- Definitional expansion of `LinearMap.anticommOddRankEndoRat`. -/
theorem anticommOddRankEndoRat_def :
    anticommOddRankEndoRat =
      LinearMap.prodMap (LinearMap.prodMap LinearMap.id (-LinearMap.id)) 0 := rfl

/-- Evaluation formula for `LinearMap.anticommOddRankEndoRat`. -/
@[simp, grind =]
theorem anticommOddRankEndoRat_apply (v : (ℚ × ℚ) × ℚ) :
    anticommOddRankEndoRat v = ((v.1.1, -v.1.2), 0) := rfl

/-- Bijective $\mathbb{Q}$-linear involution $((x, y), z) \mapsto ((y, x), -z)$ on
$(\mathbb{Q} \times \mathbb{Q}) \times \mathbb{Q}$ anticommuting with
`LinearMap.anticommOddRankEndoRat`. -/
@[expose] def anticommOddRankAutoRat : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] (ℚ × ℚ) × ℚ :=
  LinearMap.prodMap (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (-LinearMap.id)

/-- Definitional expansion of `LinearMap.anticommOddRankAutoRat`. -/
theorem anticommOddRankAutoRat_def :
    anticommOddRankAutoRat =
      LinearMap.prodMap (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (-LinearMap.id) := rfl

/-- Evaluation formula for `LinearMap.anticommOddRankAutoRat`. -/
@[simp, grind =]
theorem anticommOddRankAutoRat_apply (v : (ℚ × ℚ) × ℚ) :
    anticommOddRankAutoRat v = ((v.1.2, v.1.1), -v.2) := rfl

/-- Active odd-rank non-vacuity witness on $(\mathbb{Q} \times \mathbb{Q}) \times \mathbb{Q}$
(dimension $3$): `anticommOddRankEndoRat` is nonzero and anticommutes with the bijective
automorphism `anticommOddRankAutoRat` while `IsUnit (2 : ℚ)` and `(2 : ℚ) ≠ 0`, simultaneously
activating all hypotheses of the odd-rank obstruction theorems (`det f = 0`, `⊥ < ker f`,
`¬ Bijective f`, `¬ IsUnit f`). -/
theorem exists_ne_zero_anticomm_odd_finrank_rat :
    ∃ f g : Module.End ℚ ((ℚ × ℚ) × ℚ),
      Odd (Module.finrank ℚ ((ℚ × ℚ) × ℚ)) ∧
        IsUnit (2 : ℚ) ∧
        f ≠ 0 ∧
        Function.Bijective g ∧
        f ∘ₗ g = -(g ∘ₗ f) ∧
        LinearMap.det f = 0 ∧
        ⊥ < LinearMap.ker f ∧
        ¬ Function.Bijective f ∧
        ¬ IsUnit f := by
  have hodd : Odd (Module.finrank ℚ ((ℚ × ℚ) × ℚ)) := ⟨1, by simp⟩
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hg : Function.Bijective anticommOddRankAutoRat := by
    refine ⟨fun ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h ↦ ?_,
      fun ⟨⟨x, y⟩, z⟩ ↦ ⟨((y, x), -z), by simp⟩⟩
    simp only [anticommOddRankAutoRat_apply, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2
  have hanti : anticommOddRankEndoRat ∘ₗ anticommOddRankAutoRat =
      -(anticommOddRankAutoRat ∘ₗ anticommOddRankEndoRat) := by
    ext <;> simp
  have hne : anticommOddRankEndoRat ≠ 0 := fun h ↦ by
    have h1 := LinearMap.congr_fun h ((1, 0), 0)
    norm_num at h1
  exact ⟨anticommOddRankEndoRat, anticommOddRankAutoRat, hodd, h2, hne, hg, hanti,
    det_eq_zero_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg,
    bot_lt_ker_of_comp_eq_neg_comp_of_odd_finrank (by norm_num) hodd hanti hg,
    not_bijective_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg,
    not_isUnit_of_comp_eq_neg_comp_of_odd_finrank h2 hodd hanti hg⟩

end LinearMap

end ConcreteWitnesses
