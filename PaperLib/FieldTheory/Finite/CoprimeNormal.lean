/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import PaperLib.FieldTheory.Finite.IrreducibleCount

/-!
# Coprime-Degree Base Change, Cyclotomic Normal Criterion, and Linearized Kernels

This module develops structural normal-basis, linearized-polynomial, and primitive-element
results for finite field extensions, building on `PaperLib.FieldTheory.Finite.NormalBasis`,
`PaperLib.FieldTheory.Finite.SubfieldLattice`,
`PaperLib.FieldTheory.Finite.LinearizedPolynomial`, and
`PaperLib.FieldTheory.Finite.IrreducibleCount`:

1. **Power-basis and normal-basis base change along coprime extensions**: if $M / F$ is a finite
   subextension of $L / F$ and $\beta \in L$ is algebraic over $F$ with
   $\gcd([M : F], \deg \minpoly_F(\beta)) = 1$, then $M$ and $F(\beta)$ are linearly disjoint over
   $F$, so $(1, \beta, \dots, \beta^{\deg \minpoly_F(\beta) - 1})$ remains $M$-linearly
   independent and $\minpoly_M(\beta)$ is the base-changed image of $\minpoly_F(\beta)$ of equal
   degree. Likewise, if $M, E \subseteq L$ are finite subextensions over a finite field $F$ with
   $\gcd([M : F], [E : F]) = 1$ and $\beta \in E$ is normal over $F$, then the $F$-Frobenius
   orbit $(\beta^{|F|^j})_{0 \le j < [E : F]}$ remains $M$-linearly independent in $L$ and $\beta$
   is a normal element of $(M \sqcup E) / M$.
2. **Products of normal elements in coprime-degree extensions**: if $M, E \subseteq L$ are finite
   subextensions over a finite field $F$ with $\gcd([M : F], [E : F]) = 1$, then
   $[M \sqcup E : F] = [M : F][E : F]$, and whenever $\alpha \in M$ and $\beta \in E$ are normal
   elements over $F$, their product $\alpha \beta$ is a normal element of $(M \sqcup E) / F$.
3. **Gao's cyclotomic criterion for normal elements**: if $\gamma \in E$ is a normal element of a
   finite field extension $E / F$ of degree $n = [E : F]$ and $\phi \in \mathrm{End}_F(E)$ is the
   $q$-power Frobenius endomorphism, then for every $P \in F[X]$, $P(\phi)(\gamma)$ is normal over
   $F$ if and only if $\gcd(P(X), X^n - 1) = 1$, and equivalently
   $\sum_{k=0}^{n-1} c_k \gamma^{q^k}$ is normal over $F$ if and only if
   $\gcd\bigl(\sum_{k=0}^{n-1} c_k X^k, X^n - 1\bigr) = 1$.
4. **Kernel dimension of $q$-linearized polynomials and primitive-generator lower bound**: for any
   nonzero $|F|$-linearized polynomial $\psi$ acting on an extension $E / F$, its root subspace has
   finite $F$-dimension $d$ satisfying $|F|^d \le \deg(\psi)$; moreover, every finite extension
   $E / F$ satisfies $|F|^{[E : F]} \le 2 \, |\{\alpha \in E : F(\alpha) = E\}|$.
5. **Concrete non-vacuity and separation witnesses**: explicit witnesses over $\mathbb{F}_2$,
   $\mathbb{F}_4$, $\mathbb{F}_8$, and $\mathbb{F}_{64}$.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `IntermediateField.linearIndependent_pow_of_coprime`,
  `IntermediateField.minpoly_of_coprime`,
  `IntermediateField.natDegree_minpoly_of_coprime`: power-basis linear independence and minimal
  polynomial invariance under coprime-degree base change.
- `FiniteField.IsNormalElement.linearIndependent_of_coprime`,
  `FiniteField.IsNormalElement.of_coprime`: preservation of Frobenius-orbit linear independence
  and normality under coprime-degree base change.
- `FiniteField.finrank_sup_eq_mul_of_coprime`,
  `FiniteField.IsNormalElement.mul_of_coprime`: compositum degree multiplicativity and normality of
  products in coprime-degree extensions.
- `FiniteField.isNormalElement_aeval_frobeniusLinearMap_iff`,
  `FiniteField.isNormalElement_sum_frobeniusOrbitTuple_iff`: Gao's cyclotomic coprimality
  criterion for normal elements.
- `Polynomial.IsQLinearized.natCard_pow_finrank_ker_le_natDegree`,
  `Polynomial.IsQLinearized.natCard_pow_finrank_ker_evalLinearMap_le`,
  `FiniteField.natCard_pow_finrank_ker_aeval_frobeniusLinearMap_le`: kernel-dimension bounds for
  nonzero $q$-linearized polynomials and Frobenius operator polynomials.
- `FiniteField.natCard_pow_le_two_mul_primitive`: universal lower bound on primitive field
  generators.

## References

- Dieter Blessenohl and Karsten Johnsen, *Eine Verschärfung des Satzes von der Normalbasis*,
  J. Algebra 103 (1986), no. 1, 141–159 (`doi:10.1016/0021-8693(86)90174-2`).
- Shuhong Gao and Hendrik W. Lenstra Jr., *Optimal normal bases*, Des. Codes Cryptogr. 2 (1992),
  no. 4, 315–323 (`doi:10.1007/bf00125200`).
- Dirk Hachenberger, *Finite Fields: Normal Bases and Completely Free Elements*, Springer, 1997
  (`doi:10.1007/978-1-4615-6269-6`, `ISBN 9781461378778`).
- Serge Lang, *Algebra*, Revised 3rd ed., Springer, 2002 (`doi:10.1007/978-1-4613-0041-0`,
  `ISBN 978-0-387-95385-4`).
- Rudolf Lidl and Harald Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, vol. 20, Cambridge University Press, 1997 (`doi:10.1017/cbo9780511525926`).
- Øystein Ore, *On a special class of polynomials*, Trans. Amer. Math. Soc. 35 (1933), no. 3,
  559–584 (`doi:10.1090/s0002-9947-1933-1501703-0`).
- Baofeng Wu and Zhuojun Liu, *Linearized polynomials over finite fields revisited*, Finite Fields
  Appl. 22 (2013), 79–100 (`doi:10.1016/j.ffa.2013.03.003`).
* Lukas Kölsch, Lucas Krompholz, Gohar M. Kyureghyan, *Factorization and irreducibility of
  composed products*, arXiv:2402.14613 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial
open Polynomial

/-! ### 1. Power-Basis and Normal-Basis Base Change Along Coprime Extensions -/

namespace IntermediateField

section CoprimeBaseChange

/-- If `M` is a finite-dimensional intermediate field of `L / F` and `β : L` is algebraic over
`F` with `Nat.Coprime (Module.finrank F M) (minpoly F β).natDegree`, then the power tuple
`(β ^ j)_{j < (minpoly F β).natDegree}` is `M`-linearly independent in `L`. -/
theorem linearIndependent_pow_of_coprime {F L : Type*} [Field F] [Field L] [Algebra F L]
    (M : IntermediateField F L) {β : L} (hβ : IsAlgebraic F β)
    (hcop : Nat.Coprime (Module.finrank F M) (minpoly F β).natDegree) :
    LinearIndependent M (fun j : Fin (minpoly F β).natDegree ↦ β ^ (j : ℕ)) := by
  have hint : IsIntegral F β := hβ.isIntegral
  have hdegE : Module.finrank F F⟮β⟯ = (minpoly F β).natDegree := adjoin.finrank hint
  have hld : M.LinearDisjoint F⟮β⟯ :=
    LinearDisjoint.of_finrank_coprime (hdegE ▸ hcop)
  have hli := hld.linearIndependent_right (adjoin.powerBasis hint).basis.linearIndependent
  have hli' : LinearIndependent M
      (fun j : Fin (adjoin.powerBasis hint).dim ↦ β ^ (j : ℕ)) := by
    have heq : (fun j : Fin (adjoin.powerBasis hint).dim ↦ β ^ (j : ℕ)) =
        F⟮β⟯.val ∘ (adjoin.powerBasis hint).basis := by
      ext j
      rw [Function.comp_apply, PowerBasis.basis_eq_pow, adjoin.powerBasis_gen,
        map_pow, coe_val, AdjoinSimple.coe_gen]
    rwa [heq]
  exact hli'.comp (finCongr (adjoin.powerBasis_dim hint).symm) (Equiv.injective _)

/-- Under the hypotheses of `IntermediateField.linearIndependent_pow_of_coprime`, the minimal
polynomial of `β` over `M` is the base-changed image of `minpoly F β` along `algebraMap F M`. -/
theorem minpoly_of_coprime {F L : Type*} [Field F] [Field L] [Algebra F L]
    (M : IntermediateField F L) {β : L} (hβ : IsAlgebraic F β)
    (hcop : Nat.Coprime (Module.finrank F M) (minpoly F β).natDegree) :
    minpoly M β = (minpoly F β).map (algebraMap F M) := by
  have hintF : IsIntegral F β := hβ.isIntegral
  have hintM : IsIntegral M β := hintF.tower_top
  have hmonF : (minpoly F β).Monic := minpoly.monic hintF
  have hmonM : (minpoly M β).Monic := minpoly.monic hintM
  have hmon_map : ((minpoly F β).map (algebraMap F M)).Monic := hmonF.map (algebraMap F M)
  have haeval : Polynomial.aeval β ((minpoly F β).map (algebraMap F M)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq F M L,
      ← Polynomial.aeval_def, minpoly.aeval]
  have hdvd : minpoly M β ∣ (minpoly F β).map (algebraMap F M) := minpoly.dvd M β haeval
  have hli := linearIndependent_pow_of_coprime M hβ hcop
  have hle : (minpoly F β).natDegree ≤ (minpoly M β).natDegree := by
    have hfinMβ : FiniteDimensional M M⟮β⟯ := adjoin.finiteDimensional hintM
    let f : Fin (minpoly F β).natDegree → M⟮β⟯ :=
      fun j ↦ ⟨β ^ (j : ℕ), Subalgebra.pow_mem _ (mem_adjoin_simple_self M β) _⟩
    have hcomp : M⟮β⟯.val.toLinearMap ∘ f =
        fun j : Fin (minpoly F β).natDegree ↦ β ^ (j : ℕ) := rfl
    have hli' : LinearIndependent M f :=
      LinearIndependent.of_comp M⟮β⟯.val.toLinearMap (hcomp ▸ hli)
    have hcard := hli'.fintype_card_le_finrank
    rwa [Fintype.card_fin, adjoin.finrank hintM] at hcard
  have hdeg_map : ((minpoly F β).map (algebraMap F M)).natDegree ≤ (minpoly M β).natDegree := by
    rw [Polynomial.natDegree_map]
    exact hle
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (p := minpoly M β) (q := (minpoly F β).map (algebraMap F M))
    hmonM hmon_map hdvd hdeg_map).symm

/-- Under the hypotheses of `IntermediateField.linearIndependent_pow_of_coprime`, the minimal
polynomial of `β` over `M` has the same degree as `minpoly F β`. -/
theorem natDegree_minpoly_of_coprime {F L : Type*} [Field F] [Field L] [Algebra F L]
    (M : IntermediateField F L) {β : L} (hβ : IsAlgebraic F β)
    (hcop : Nat.Coprime (Module.finrank F M) (minpoly F β).natDegree) :
    (minpoly M β).natDegree = (minpoly F β).natDegree := by
  rw [minpoly_of_coprime M hβ hcop, Polynomial.natDegree_map]

end CoprimeBaseChange

end IntermediateField

namespace FiniteField

section CoprimeBaseChange

private lemma mem_iff_pow_natCard_pow_finrank_of_finiteDimensional
    {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    (M : IntermediateField F L) [FiniteDimensional F M] (x : L) :
    x ∈ M ↔ x ^ Nat.card F ^ Module.finrank F M = x := by
  classical
  have _ : Finite M := Module.finite_of_finite F
  let _ : Fintype M := Fintype.ofFinite M
  have hcard : Nat.card F ^ Module.finrank F M = Fintype.card M := by
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := M), Nat.card_eq_fintype_card]
  rw [hcard]
  constructor
  · intro hx
    have hpow := congrArg (fun y : M ↦ (y : L)) (FiniteField.pow_card (⟨x, hx⟩ : M))
    rw [IntermediateField.coe_pow] at hpow
    exact hpow
  · intro hx
    set n := Fintype.card M
    have hn_gt : 1 < n := by
      have h : 1 < Nat.card M := Finite.one_lt_card
      rwa [Nat.card_eq_fintype_card] at h
    set p : L[X] := Polynomial.X ^ n - Polynomial.X
    have hp_deg : p.natDegree = n := by
      have h1 : (-Polynomial.X : L[X]).natDegree = 1 := by
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      have hn : (Polynomial.X ^ n : L[X]).natDegree = n := Polynomial.natDegree_X_pow n
      have hlt : (-Polynomial.X : L[X]).natDegree < (Polynomial.X ^ n : L[X]).natDegree := by
        rw [h1, hn]
        exact hn_gt
      have hadd := (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hn
      rwa [← sub_eq_add_neg] at hadd
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hp_deg
      omega
    let S : Finset L := Finset.univ.image (fun y : M ↦ (y : L))
    have hS_card : S.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext h), Finset.card_univ]
    have hsub : S ⊆ p.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      have hpow : (y : L) ^ n = (y : L) := by
        have h := congrArg (fun u : M ↦ (u : L)) (FiniteField.pow_card y)
        rwa [IntermediateField.coe_pow] at h
      simp [p, hpow]
    have hcard_le : p.roots.toFinset.card ≤ S.card := by
      rw [hS_card, ← hp_deg]
      exact (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
    have hSeq : S = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hx_mem : x ∈ S := by
      rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      simp [p, hx]
    rcases Finset.mem_image.mp hx_mem with ⟨y, _, rfl⟩
    exact y.property

private lemma pow_natCard_pow_mul_eq_self
    {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    (E : IntermediateField F L) [FiniteDimensional F E] {x : L} (hx : x ∈ E) (s : ℕ) :
    x ^ Nat.card F ^ (Module.finrank F E * s) = x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [mul_add, mul_one, pow_add, pow_mul, ih,
      (mem_iff_pow_natCard_pow_finrank_of_finiteDimensional E x).mp hx]

/-- If `M` and `E` are finite-dimensional intermediate fields of `L / F` over a finite field `F`
with `Nat.Coprime (Module.finrank F M) (Module.finrank F E)`, and `β : E` is normal over `F`, then
the `F`-Frobenius orbit `((β : L) ^ (Nat.card F) ^ j)_{j < Module.finrank F E}` is `M`-linearly
independent in `L`. -/
theorem IsNormalElement.linearIndependent_of_coprime
    {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {M E : IntermediateField F L}
    {β : E} (hβ : IsNormalElement F β)
    (hcop : Nat.Coprime (Module.finrank F M) (Module.finrank F E)) :
    LinearIndependent M
      (fun j : Fin (Module.finrank F E) ↦ (β : L) ^ (Nat.card F) ^ (j : ℕ)) := by
  have hld : M.LinearDisjoint E := IntermediateField.LinearDisjoint.of_finrank_coprime hcop
  rw [isNormalElement_def] at hβ
  have hli := hld.linearIndependent_right hβ
  have heq : (fun j : Fin (Module.finrank F E) ↦ (β : L) ^ (Nat.card F) ^ (j : ℕ)) =
      E.val ∘ frobeniusOrbitTuple F E (Module.finrank F E) β := by
    ext j
    simp [frobeniusOrbitTuple_apply, Nat.card_eq_fintype_card]
  rw [heq]
  exact hli

/-- For intermediate fields `M` and `E` of `L / F` with
`Nat.Coprime (Module.finrank F M) (Module.finrank F E)`, the degree of the compositum `M ⊔ E`
over `F` equals `Module.finrank F M * Module.finrank F E`. -/
theorem finrank_sup_eq_mul_of_coprime {F L : Type*} [Field F] [Field L] [Algebra F L]
    {M E : IntermediateField F L}
    (hcop : Nat.Coprime (Module.finrank F M) (Module.finrank F E)) :
    Module.finrank F ↥(M ⊔ E) = Module.finrank F M * Module.finrank F E :=
  (IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup

/-- If `M` and `E` are finite-dimensional intermediate fields of `L / F` over a finite field `F`
with `Nat.Coprime (Module.finrank F M) (Module.finrank F E)`, and `β : E` is a normal element of
`E / F`, then `β` (viewed in `M ⊔ E`) is a normal element of `(M ⊔ E) / M`. -/
theorem IsNormalElement.of_coprime
    {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {E : IntermediateField F L} {β : E} (hβ : IsNormalElement F β)
    (M : IntermediateField F L) [FiniteDimensional F M] [Fintype M] [FiniteDimensional F E]
    [Algebra M ↥(M ⊔ E)]
    (hcop : Nat.Coprime (Module.finrank F M) (Module.finrank F E)) :
    IsNormalElement M (⟨(β : L),
        (IntermediateField.inclusion le_sup_right β).property⟩ : ↥(M ⊔ E)) := by
  have : Finite F := Finite.of_fintype F
  have : Finite M := Finite.of_fintype M
  have : Finite E := Module.finite_of_finite F
  have : FiniteDimensional F ↥(M ⊔ E) := IntermediateField.finiteDimensional_sup M E
  have : Finite ↥(M ⊔ E) := Module.finite_of_finite F
  have : FiniteDimensional M ↥(M ⊔ E) := Module.Finite.of_finite
  set m := Module.finrank F M
  set n := Module.finrank F E
  set q := Nat.card F
  have hm_pos : 0 < m := Module.finrank_pos
  have hn_pos : 0 < n := Module.finrank_pos
  have hq_gt : 1 < q := Finite.one_lt_card
  -- Step 1: Compute the relative degree `[M ⊔ E : M] = n` via the tower law.
  have hsup_deg : Module.finrank F ↥(M ⊔ E) = m * n := finrank_sup_eq_mul_of_coprime hcop
  have hfinMK : Module.finrank M ↥(M ⊔ E) = n := by
    have h1 : Nat.card ↥(M ⊔ E) = q ^ (m * n) := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥(M ⊔ E)), hsup_deg]
    have h2 : Nat.card ↥(M ⊔ E) = q ^ (m * Module.finrank M ↥(M ⊔ E)) := by
      rw [Module.natCard_eq_pow_finrank (K := M) (V := ↥(M ⊔ E)),
        Module.natCard_eq_pow_finrank (K := F) (V := M), ← pow_mul]
    have hpow := Nat.pow_right_injective hq_gt (h2.symm.trans h1)
    exact Nat.eq_of_mul_eq_mul_left hm_pos hpow
  -- Step 2: Reindex the `M`-Frobenius orbit of `β` via the injective permutation `k ↦ (m * k) % n`.
  let σ : Fin (Module.finrank M ↥(M ⊔ E)) → Fin n :=
    fun k ↦ ⟨(m * (k : ℕ)) % n, Nat.mod_lt _ hn_pos⟩
  have hσ_inj : Function.Injective σ := by
    intro k₁ k₂ hk
    have hmodeq : Nat.ModEq n (m * (k₁ : ℕ)) (m * (k₂ : ℕ)) := congrArg Fin.val hk
    have hmodeq' : Nat.ModEq n (k₁ : ℕ) (k₂ : ℕ) :=
      hmodeq.cancel_left_of_coprime hcop.symm
    have hk₁ : (k₁ : ℕ) < n := hfinMK ▸ k₁.isLt
    have hk₂ : (k₂ : ℕ) < n := hfinMK ▸ k₂.isLt
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] using hmodeq')
  -- Step 3: Transport any `M`-linear relation in `M ⊔ E` back to `L` and apply base-changed linear
  -- independence of the `F`-Frobenius orbit of `β`.
  have hcardM : Fintype.card M = q ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M)]
  rw [isNormalElement_def, Fintype.linearIndependent_iff]
  intro c hc k
  have hcL : ∑ i : Fin (Module.finrank M ↥(M ⊔ E)),
      ((algebraMap M ↥(M ⊔ E) (c i) : ↥(M ⊔ E)) : L) *
        (β : L) ^ q ^ (σ i : ℕ) = 0 := by
    have hval := congrArg (fun x : ↥(M ⊔ E) ↦ (x : L)) hc
    rw [IntermediateField.coe_sum, IntermediateField.coe_zero] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, IntermediateField.coe_mul, frobeniusOrbitTuple_apply,
      IntermediateField.coe_pow]
    congr 1
    rw [hcardM, ← pow_mul]
    have hdiv : m * (i : ℕ) = n * ((m * (i : ℕ)) / n) + (σ i : ℕ) :=
      (Nat.div_add_mod (m * (i : ℕ)) n).symm
    rw [hdiv, pow_add, pow_mul, pow_natCard_pow_mul_eq_self E β.property]
  have hmemM : ∀ i, ((algebraMap M ↥(M ⊔ E) (c i) : ↥(M ⊔ E)) : L) ∈ M := by
    intro i
    rw [mem_iff_pow_natCard_pow_finrank_of_finiteDimensional M]
    have hpowM : (c i) ^ (q ^ m) = c i := by
      rw [← hcardM]
      exact FiniteField.pow_card (c i)
    let φ : M →+* L := (M ⊔ E).val.toRingHom.comp (algebraMap M ↥(M ⊔ E))
    change (φ (c i)) ^ (q ^ m) = φ (c i)
    rw [← map_pow, hpowM]
  let d : Fin (Module.finrank M ↥(M ⊔ E)) → M :=
    fun i ↦ ⟨((algebraMap M ↥(M ⊔ E) (c i) : ↥(M ⊔ E)) : L), hmemM i⟩
  have hsum_d : ∑ i : Fin (Module.finrank M ↥(M ⊔ E)),
      d i • ((β : L) ^ q ^ (σ i : ℕ)) = 0 := by
    rw [← hcL]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def]
    rfl
  have hli_comp : LinearIndependent M (fun i ↦ (β : L) ^ q ^ (σ i : ℕ)) :=
    (hβ.linearIndependent_of_coprime hcop).comp σ hσ_inj
  have hdk : d k = 0 := Fintype.linearIndependent_iff.mp hli_comp d hsum_d k
  have hval_k : ((algebraMap M ↥(M ⊔ E) (c k) : ↥(M ⊔ E)) : L) = 0 := congrArg Subtype.val hdk
  have hK_k : algebraMap M ↥(M ⊔ E) (c k) = 0 := Subtype.ext hval_k
  exact (algebraMap M ↥(M ⊔ E)).injective (hK_k.trans (map_zero _).symm)

end CoprimeBaseChange

/-! ### 2. Products of Normal Elements in Coprime-Degree Extensions -/

section CoprimeProduct

/-- If `M` and `E` are finite-dimensional intermediate fields of `L / F` over a finite field `F`
with `Nat.Coprime (Module.finrank F M) (Module.finrank F E)`, and `α : M` and `β : E` are normal
elements over `F`, then their product `α * β` in `M ⊔ E` is a normal element of
`(M ⊔ E) / F`. -/
theorem IsNormalElement.mul_of_coprime
    {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {M E : IntermediateField F L} [FiniteDimensional F M] [FiniteDimensional F E]
    {α : M} {β : E} (hα : IsNormalElement F α) (hβ : IsNormalElement F β)
    (hcop : Nat.Coprime (Module.finrank F M) (Module.finrank F E)) :
    IsNormalElement F
      (⟨(α : L) * (β : L),
        (M ⊔ E).mul_mem (IntermediateField.inclusion le_sup_left α).property
          (IntermediateField.inclusion le_sup_right β).property⟩ : ↥(M ⊔ E)) := by
  have : Finite F := Finite.of_fintype F
  set m := Module.finrank F M
  set n := Module.finrank F E
  have hm_pos : 0 < m := Module.finrank_pos
  have hn_pos : 0 < n := Module.finrank_pos
  have hsup : Module.finrank F ↥(M ⊔ E) = m * n := finrank_sup_eq_mul_of_coprime hcop
  let τ : Fin (Module.finrank F ↥(M ⊔ E)) → Fin m × Fin n :=
    fun k ↦ (⟨(k : ℕ) % m, Nat.mod_lt _ hm_pos⟩, ⟨(k : ℕ) % n, Nat.mod_lt _ hn_pos⟩)
  have hτ_inj : Function.Injective τ := by
    intro k₁ k₂ hk
    have hm_eq : Nat.ModEq m (k₁ : ℕ) (k₂ : ℕ) :=
      congrArg (fun p : Fin m × Fin n ↦ (p.1 : ℕ)) hk
    have hn_eq : Nat.ModEq n (k₁ : ℕ) (k₂ : ℕ) :=
      congrArg (fun p : Fin m × Fin n ↦ (p.2 : ℕ)) hk
    have hmn_eq : Nat.ModEq (m * n) (k₁ : ℕ) (k₂ : ℕ) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm_eq, hn_eq⟩
    have hk₁ : (k₁ : ℕ) < m * n := hsup ▸ k₁.isLt
    have hk₂ : (k₂ : ℕ) < m * n := hsup ▸ k₂.isLt
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] using hmn_eq)
  let γ : ↥(M ⊔ E) :=
    ⟨(α : L) * (β : L),
      (M ⊔ E).mul_mem (IntermediateField.inclusion le_sup_left α).property
        (IntermediateField.inclusion le_sup_right β).property⟩
  have hld : M.LinearDisjoint E := IntermediateField.LinearDisjoint.of_finrank_coprime hcop
  rw [isNormalElement_def] at hα hβ
  have hli_mul := hld.linearIndependent_mul hα hβ
  have hli_comp := hli_mul.comp τ hτ_inj
  have hcomp_eq : (fun k : Fin (Module.finrank F ↥(M ⊔ E)) ↦
      (frobeniusOrbitTuple F M m α (τ k).1 : L) * (frobeniusOrbitTuple F E n β (τ k).2 : L)) =
      (M ⊔ E).val.toLinearMap ∘
        frobeniusOrbitTuple F ↥(M ⊔ E) (Module.finrank F ↥(M ⊔ E)) γ := by
    ext k
    have hγ_coe : (γ : L) = (α : L) * (β : L) := rfl
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, IntermediateField.coe_val,
      frobeniusOrbitTuple_apply, IntermediateField.coe_pow, ← Nat.card_eq_fintype_card]
    rw [hγ_coe, mul_pow]
    have hdiv_m : (k : ℕ) = m * ((k : ℕ) / m) + (τ k).1.val := (Nat.div_add_mod (k : ℕ) m).symm
    have hdiv_n : (k : ℕ) = n * ((k : ℕ) / n) + (τ k).2.val := (Nat.div_add_mod (k : ℕ) n).symm
    congr 1
    · conv_rhs => rw [hdiv_m, pow_add, pow_mul, pow_natCard_pow_mul_eq_self M α.property]
    · conv_rhs => rw [hdiv_n, pow_add, pow_mul, pow_natCard_pow_mul_eq_self E β.property]
  rw [isNormalElement_def]
  exact LinearIndependent.of_comp (M ⊔ E).val.toLinearMap (hcomp_eq ▸ hli_comp)

end CoprimeProduct

/-! ### 3. Gao's Cyclotomic Criterion for Normal Elements -/

section CyclotomicCriterion

private lemma frobeniusOrbitTuple_aeval_frobeniusLinearMap
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (γ : E) (P : F[X]) :
    frobeniusOrbitTuple F E (Module.finrank F E)
        (Polynomial.aeval (frobeniusLinearMap F E) P γ) =
      (Polynomial.aeval (frobeniusLinearMap F E) P) ∘
        frobeniusOrbitTuple F E (Module.finrank F E) γ := by
  ext i
  simp only [Function.comp_apply, frobeniusOrbitTuple_def]
  have hcomm : (frobeniusLinearMap F E ^ (i : ℕ)) *
      Polynomial.aeval (frobeniusLinearMap F E) P =
      Polynomial.aeval (frobeniusLinearMap F E) P *
        (frobeniusLinearMap F E ^ (i : ℕ)) := by
    have hpow : frobeniusLinearMap F E ^ (i : ℕ) =
        Polynomial.aeval (frobeniusLinearMap F E) (Polynomial.X ^ (i : ℕ) : F[X]) := by
      simp
    rw [hpow, ← map_mul, ← map_mul, mul_comm]
  exact LinearMap.congr_fun hcomm γ

private lemma linearIndependent_comp_basis_iff_injective
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (b : Module.Basis (Fin n) F E) (T : Module.End F E) :
    LinearIndependent F (T ∘ b) ↔ Function.Injective T := by
  constructor
  · intro hli
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hsum : ∑ i : Fin n, b.repr x i • T (b i) = 0 := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr, hx]
    have hzero := Fintype.linearIndependent_iff.mp hli (b.repr x) hsum
    rw [Submodule.mem_bot, ← b.sum_repr x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_smul]
  · intro hinj
    exact b.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hinj)

private lemma injective_aeval_frobeniusLinearMap_iff_isCoprime
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (P : F[X]) :
    Function.Injective (Polynomial.aeval (frobeniusLinearMap F E) P) ↔
      IsCoprime P (Polynomial.X ^ Module.finrank F E - 1) := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  set φ := frobeniusLinearMap F E
  set n := Module.finrank F E
  set M : F[X] := Polynomial.X ^ n - 1
  have hn_pos : 0 < n := Module.finrank_pos
  have haevalM : Polynomial.aeval φ M = 0 := by
    rw [show M = Polynomial.X ^ n - 1 from rfl, ← minpoly_frobeniusLinearMap F E]
    exact minpoly.aeval F φ
  constructor
  · -- Step 1 (`⇒`): If `P(φ)` is injective, `D = gcd(P, X ^ n - 1)` must have degree `0`.
    intro hinj
    have hM0 : M ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn_pos 1
    have hM_deg : M.natDegree = n := by
      simpa [M] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
    set D := EuclideanDomain.gcd P M
    have hD0 : D ≠ 0 := ne_zero_of_dvd_ne_zero hM0 (EuclideanDomain.gcd_dvd_right P M)
    obtain ⟨Q, hPQ⟩ := EuclideanDomain.gcd_dvd_left P M
    obtain ⟨R, hMR⟩ := EuclideanDomain.gcd_dvd_right P M
    have hR0 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hMR
      exact hM0 hMR
    by_cases hD_deg : D.natDegree = 0
    · have hDc0 : D.coeff 0 ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hD0
        rwa [Polynomial.leadingCoeff, hD_deg] at hlc
      have hDeq : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hD_deg
      have hbez := EuclideanDomain.gcd_eq_gcd_ab P M
      change D = P * EuclideanDomain.gcdA P M + M * EuclideanDomain.gcdB P M at hbez
      refine ⟨Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdA P M,
        Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdB P M, ?_⟩
      calc
        Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdA P M * P +
            Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdB P M * M
          = Polynomial.C (D.coeff 0)⁻¹ *
              (P * EuclideanDomain.gcdA P M + M * EuclideanDomain.gcdB P M) := by ring
        _ = Polynomial.C (D.coeff 0)⁻¹ * D := by rw [← hbez]
        _ = Polynomial.C (D.coeff 0)⁻¹ * Polynomial.C (D.coeff 0) := by rw [← hDeq]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hDc0, map_one]
    · exfalso
      have hD_pos : 0 < D.natDegree := Nat.pos_of_ne_zero hD_deg
      have hdeg_sum : M.natDegree = D.natDegree + R.natDegree := by
        rw [hMR, Polynomial.natDegree_mul hD0 hR0]
      have hR_lt : R.natDegree < n := by omega
      have hR_ne : Polynomial.aeval φ R ≠ 0 := by
        intro hR_aeval
        have hdvd : minpoly F φ ∣ R := minpoly.dvd F φ hR_aeval
        rw [minpoly_frobeniusLinearMap F E] at hdvd
        have hle := Polynomial.natDegree_le_of_dvd hdvd hR0
        rw [hM_deg] at hle
        omega
      have hex : ∃ v : E, Polynomial.aeval φ R v ≠ 0 := by
        by_contra! hzero
        exact hR_ne (LinearMap.ext hzero)
      obtain ⟨v, hv⟩ := hex
      have hPv : Polynomial.aeval φ P (Polynomial.aeval φ R v) = 0 := by
        have hmul : P * R = Q * M := calc
          P * R = (D * Q) * R := by rw [← hPQ]
          _ = Q * (D * R) := by ring
          _ = Q * M := by rw [← hMR]
        change (Polynomial.aeval φ P * Polynomial.aeval φ R) v = 0
        rw [← map_mul, hmul, map_mul, haevalM, mul_zero, LinearMap.zero_apply]
      have h0 : Polynomial.aeval φ P (0 : E) = 0 := map_zero _
      exact hv (hinj (hPv.trans h0.symm))
  · -- Step 2 (`⇐`): Any Bézout relation `U * P + V * (X ^ n - 1) = 1` gives `U(φ) ∘ P(φ) = id`.
    rintro ⟨U, V, hUV⟩ x y hxy
    have hid : Polynomial.aeval φ U * Polynomial.aeval φ P = 1 := by
      have h1 := congrArg (Polynomial.aeval φ) hUV
      rw [map_add, map_mul, map_mul, haevalM, mul_zero, add_zero, map_one] at h1
      exact h1
    have hx : Polynomial.aeval φ U (Polynomial.aeval φ P x) = x :=
      LinearMap.congr_fun hid x
    have hy : Polynomial.aeval φ U (Polynomial.aeval φ P y) = y :=
      LinearMap.congr_fun hid y
    rw [← hx, ← hy, hxy]

/-- **Gao's Cyclotomic Criterion for Normal Elements (Operator Form)**: if `γ : E` is a normal
element of a finite field extension `E / F` of degree `n = Module.finrank F E`, then for any
`P : F[X]`, the element `Polynomial.aeval (frobeniusLinearMap F E) P γ` is normal over `F` if and
only if `IsCoprime P (Polynomial.X ^ Module.finrank F E - 1)`. -/
theorem isNormalElement_aeval_frobeniusLinearMap_iff
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {γ : E} (hγ : IsNormalElement F γ) (P : F[X]) :
    IsNormalElement F (Polynomial.aeval (frobeniusLinearMap F E) P γ) ↔
      IsCoprime P (Polynomial.X ^ Module.finrank F E - 1) := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [isNormalElement_def, frobeniusOrbitTuple_aeval_frobeniusLinearMap,
    ← hγ.coe_basis F,
    linearIndependent_comp_basis_iff_injective (hγ.basis F)
      (Polynomial.aeval (frobeniusLinearMap F E) P),
    injective_aeval_frobeniusLinearMap_iff_isCoprime]

/-- **Gao's Cyclotomic Criterion for Normal Elements (Frobenius-Orbit Form)**: if `γ : E` is a
normal element of a finite field extension `E / F` of degree `n = Module.finrank F E`, then for
any `c : Fin (Module.finrank F E) → F`, the linear combination
`∑ k : Fin n, c k • frobeniusOrbitTuple F E n γ k` is normal over `F` if and only if
`IsCoprime (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) (Polynomial.X ^ n - 1)`.
-/
theorem isNormalElement_sum_frobeniusOrbitTuple_iff
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {γ : E} (hγ : IsNormalElement F γ) (c : Fin (Module.finrank F E) → F) :
    IsNormalElement F
        (∑ k : Fin (Module.finrank F E),
          c k • frobeniusOrbitTuple F E (Module.finrank F E) γ k) ↔
      IsCoprime
        (∑ k : Fin (Module.finrank F E), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
        (Polynomial.X ^ Module.finrank F E - 1) := by
  rw [sum_fin_smul_frobeniusOrbitTuple_eq_aeval]
  exact isNormalElement_aeval_frobeniusLinearMap_iff hγ _

end CyclotomicCriterion

end FiniteField

/-! ### 4. Kernel Dimension of $q$-Linearized Polynomials and Primitive Generators -/

namespace Polynomial

section LinearizedKernelBound

/-- If `ψ : E[X]` is nonzero and `Nat.card F`-linearized over a finite field `F` inside a field
extension `E / F`, then the kernel of `hψ.evalLinearMap : E →ₗ[F] E` is finite-dimensional over
`F` and satisfies
`Nat.card F ^ Module.finrank F (LinearMap.ker hψ.evalLinearMap) ≤ ψ.natDegree`. -/
theorem IsQLinearized.natCard_pow_finrank_ker_evalLinearMap_le
    {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {ψ : E[X]} (hψ0 : ψ ≠ 0) (hψ : ψ.IsQLinearized (Nat.card F)) :
    FiniteDimensional F (LinearMap.ker hψ.evalLinearMap) ∧
      Nat.card F ^ Module.finrank F (LinearMap.ker hψ.evalLinearMap) ≤ ψ.natDegree := by
  classical
  let K := LinearMap.ker hψ.evalLinearMap
  let f : K → ψ.roots.toFinset := fun x ↦ ⟨(x : E), by
    rw [Multiset.mem_toFinset, mem_roots hψ0, IsRoot.def]
    exact hψ.mem_rootSubmodule.mp x.property⟩
  have hf_inj : Function.Injective f :=
    fun x y h ↦ Subtype.ext (congrArg (fun z : ψ.roots.toFinset ↦ (z : E)) h)
  have hfin : Finite K := Finite.of_injective f hf_inj
  have hfd : FiniteDimensional F K := Module.Finite.of_finite
  refine ⟨hfd, ?_⟩
  rw [← Module.natCard_eq_pow_finrank (K := F) (V := K)]
  have hle : Nat.card K ≤ ψ.roots.toFinset.card := by
    let _ : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe ψ.roots.toFinset]
    exact Fintype.card_le_of_injective f hf_inj
  exact hle.trans ((Multiset.toFinset_card_le ψ.roots).trans (card_roots' ψ))

/-- If `ψ : F[X]` is nonzero and `Nat.card F`-linearized over a finite field `F` and `E / F` is
any field extension, then the kernel of `(hψ.map (algebraMap F E)).evalLinearMap : E →ₗ[F] E` is
finite-dimensional over `F` and satisfies
`Nat.card F ^ Module.finrank F (LinearMap.ker (hψ.map (algebraMap F E)).evalLinearMap)`
is at most `ψ.natDegree`. -/
theorem IsQLinearized.natCard_pow_finrank_ker_le_natDegree
    {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {ψ : F[X]} (hψ0 : ψ ≠ 0) (hψ : ψ.IsQLinearized (Nat.card F)) :
    FiniteDimensional F (LinearMap.ker (hψ.map (algebraMap F E)).evalLinearMap) ∧
      Nat.card F ^ Module.finrank F
        (LinearMap.ker (hψ.map (algebraMap F E)).evalLinearMap) ≤ ψ.natDegree := by
  have hmap0 : ψ.map (algebraMap F E) ≠ 0 := Polynomial.map_ne_zero hψ0
  have h := (hψ.map (algebraMap F E)).natCard_pow_finrank_ker_evalLinearMap_le hmap0
  rwa [Polynomial.natDegree_map] at h

end LinearizedKernelBound

end Polynomial

namespace FiniteField

section OperatorKernelAndPrimitiveBound

/-- For any nonzero polynomial `f : F[X]` over a finite field `F` and any field extension `E / F`,
the kernel of the Frobenius operator `Polynomial.aeval (frobeniusLinearMap F E) f : E →ₗ[F] E` is
finite-dimensional over `F` and satisfies
`Nat.card F ^ Module.finrank F (LinearMap.ker (Polynomial.aeval (frobeniusLinearMap F E) f))`
is at most `Nat.card F ^ f.natDegree`. -/
theorem natCard_pow_finrank_ker_aeval_frobeniusLinearMap_le
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {f : F[X]} (hf : f ≠ 0) :
    FiniteDimensional F (LinearMap.ker (Polynomial.aeval (frobeniusLinearMap F E) f)) ∧
      Nat.card F ^ Module.finrank F
        (LinearMap.ker (Polynomial.aeval (frobeniusLinearMap F E) f)) ≤
          Nat.card F ^ f.natDegree := by
  have : Finite F := Finite.of_fintype F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  set ψ := Polynomial.qLinearizedMap F (Nat.card F) f
  have hψ0 : ψ ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hf
  have hψ : ψ.IsQLinearized (Nat.card F) := Polynomial.isQLinearized_qLinearizedMap (Nat.card F) f
  have hker_eq : LinearMap.ker (Polynomial.aeval (frobeniusLinearMap F E) f) =
      LinearMap.ker (hψ.map (algebraMap F E)).evalLinearMap := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Polynomial.IsQLinearized.evalLinearMap_apply,
      Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_qLinearizedMap_natCard_eq_frobeniusAlgHom, ← frobeniusLinearMap_def]
  rw [hker_eq, ← Polynomial.natDegree_qLinearizedMap hq hf]
  exact hψ.natCard_pow_finrank_ker_le_natDegree hψ0

/-- **Universal Lower Bound on Primitive Field Generators**: for any field extension `E / F` with
`E` finite, `Nat.card F ^ Module.finrank F E` is at most
`2 * Nat.card {α : E // IntermediateField.adjoin F {α} = ⊤}`. -/
theorem natCard_pow_le_two_mul_primitive
    (F E : Type*) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E] :
    Nat.card F ^ Module.finrank F E ≤
      2 * Nat.card {α : E // IntermediateField.adjoin F {α} = ⊤} := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [natCard_adjoin_simple_eq_top F E, ← mul_assoc]
  exact Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F Module.finrank_pos

end OperatorKernelAndPrimitiveBound

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness over `ZMod 2`: inside `GaloisField 2 6`, the intermediate fields of
degrees `2` and `3` have coprime degrees, compositum of degree `6`, and admit normal elements
whose product is normal over `ZMod 2` and whose degree-`3` generator remains normal over the
quadratic intermediate field. -/
theorem exists_coprime_normal_base_change_and_mul_witness_zmod_two :
    ∃ (M E : IntermediateField (ZMod 2) (GaloisField 2 6))
      (_ : FiniteDimensional (ZMod 2) M) (_ : FiniteDimensional (ZMod 2) E),
      Module.finrank (ZMod 2) M = 2 ∧
      Module.finrank (ZMod 2) E = 3 ∧
      Module.finrank (ZMod 2) ↥(M ⊔ E) = 6 ∧
      ∃ (α : M) (β : E),
        IsNormalElement (ZMod 2) α ∧
        IsNormalElement (ZMod 2) β ∧
        IsNormalElement (ZMod 2)
          (⟨(α : GaloisField 2 6) * (β : GaloisField 2 6),
            (M ⊔ E).mul_mem (IntermediateField.inclusion le_sup_left α).property
              (IntermediateField.inclusion le_sup_right β).property⟩ : ↥(M ⊔ E)) ∧
        ∀ [Fintype M] [Algebra M ↥(M ⊔ E)],
          IsNormalElement M
            (⟨(β : GaloisField 2 6),
              (IntermediateField.inclusion le_sup_right β).property⟩ : ↥(M ⊔ E)) := by
  let L := GaloisField 2 6
  let M : IntermediateField (ZMod 2) L := IntermediateField.frobeniusPow (ZMod 2) L 2
  let E : IntermediateField (ZMod 2) L := IntermediateField.frobeniusPow (ZMod 2) L 3
  have hfinL : FiniteDimensional (ZMod 2) L := Module.Finite.of_finite
  have hfinM : FiniteDimensional (ZMod 2) M := inferInstance
  have hfinE : FiniteDimensional (ZMod 2) E := inferInstance
  have hdegL : Module.finrank (ZMod 2) L = 6 := GaloisField.finrank 2 (by decide)
  have hdegM : Module.finrank (ZMod 2) M = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hdegL]; decide)
  have hdegE : Module.finrank (ZMod 2) E = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hdegL]; decide)
  have hcop : Nat.Coprime (Module.finrank (ZMod 2) M) (Module.finrank (ZMod 2) E) := by
    rw [hdegM, hdegE]
    decide
  have hsup : Module.finrank (ZMod 2) ↥(M ⊔ E) = 6 := by
    rw [finrank_sup_eq_mul_of_coprime hcop, hdegM, hdegE]
  obtain ⟨α, hα⟩ := exists_isNormalElement (ZMod 2) M
  obtain ⟨β, hβ⟩ := exists_isNormalElement (ZMod 2) E
  exact ⟨M, E, hfinM, hfinE, hdegM, hdegE, hsup, α, β, hα, hβ,
    hα.mul_of_coprime hβ hcop, fun [Fintype M] [Algebra M ↥(M ⊔ E)] ↦ hβ.of_coprime M hcop⟩

/-- Concrete separation witness for Gao's cyclotomic criterion over `ZMod 2`: for any normal
element `γ` of `GaloisField 2 3` over `ZMod 2`, applying
`frobeniusLinearMap (ZMod 2) (GaloisField 2 3)` (`P = X`, coprime to `X ^ 3 - 1`) yields a
normal element, whereas applying `frobeniusLinearMap (ZMod 2) (GaloisField 2 3) - 1`
(`P = X - 1`, dividing `X ^ 3 - 1`) yields a non-normal element. -/
theorem exists_gao_cyclotomic_normal_and_not_normal_witness_zmod_two :
    ∃ γ : GaloisField 2 3,
      IsNormalElement (ZMod 2) γ ∧
      IsNormalElement (ZMod 2)
        (Polynomial.aeval (frobeniusLinearMap (ZMod 2) (GaloisField 2 3))
          (Polynomial.X : (ZMod 2)[X]) γ) ∧
      ¬ IsNormalElement (ZMod 2)
        (Polynomial.aeval (frobeniusLinearMap (ZMod 2) (GaloisField 2 3))
          (Polynomial.X - 1 : (ZMod 2)[X]) γ) := by
  obtain ⟨γ, hγ⟩ := exists_isNormalElement (ZMod 2) (GaloisField 2 3)
  have hdeg : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  refine ⟨γ, hγ, ?_, ?_⟩
  · rw [isNormalElement_aeval_frobeniusLinearMap_iff hγ, hdeg]
    refine ⟨-Polynomial.X ^ 2, 1, ?_⟩
    have hneg : (-1 : (ZMod 2)[X]) = 1 := by
      rw [← map_one Polynomial.C, ← map_neg]
      rfl
    calc
      (-Polynomial.X ^ 2) * Polynomial.X + 1 * (Polynomial.X ^ 3 - 1)
        = (-1 : (ZMod 2)[X]) := by ring
      _ = 1 := hneg
  · rw [isNormalElement_aeval_frobeniusLinearMap_iff hγ, hdeg]
    intro hcop
    have hdvd : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ Polynomial.X ^ 3 - 1 := by
      refine ⟨Polynomial.X ^ 2 + Polynomial.X + 1, ?_⟩
      ring
    have hunit : IsUnit (Polynomial.X - 1 : (ZMod 2)[X]) :=
      hcop.isUnit_of_dvd' dvd_rfl hdvd
    have hdeg_unit := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg_one : (Polynomial.X - 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ZMod 2)
    omega

/-- Concrete kernel-dimension and primitive-generator sharpness witnesses over `ZMod 2`:
on `GaloisField 2 2`, the `2`-linearized polynomial `X ^ 2 + X` has `1`-dimensional root kernel
(`2 ^ 1 ≤ 2`), and the primitive-generator lower bound is tight (`2 ^ 2 = 2 * 2`). -/
theorem linearized_ker_and_primitive_sharpness_witness_zmod_two :
    let ψ : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X
    have hψ : ψ.IsQLinearized (Nat.card (ZMod 2)) := by
      rw [Nat.card_zmod]
      exact (Polynomial.IsQLinearized.X_pow 2 1).add (Polynomial.IsQLinearized.X 2)
    Module.finrank (ZMod 2)
        (LinearMap.ker (hψ.map (algebraMap (ZMod 2) (GaloisField 2 2))).evalLinearMap) = 1 ∧
      Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (GaloisField 2 2) =
        2 * Nat.card {α : GaloisField 2 2 // IntermediateField.adjoin (ZMod 2) {α} = ⊤} := by
  intro ψ hψ
  have hψ0 : ψ ≠ 0 := by
    intro h
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h
    simp [ψ] at hc
  have hbound := (hψ.natCard_pow_finrank_ker_le_natDegree (E := GaloisField 2 2) hψ0).2
  have hdeg_ψ : ψ.natDegree = 2 := by
    have h2 : (Polynomial.X ^ 2 : (ZMod 2)[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have h1 : (Polynomial.X : (ZMod 2)[X]).natDegree = 1 := Polynomial.natDegree_X
    have hlt :
        (Polynomial.X : (ZMod 2)[X]).natDegree <
          (Polynomial.X ^ 2 : (ZMod 2)[X]).natDegree := by
      rw [h1, h2]
      decide
    dsimp [ψ]
    exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans h2
  have h1_mem : (1 : GaloisField 2 2) ∈
      LinearMap.ker (hψ.map (algebraMap (ZMod 2) (GaloisField 2 2))).evalLinearMap := by
    rw [LinearMap.mem_ker, Polynomial.IsQLinearized.evalLinearMap_apply]
    simp only [ψ, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, one_pow]
    exact CharTwo.add_self_eq_zero (1 : GaloisField 2 2)
  have hker_pos : 0 < Module.finrank (ZMod 2)
      (LinearMap.ker (hψ.map (algebraMap (ZMod 2) (GaloisField 2 2))).evalLinearMap) := by
    have _ : Nontrivial
        (LinearMap.ker (hψ.map (algebraMap (ZMod 2) (GaloisField 2 2))).evalLinearMap) :=
      ⟨⟨⟨1, h1_mem⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  set d := Module.finrank (ZMod 2)
    (LinearMap.ker (hψ.map (algebraMap (ZMod 2) (GaloisField 2 2))).evalLinearMap)
  have h2eq : (2 : ℕ) = Nat.card (ZMod 2) := (Nat.card_zmod 2).symm
  have hbound2 : 2 ^ d ≤ 2 := calc
    2 ^ d = Nat.card (ZMod 2) ^ d := congrArg (· ^ d) h2eq
    _ ≤ ψ.natDegree := hbound
    _ = 2 := hdeg_ψ
  have hker_eq : d = 1 := by
    rcases Nat.lt_trichotomy d 1 with hd0 | hd1 | hd2
    · omega
    · exact hd1
    · have : 4 ≤ 2 ^ d := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
      omega
  refine ⟨hker_eq, ?_⟩
  have hprim_eq := natCard_adjoin_simple_eq_top (ZMod 2) (GaloisField 2 2)
  have hdeg2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  rw [hdeg2] at hprim_eq
  have hcount : Polynomial.monicIrreducibleCount (ZMod 2) 2 = 1 := by
    have h2 := Polynomial.two_mul_monicIrreducibleCount_two (ZMod 2)
    rw [Nat.card_zmod] at h2
    omega
  rw [hprim_eq, hcount, hdeg2, Nat.card_zmod]
  norm_num

end Witnesses

end FiniteField
