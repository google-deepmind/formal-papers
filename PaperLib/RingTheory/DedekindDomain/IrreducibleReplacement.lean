/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import PaperLib.RingTheory.Polynomial.Ideal

/-!
# Irreducible Polynomial Replacements over Dedekind Domains

This module establishes the bounded-index prime finiteness theorem and the simultaneous monic
irreducible polynomial replacement theorem over Dedekind domains with infinitely many maximal
ideals, together with the induced adic-valuation preservation corollaries. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Polynomial.finite_heightOneSpectrum_card_quotient_le`: over a Dedekind domain `D`, only
  finitely many height-one primes `P` have finite quotient `D ⧸ P.asIdeal` of cardinality at most
  `d`.
* `Polynomial.infinite_heightOneSpectrum_of_infinite_isMaximal`: a Dedekind domain with infinitely
  many maximal ideals is not a field and has infinitely many height-one primes.
* `Polynomial.exists_monic_irreducible_replacements`: given non-constant monic polynomials
  `g : Fin q → D[X]` over a Dedekind domain `D` with infinitely many maximal ideals, and `m : ℕ`,
  there exist monic polynomials `f : Fin q → D[X]` of the same degrees that become pairwise
  non-associated irreducibles over the fraction field `K` and satisfy
  `f i - g i ∈ (P.asIdeal ^ (m + 1)).map C` at all height-one primes `P` with finite residue ring
  of cardinality at most `∑ j, (g j).natDegree`.
* `Polynomial.mem_pow_iff_of_sub_mem_map_C`: congruence `f - g ∈ (P ^ n).map C` preserves
  membership `f.eval a ∈ P ^ k ↔ g.eval a ∈ P ^ k` for all `a : D` and `k ≤ n`.
* `Polynomial.intValuation_eval_eq_of_sub_mem_map_C` and
  `Polynomial.valuation_eval_eq_of_sub_mem_map_C`: congruence
  `f - g ∈ (P.asIdeal ^ (m + 1)).map C` preserves `P`-adic valuations whenever either value is at
  least `WithZero.exp (-(m : ℤ))`.
* `Polynomial.infinite_isMaximal_int` and
  `Polynomial.exists_monic_irreducible_replacements_int`: non-vacuity witnesses on `ℤ` and `ℚ`.

## References

* R. Gilmer, *Multiplicative Ideal Theory*, Queen's Papers in Pure and Applied Mathematics,
  Queen's University, Kingston, ON (1968).
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin (1999), doi:10.1007/978-3-662-03983-0.
* [N. Bourbaki, *Commutative Algebra. Chapters 1–7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, ISBN 3-540-19371-5.
* Sarah Nakato, Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed
  minimal power that factors non-uniquely*, arXiv:2405.16131 (2025) (source licensed under CC BY
  4.0).

## Tags

Dedekind domain, height-one prime, Eisenstein criterion, Chinese remainder theorem,
irreducible polynomial, adic valuation
-/

public section

namespace Polynomial

section PrimeFiniteness

/-- Over a Dedekind domain `D`, only finitely many height-one primes `P` have a finite quotient
ring `D ⧸ P.asIdeal` of cardinality at most `d`. -/
theorem finite_heightOneSpectrum_card_quotient_le (D : Type*) [CommRing D] [IsDedekindDomain D]
    (d : ℕ) :
    {P : IsDedekindDomain.HeightOneSpectrum D |
      Finite (D ⧸ P.asIdeal) ∧ Nat.card (D ⧸ P.asIdeal) ≤ d}.Finite := by
  classical
  by_cases hfin : Finite D
  · have hfield : IsField D := Finite.isField_of_domain D
    have : IsEmpty (IsDedekindDomain.HeightOneSpectrum D) := ⟨fun P ↦ by
      obtain ⟨x, hxP, hx0⟩ := P.asIdeal.ne_bot_iff.mp P.ne_bot
      obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx0
      exact P.isPrime.ne_top <| (Ideal.eq_top_iff_one _).mpr <|
        hy ▸ P.asIdeal.mul_mem_right y hxP⟩
    exact Set.toFinite _
  · have hinf : Infinite D := not_finite_iff_infinite.mp hfin
    let Φ : D[X] := ∏ k ∈ Finset.Icc 2 d, (X ^ k - X)
    have hΦ_monic : Φ.Monic := by
      refine monic_prod_of_monic _ _ fun k hk ↦ monic_X_pow_sub ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      calc
        degree (X : D[X]) = (1 : ℕ) := degree_X
        _ < (k : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
    obtain ⟨x, hx⟩ : ∃ x : D, Φ.eval x ≠ 0 :=
      ((finite_setOfPred_isRoot hΦ_monic.ne_zero).infinite_compl).nonempty
    have hsub : {P : IsDedekindDomain.HeightOneSpectrum D |
        Finite (D ⧸ P.asIdeal) ∧ Nat.card (D ⧸ P.asIdeal) ≤ d} ⊆
        {P : IsDedekindDomain.HeightOneSpectrum D |
          P.asIdeal ∣ Ideal.span {Φ.eval x}} := by
      intro P ⟨hPfin, hPd⟩
      have hdom : IsDomain (D ⧸ P.asIdeal) := Ideal.Quotient.isDomain P.asIdeal
      let _ : Fintype (D ⧸ P.asIdeal) := Fintype.ofFinite (D ⧸ P.asIdeal)
      let _ : Field (D ⧸ P.asIdeal) := Fintype.fieldOfDomain (D ⧸ P.asIdeal)
      set k : ℕ := Nat.card (D ⧸ P.asIdeal)
      have hk2 : 2 ≤ k := Finite.one_lt_card
      have hkmem : k ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨hk2, hPd⟩
      have hpow : (Ideal.Quotient.mk P.asIdeal x) ^ k = Ideal.Quotient.mk P.asIdeal x := by
        simpa [k, Nat.card_eq_fintype_card] using
          FiniteField.pow_card (Ideal.Quotient.mk P.asIdeal x)
      have hmem : x ^ k - x ∈ P.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hpow, sub_self]
      have hdvd : x ^ k - x ∣ Φ.eval x := by
        rw [show x ^ k - x = (X ^ k - X : D[X]).eval x by simp, eval_prod]
        exact Finset.dvd_prod_of_mem (fun j ↦ (X ^ j - X : D[X]).eval x) hkmem
      obtain ⟨c, hc⟩ := hdvd
      exact Ideal.dvd_span_singleton.mpr (hc ▸ P.asIdeal.mul_mem_right c hmem)
    exact (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp hx)).subset hsub

/-- A Dedekind domain with infinitely many maximal ideals has infinitely many height-one
primes. -/
theorem infinite_heightOneSpectrum_of_infinite_isMaximal (D : Type*) [CommRing D]
    [IsDedekindDomain D] (hInf : Infinite {M : Ideal D // M.IsMaximal}) :
    Infinite (IsDedekindDomain.HeightOneSpectrum D) := by
  have hnotfield : ¬ IsField D := by
    intro hfield
    have hsub : Subsingleton {M : Ideal D // M.IsMaximal} := by
      refine ⟨fun M₁ M₂ ↦ Subtype.ext ?_⟩
      have hbot : ∀ M : {M : Ideal D // M.IsMaximal}, M.val = ⊥ := fun M ↦ by
        rw [Submodule.eq_bot_iff]
        intro x hx
        by_contra hx0
        obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx0
        exact M.property.ne_top ((Ideal.eq_top_iff_one _).mpr (hy ▸ M.val.mul_mem_right y hx))
      rw [hbot M₁, hbot M₂]
    exact false_of_nontrivial_of_subsingleton {M : Ideal D // M.IsMaximal}
  refine Infinite.of_injective
    (fun M : {M : Ideal D // M.IsMaximal} ↦
      (⟨M.val, M.property.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField M.property hnotfield⟩ :
        IsDedekindDomain.HeightOneSpectrum D))
    fun _ _ h ↦ Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)

end PrimeFiniteness

section Replacements

/-- Given non-constant monic polynomials `g : Fin q → D[X]` over a Dedekind domain `D` with
infinitely many maximal ideals and any `m : ℕ`, there exist monic polynomials `f : Fin q → D[X]`
of the same degrees whose images over the fraction field `K` are pairwise non-associated
irreducibles, satisfying `f i - g i ∈ (P.asIdeal ^ (m + 1)).map C` for every height-one prime `P`
with finite quotient `D ⧸ P.asIdeal` of cardinality at most `∑ j, (g j).natDegree`. -/
theorem exists_monic_irreducible_replacements
    {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (hInf : Infinite {M : Ideal D // M.IsMaximal})
    {q : ℕ} (g : Fin q → D[X]) (hg_monic : ∀ i, (g i).Monic)
    (hg_deg : ∀ i, 0 < (g i).natDegree) (m : ℕ) :
    ∃ f : Fin q → D[X],
      (∀ i, (f i).Monic) ∧
      (∀ i, (f i).natDegree = (g i).natDegree) ∧
      (∀ i, Irreducible ((f i).map (algebraMap D K))) ∧
      Pairwise (fun i j ↦
        ¬ Associated ((f i).map (algebraMap D K)) ((f j).map (algebraMap D K))) ∧
      (∀ (i : Fin q) (P : IsDedekindDomain.HeightOneSpectrum D),
        Finite (D ⧸ P.asIdeal) → Nat.card (D ⧸ P.asIdeal) ≤ (∑ j, (g j).natDegree) →
          f i - g i ∈ (P.asIdeal ^ (m + 1)).map (C : D →+* D[X])) := by
  classical
  -- Step 1: Collect bounded-index primes `S` and choose fresh height-one primes `Q i ∉ S`.
  let d : ℕ := ∑ j, (g j).natDegree
  have hSfin := finite_heightOneSpectrum_card_quotient_le D d
  let S : Finset (IsDedekindDomain.HeightOneSpectrum D) := hSfin.toFinset
  have hH_inf : Infinite (IsDedekindDomain.HeightOneSpectrum D) :=
    infinite_heightOneSpectrum_of_infinite_isMaximal D hInf
  have hcompl_inf : (S : Set (IsDedekindDomain.HeightOneSpectrum D))ᶜ.Infinite :=
    S.finite_toSet.infinite_compl
  have : Infinite {P : IsDedekindDomain.HeightOneSpectrum D // P ∉ S} := hcompl_inf.to_subtype
  let emb : ℕ ↪ {P : IsDedekindDomain.HeightOneSpectrum D // P ∉ S} :=
    Infinite.natEmbedding {P : IsDedekindDomain.HeightOneSpectrum D // P ∉ S}
  let Q : Fin q → IsDedekindDomain.HeightOneSpectrum D := fun i ↦ (emb i).val
  have hQ_notMem : ∀ i, Q i ∉ S := fun i ↦ (emb i).property
  have hQ_inj : Function.Injective Q :=
    fun _ _ h ↦ Fin.val_injective (emb.injective (Subtype.ext h))
  -- Step 2: Choose `u i ∈ Q i \ (Q i)^2` and solve simultaneous CRT congruences on `S ∪ {Q}`.
  have hu_ex : ∀ i : Fin q, ∃ u ∈ (Q i).asIdeal, u ∉ (Q i).asIdeal ^ 2 := fun i ↦ by
    simpa only [pow_one] using
      Ideal.exists_mem_pow_notMem_pow_succ (Q i).asIdeal (Q i).ne_bot (Q i).isPrime.ne_top 1
  choose u hu_mem hu_notMem using hu_ex
  let s : Finset (IsDedekindDomain.HeightOneSpectrum D) := S ∪ Finset.image Q Finset.univ
  let expFn (i : Fin q) (P : IsDedekindDomain.HeightOneSpectrum D) : ℕ :=
    if P ∈ S then m + 1 else if P = Q i then 2 else 1
  let target (i : Fin q) (k : ℕ) (P : s) : D :=
    if P.val ∈ S then (g i).coeff k
    else if P.val = Q i then (if k = 0 then u i else 0)
    else (if k = 0 then 1 else 0)
  have hc_ex : ∀ (i : Fin q) (k : ℕ),
      ∃ c : D, ∀ (P : IsDedekindDomain.HeightOneSpectrum D) (hP : P ∈ s),
        c - target i k ⟨P, hP⟩ ∈ P.asIdeal ^ expFn i P := fun i k ↦
    IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun P ↦ P.asIdeal) (expFn i)
      (fun P _ ↦ P.prime) (fun _ _ _ _ hne h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h))
      (target i k)
  choose c hc using hc_ex
  -- Step 3: Build monic replacements `f i` of degree `(g i).natDegree` with coefficients `c i k`.
  let tail (i : Fin q) : D[X] :=
    ∑ k ∈ Finset.range (g i).natDegree, C (c i k) * X ^ k
  let f (i : Fin q) : D[X] := X ^ (g i).natDegree + tail i
  have htail_deg : ∀ i : Fin q, (tail i).degree < ((g i).natDegree : WithBot ℕ) := by
    intro i
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (g i).natDegree)).mpr fun k hk ↦ ?_
    exact (degree_C_mul_X_pow_le k (c i k)).trans_lt
      (Nat.cast_lt.mpr (Finset.mem_range.mp hk))
  have hf_monic : ∀ i, (f i).Monic := fun i ↦ monic_X_pow_add (htail_deg i)
  have hf_deg_eq : ∀ i, (f i).degree = ((g i).natDegree : WithBot ℕ) := fun i ↦ by
    have hlt : (tail i).degree < (X ^ (g i).natDegree : D[X]).degree := by
      rw [degree_X_pow]
      exact htail_deg i
    rw [show f i = X ^ (g i).natDegree + tail i from rfl, degree_add_eq_left_of_degree_lt hlt,
      degree_X_pow]
  have hf_natDeg : ∀ i, (f i).natDegree = (g i).natDegree := fun i ↦
    natDegree_eq_of_degree_eq_some (hf_deg_eq i)
  have hf_coeff : ∀ (i : Fin q) {k : ℕ}, k < (g i).natDegree → (f i).coeff k = c i k := by
    intro i k hk
    simp only [f, tail, coeff_add, coeff_X_pow, hk.ne, ↓reduceIte, zero_add, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)]
  -- Step 4: Verify Eisenstein irreducibility of `f i` at `Q i`, hence irreducibility over `K`.
  have hQs : ∀ i : Fin q, Q i ∈ s := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem Q (Finset.mem_univ i))
  have hc0_mem : ∀ i : Fin q, c i 0 ∈ (Q i).asIdeal := fun i ↦ by
    have h := hc i 0 (Q i) (hQs i)
    simp only [expFn, target, hQ_notMem i, ↓reduceIte] at h
    have hsq : c i 0 - u i ∈ (Q i).asIdeal := Ideal.pow_le_self (by decide) h
    simpa using (Q i).asIdeal.add_mem hsq (hu_mem i)
  have hc0_notMem_sq : ∀ i : Fin q, c i 0 ∉ (Q i).asIdeal ^ 2 := fun i hc0 ↦ by
    have h := hc i 0 (Q i) (hQs i)
    simp only [expFn, target, hQ_notMem i, ↓reduceIte] at h
    exact hu_notMem i (by simpa using ((Q i).asIdeal ^ 2).sub_mem hc0 h)
  have hf_irr_D : ∀ i : Fin q, Irreducible (f i) := by
    intro i
    refine irreducible_of_eisenstein_criterion (Q i).isPrime ?_ ?_ ?_ ?_ (hf_monic i).isPrimitive
    · rw [(hf_monic i).leadingCoeff]
      exact (Q i).isPrime.one_notMem
    · intro n hn
      rw [hf_deg_eq i, Nat.cast_lt] at hn
      rw [hf_coeff i hn]
      have h := hc i n (Q i) (hQs i)
      simp only [expFn, target, hQ_notMem i, ↓reduceIte] at h
      by_cases hn0 : n = 0
      · subst hn0
        exact hc0_mem i
      · simp only [hn0, ↓reduceIte, sub_zero] at h
        exact Ideal.pow_le_self (by decide) h
    · rw [hf_deg_eq i, Nat.cast_pos]
      exact hg_deg i
    · rw [hf_coeff i (hg_deg i)]
      exact hc0_notMem_sq i
  -- Step 5: Assemble irreducibility in `K[X]`, pairwise non-association, and `S`-congruences.
  refine ⟨f, hf_monic, hf_natDeg, ?_, ?_, ?_⟩
  · intro i
    exact (hf_monic i).irreducible_iff_irreducible_map_fraction_map.mp (hf_irr_D i)
  · intro i j hij hassoc
    have hmap_eq : (f i).map (algebraMap D K) = (f j).map (algebraMap D K) :=
      eq_of_monic_of_associated ((hf_monic i).map _) ((hf_monic j).map _) hassoc
    have hf_eq : f i = f j := map_injective (algebraMap D K) (IsFractionRing.injective D K) hmap_eq
    have hcoeff0 : c i 0 = c j 0 := by
      rw [← hf_coeff i (hg_deg i), ← hf_coeff j (hg_deg j), hf_eq]
    have hj_mem := hc j 0 (Q i) (hQs i)
    have hneQ : Q i ≠ Q j := fun h ↦ hij (hQ_inj h)
    simp only [expFn, target, hQ_notMem i, hneQ, ↓reduceIte, pow_one] at hj_mem
    have h1 : (1 : D) ∈ (Q i).asIdeal := by
      simpa [← hcoeff0] using (Q i).asIdeal.sub_mem (hc0_mem i) hj_mem
    exact (Q i).isPrime.one_notMem h1
  · intro i P hPfin hPd
    have hPS : P ∈ S := hSfin.mem_toFinset.mpr ⟨hPfin, hPd⟩
    have hPs : P ∈ s := Finset.mem_union_left _ hPS
    rw [Ideal.mem_map_polynomial_C_iff]
    intro n
    rcases lt_trichotomy n (g i).natDegree with hn | rfl | hn
    · have h := hc i n P hPs
      simp only [expFn, target, hPS, ↓reduceIte] at h
      simpa [coeff_sub, hf_coeff i hn] using h
    · have hfn : (f i).coeff (g i).natDegree = 1 := by
        rw [← hf_natDeg i]
        exact (hf_monic i).coeff_natDegree
      have hgn : (g i).coeff (g i).natDegree = 1 := (hg_monic i).coeff_natDegree
      simp [hfn, hgn]
    · have hfn : (f i).coeff n = 0 := coeff_eq_zero_of_natDegree_lt ((hf_natDeg i).symm ▸ hn)
      have hgn : (g i).coeff n = 0 := coeff_eq_zero_of_natDegree_lt hn
      simp [hfn, hgn]

end Replacements

section ValuationCorollary

private lemma eval_mem_of_mem_map_C {D : Type*} [CommSemiring D] {I : Ideal D} {p : D[X]}
    (hp : p ∈ I.map (C : D →+* D[X])) (a : D) : p.eval a ∈ I := by
  have hmem : evalRingHom a p ∈ (I.map (C : D →+* D[X])).map (evalRingHom a) :=
    Ideal.mem_map_of_mem (evalRingHom a) hp
  have hcomp : (evalRingHom a).comp (C : D →+* D[X]) = RingHom.id D := by
    ext x
    simp
  rwa [Ideal.map_map, hcomp, Ideal.map_id] at hmem

/-- If `f - g ∈ (P ^ n).map C`, then for every `a : D` and `k ≤ n`, `f.eval a` lies in `P ^ k`
if and only if `g.eval a` lies in `P ^ k`. -/
theorem mem_pow_iff_of_sub_mem_map_C {D : Type*} [CommRing D] {P : Ideal D} {n : ℕ}
    {f g : D[X]} (hfg : f - g ∈ (P ^ n).map (C : D →+* D[X])) (a : D) {k : ℕ} (hk : k ≤ n) :
    f.eval a ∈ P ^ k ↔ g.eval a ∈ P ^ k := by
  have hsub : f.eval a - g.eval a ∈ P ^ k := by
    rw [← eval_sub]
    exact Ideal.pow_le_pow_right hk (eval_mem_of_mem_map_C hfg a)
  constructor
  · intro hf
    simpa using (P ^ k).sub_mem hf hsub
  · intro hg
    simpa using (P ^ k).add_mem hsub hg

/-- If `f - g ∈ (P.asIdeal ^ (m + 1)).map C`, then `P.intValuation (f.eval a)` and
`P.intValuation (g.eval a)` agree whenever either valuation is at least
`WithZero.exp (-(m : ℤ))`. -/
theorem intValuation_eval_eq_of_sub_mem_map_C {D : Type*} [CommRing D] [IsDedekindDomain D]
    {P : IsDedekindDomain.HeightOneSpectrum D} {m : ℕ} {f g : D[X]}
    (hfg : f - g ∈ (P.asIdeal ^ (m + 1)).map (C : D →+* D[X])) (a : D)
    (hval : WithZero.exp (-(m : ℤ)) ≤ P.intValuation (g.eval a) ∨
      WithZero.exp (-(m : ℤ)) ≤ P.intValuation (f.eval a)) :
    P.intValuation (f.eval a) = P.intValuation (g.eval a) := by
  have hsub : P.intValuation (f.eval a - g.eval a) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
    rw [P.intValuation_le_pow_iff_mem, ← eval_sub]
    exact eval_mem_of_mem_map_C hfg a
  have hlt : WithZero.exp (-((m + 1 : ℕ) : ℤ)) < WithZero.exp (-(m : ℤ)) := by
    rw [WithZero.exp_lt_exp]
    push_cast
    omega
  rcases hval with hg | hf
  · exact P.intValuation.map_eq_of_sub_lt (hsub.trans_lt (hlt.trans_le hg))
  · refine (P.intValuation.map_eq_of_sub_lt ?_).symm
    rw [P.intValuation.map_sub_swap]
    exact hsub.trans_lt (hlt.trans_le hf)

/-- Fraction-field version of `intValuation_eval_eq_of_sub_mem_map_C`: if
`f - g ∈ (P.asIdeal ^ (m + 1)).map C`, then `P.valuation K (algebraMap D K (f.eval a))` and
`P.valuation K (algebraMap D K (g.eval a))` agree whenever either is at least
`WithZero.exp (-(m : ℤ))`. -/
theorem valuation_eval_eq_of_sub_mem_map_C {D K : Type*} [CommRing D] [IsDedekindDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    {P : IsDedekindDomain.HeightOneSpectrum D} {m : ℕ} {f g : D[X]}
    (hfg : f - g ∈ (P.asIdeal ^ (m + 1)).map (C : D →+* D[X])) (a : D)
    (hval : WithZero.exp (-(m : ℤ)) ≤ P.valuation K (algebraMap D K (g.eval a)) ∨
      WithZero.exp (-(m : ℤ)) ≤ P.valuation K (algebraMap D K (f.eval a))) :
    P.valuation K (algebraMap D K (f.eval a)) = P.valuation K (algebraMap D K (g.eval a)) := by
  simpa only [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] using
    intValuation_eval_eq_of_sub_mem_map_C hfg a (by
      simpa only [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] using hval)

end ValuationCorollary

section IntWitness

/-- The ring of integers `ℤ` has infinitely many maximal ideals. -/
theorem infinite_isMaximal_int : Infinite {M : Ideal ℤ // M.IsMaximal} := by
  have hinf : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine Infinite.of_injective
    (fun p : {p : ℕ // p.Prime} ↦
      ⟨Ideal.span {(p.val : ℤ)},
        PrincipalIdealRing.isMaximal_of_irreducible
            (Nat.prime_iff_prime_int.mp p.property).irreducible⟩)
    fun p q hpq ↦ Subtype.ext ?_
  have hspan : Ideal.span {(p.val : ℤ)} = Ideal.span {(q.val : ℤ)} := congrArg Subtype.val hpq
  have hassoc : Associated (p.val : ℤ) (q.val : ℤ) :=
      Ideal.span_singleton_eq_span_singleton.mp hspan
  exact Int.ofNat.inj (Int.eq_of_associated_of_nonneg hassoc (Int.natCast_nonneg _)
    (Int.natCast_nonneg _))

/-- Concrete non-vacuity witness on `(ℤ, ℚ)` for `exists_monic_irreducible_replacements`:
replacing `![X, X - C 1]` modulo squares of height-one primes of quotient size at most `2`. -/
theorem exists_monic_irreducible_replacements_int :
    ∃ f : Fin 2 → ℤ[X],
      (∀ i, (f i).Monic) ∧
      (∀ i, (f i).natDegree = 1) ∧
      (∀ i, Irreducible ((f i).map (algebraMap ℤ ℚ))) ∧
      Pairwise (fun i j ↦
        ¬ Associated ((f i).map (algebraMap ℤ ℚ)) ((f j).map (algebraMap ℤ ℚ))) ∧
      (∀ (i : Fin 2) (P : IsDedekindDomain.HeightOneSpectrum ℤ),
        Finite (ℤ ⧸ P.asIdeal) → Nat.card (ℤ ⧸ P.asIdeal) ≤ 2 →
          f i - ![X, X - C 1] i ∈ (P.asIdeal ^ 2).map (C : ℤ →+* ℤ[X])) := by
  let g : Fin 2 → ℤ[X] := ![X, X - C 1]
  have hg_monic : ∀ i, (g i).Monic := Fin.forall_fin_two.mpr ⟨monic_X, monic_X_sub_C 1⟩
  have hg_deg : ∀ i, (g i).natDegree = 1 :=
    Fin.forall_fin_two.mpr ⟨natDegree_X, natDegree_X_sub_C 1⟩
  have hdeg_sum : (∑ j : Fin 2, (g j).natDegree) = 2 := by simp [hg_deg]
  obtain ⟨f, h1, h2, h3, h4, h5⟩ :=
    exists_monic_irreducible_replacements (D := ℤ) (K := ℚ) infinite_isMaximal_int g
      hg_monic (fun i ↦ (hg_deg i).symm ▸ Nat.zero_lt_one) 1
  refine ⟨f, h1, fun i ↦ (h2 i).trans (hg_deg i), h3, h4, fun i P hfin hcard ↦ ?_⟩
  exact h5 i P hfin (hdeg_sum.symm ▸ hcard)

end IntWitness

end Polynomial
