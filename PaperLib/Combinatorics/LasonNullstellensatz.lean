/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Finsupp.Weight

import Mathlib.Algebra.Polynomial.Roots

/-!
# Lasoń's Generalized Combinatorial Nullstellensatz

This module formalizes Michał Lasoń's 2010 generalization of Alon's Combinatorial Nullstellensatz.
Whereas Alon's theorem requires the monomial exponent `t : σ →₀ ℕ` with nonzero coefficient in
`f : MvPolynomial σ R` to achieve the full total degree `f.totalDegree`, Lasoń observed that it
suffices for `t` to be *maximal* in the support of `f` under the coordinatewise partial order on
exponents (`t ≤ u`).

## Main declarations

- `MvPolynomial.IsMaximalMonomial`, `MvPolynomial.isMaximalMonomial_def`,
  `MvPolynomial.isMaximalMonomial_iff`, `MvPolynomial.isMaximalMonomial_iff_mem_support`:
  coordinatewise maximality of an exponent `t : σ →₀ ℕ` in the support of `f`.
- `MvPolynomial.IsMaximalMonomial.coeff_ne_zero`, `MvPolynomial.IsMaximalMonomial.eq_of_le`,
  `MvPolynomial.IsMaximalMonomial.coeff_eq_zero_of_lt`, `MvPolynomial.IsMaximalMonomial.ne_zero`:
  basic projection and vanishing lemmas for maximal monomials.
- `MvPolynomial.isMaximalMonomial_of_totalDegree_eq`: any nonzero monomial attaining
  `f.totalDegree` is maximal.
- `MvPolynomial.isMaximalMonomial_rename_equiv`: invariance of `IsMaximalMonomial` under
  variable equivalences.
- `MvPolynomial.exists_eval_ne_zero_of_isMaximalMonomial`: **Lasoń's Generalized Combinatorial
  Nullstellensatz**: if `R` is an integral domain, `σ` is finite, `f.IsMaximalMonomial t`, and
  `t i < #(S i)` for every `i : σ`, then there exists `x : σ → R` with `x i ∈ S i` for all `i`
  and `eval x f ≠ 0`.
- `MvPolynomial.not_isMaximalMonomial_of_eval_eq_zero`: vanishing contrapositive of Lasoń's
  theorem.
- `MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq`: recovery of Alon's Combinatorial
  Nullstellensatz as an immediate corollary.
- `MvPolynomial.isMaximalMonomial_finTwo_witness`,
  `MvPolynomial.totalDegree_finTwo_witness`,
  `MvPolynomial.exists_eval_ne_zero_finTwo_witness`,
  `MvPolynomial.not_isMaximalMonomial_finOne_witness`,
  `MvPolynomial.isMaximalMonomial_finOne_sharpness_witness`,
  `MvPolynomial.eval_eq_zero_finOne_witness`: concrete non-vacuity and sharpness witnesses
  separating Lasoń's theorem from Alon's criterion and demonstrating necessity of both maximality
  and the strict grid-size bound `t i < #(S i)`.

## References

* Alexey Gordeev, *Combinatorial Nullstellensatz and Tur\'an numbers of complete $r$-partite
  $r$-uniform hypergraphs*, arXiv:2307.04447 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace MvPolynomial

/-! ### Maximal monomials in the support of a polynomial -/

section MaximalMonomial

variable {σ R : Type*} [CommSemiring R]

/-- A multi-index `t : σ →₀ ℕ` is a *maximal monomial* of `f : MvPolynomial σ R` if `f.coeff t ≠ 0`
and no strictly larger multi-index `u ≥ t` has a nonzero coefficient in `f`. -/
def IsMaximalMonomial (f : MvPolynomial σ R) (t : σ →₀ ℕ) : Prop :=
  f.coeff t ≠ 0 ∧ ∀ u : σ →₀ ℕ, f.coeff u ≠ 0 → t ≤ u → u = t

/-- Definitional unfolding of `MvPolynomial.IsMaximalMonomial`. -/
lemma isMaximalMonomial_def (f : MvPolynomial σ R) (t : σ →₀ ℕ) :
    f.IsMaximalMonomial t ↔ f.coeff t ≠ 0 ∧ ∀ u : σ →₀ ℕ, f.coeff u ≠ 0 → t ≤ u → u = t :=
  Iff.rfl

/-- Coefficientwise characterization of `MvPolynomial.IsMaximalMonomial`. -/
@[simp, grind =]
lemma isMaximalMonomial_iff (f : MvPolynomial σ R) (t : σ →₀ ℕ) :
    f.IsMaximalMonomial t ↔ f.coeff t ≠ 0 ∧ ∀ u : σ →₀ ℕ, f.coeff u ≠ 0 → t ≤ u → u = t :=
  Iff.rfl

/-- Support characterization of `MvPolynomial.IsMaximalMonomial`. -/
lemma isMaximalMonomial_iff_mem_support (f : MvPolynomial σ R) (t : σ →₀ ℕ) :
    f.IsMaximalMonomial t ↔ t ∈ f.support ∧ ∀ u ∈ f.support, t ≤ u → u = t := by
  simp only [isMaximalMonomial_def, mem_support_iff, ne_eq]

/-- A maximal monomial of `f` has nonzero coefficient in `f`. -/
lemma IsMaximalMonomial.coeff_ne_zero {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.IsMaximalMonomial t) : f.coeff t ≠ 0 :=
  ht.1

/-- Any exponent `u ≥ t` with nonzero coefficient in `f` must equal a maximal monomial `t`. -/
lemma IsMaximalMonomial.eq_of_le {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.IsMaximalMonomial t) {u : σ →₀ ℕ} (hu : f.coeff u ≠ 0) (htu : t ≤ u) : u = t :=
  ht.2 u hu htu

/-- Any exponent strictly above a maximal monomial `t` has coefficient zero in `f`. -/
lemma IsMaximalMonomial.coeff_eq_zero_of_lt {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.IsMaximalMonomial t) {u : σ →₀ ℕ} (htu : t < u) : f.coeff u = 0 := by
  by_contra hu
  exact htu.ne' (ht.eq_of_le hu htu.le)

/-- A polynomial admitting a maximal monomial is nonzero. -/
lemma IsMaximalMonomial.ne_zero {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.IsMaximalMonomial t) : f ≠ 0 := by
  intro hf
  apply ht.coeff_ne_zero
  simp [hf]

/-- Any nonzero monomial attaining `f.totalDegree` is a maximal monomial of `f`. -/
theorem isMaximalMonomial_of_totalDegree_eq {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.coeff t ≠ 0) (hdeg : f.totalDegree = t.degree) : f.IsMaximalMonomial t := by
  refine ⟨ht, fun u hu htu ↦ ?_⟩
  have hle : u.degree ≤ t.degree := by
    rw [← hdeg]
    exact le_totalDegree (mem_support_iff.mpr hu)
  have hsplit : t + (u - t) = u := add_tsub_cancel_of_le htu
  have hdeg_sum : t.degree + (u - t).degree = u.degree := by
    rw [← map_add, hsplit]
  have hsub_deg : (u - t).degree = 0 := by omega
  have hsub : u - t = 0 := (Finsupp.degree_eq_zero_iff (u - t)).mp hsub_deg
  rw [← hsplit, hsub, add_zero]

/-- `IsMaximalMonomial` is invariant under variable renamings given by an equivalence. -/
theorem isMaximalMonomial_rename_equiv {τ : Type*} (e : σ ≃ τ) {f : MvPolynomial σ R}
    {t : σ →₀ ℕ} : (rename e f).IsMaximalMonomial (t.mapDomain e) ↔ f.IsMaximalMonomial t := by
  constructor
  · intro h
    refine ⟨?_, fun u hu htu ↦ ?_⟩
    · simpa [coeff_rename_mapDomain e e.injective f t] using h.coeff_ne_zero
    · have hle : t.mapDomain e ≤ u.mapDomain e := by
        intro j
        simpa [Finsupp.mapDomain_equiv_apply] using htu (e.symm j)
      have hne : (rename e f).coeff (u.mapDomain e) ≠ 0 := by
        simpa [coeff_rename_mapDomain e e.injective f u] using hu
      exact Finsupp.mapDomain_injective e.injective (h.eq_of_le hne hle)
  · intro h
    refine ⟨?_, fun v hv htv ↦ ?_⟩
    · simpa [coeff_rename_mapDomain e e.injective f t] using h.coeff_ne_zero
    · let u : σ →₀ ℕ := v.mapDomain e.symm
      have huv : u.mapDomain e = v := by
        ext j
        simp [u, Finsupp.mapDomain_equiv_apply]
      have htu : t ≤ u := fun i ↦ by
        have hti := htv (e i)
        simpa [u, Finsupp.mapDomain_equiv_apply] using hti
      have hu : f.coeff u ≠ 0 := by
        rw [← coeff_rename_mapDomain e e.injective f u, huv]
        exact hv
      rw [← huv, h.eq_of_le hu htu]

end MaximalMonomial

/-! ### Lasoń's Generalized Combinatorial Nullstellensatz -/

section LasonTheorem

private noncomputable def coeffProj {σ R : Type*} [CommRing R] (u : σ →₀ ℕ)
    (A : Polynomial (MvPolynomial σ R)) : Polynomial R :=
  ∑ m ∈ A.support, Polynomial.monomial m ((A.coeff m).coeff u)

private lemma coeff_coeffProj {σ R : Type*} [CommRing R] (u : σ →₀ ℕ)
    (A : Polynomial (MvPolynomial σ R)) (m : ℕ) :
    (coeffProj u A).coeff m = (A.coeff m).coeff u := by
  classical
  simp only [coeffProj, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · simp [Polynomial.notMem_support_iff.mp hm]

private lemma coeffProj_add {σ R : Type*} [CommRing R] (u : σ →₀ ℕ)
    (A B : Polynomial (MvPolynomial σ R)) :
    coeffProj u (A + B) = coeffProj u A + coeffProj u B := by
  ext m
  simp [coeff_coeffProj]

private lemma coeffProj_map_C_mul {σ R : Type*} [CommRing R] (u : σ →₀ ℕ)
    (P : Polynomial R) (H : Polynomial (MvPolynomial σ R)) :
    coeffProj u (P.map C * H) = P * coeffProj u H := by
  ext m
  simp only [coeff_coeffProj, Polynomial.coeff_mul, Polynomial.coeff_map, coeff_sum, coeff_C_mul]

private lemma degree_lt_of_forall_gt_coeff_eq_zero {R : Type*} [CommRing R]
    {P : Polynomial R} {k : ℕ} (hP : ∀ m, k < m → P.coeff m = 0) :
    P.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  by_cases h0 : P = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
    by_contra hge
    have hklt : k < P.natDegree := by omega
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 (hP P.natDegree hklt)

/-- **Lasoń's Generalized Combinatorial Nullstellensatz (2010).**
Let `R` be a commutative integral domain and `σ` a finite variable index type. If `t : σ →₀ ℕ` is a
maximal monomial of `f : MvPolynomial σ R` and `S : σ → Finset R` satisfies `t i < #(S i)` for every
`i : σ`, then there exists a grid point `x : σ → R` with `x i ∈ S i` for all `i` such that
`eval x f ≠ 0`. -/
theorem exists_eval_ne_zero_of_isMaximalMonomial {σ R : Type*} [Finite σ]
    [CommRing R] [IsDomain R] {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.IsMaximalMonomial t) (S : σ → Finset R) (htS : ∀ i, t i < #(S i)) :
    ∃ x : σ → R, (∀ i, x i ∈ S i) ∧ eval x f ≠ 0 := by
  revert f t S
  induction σ using Finite.induction_empty_option with
  | @of_equiv σ τ e ih =>
    intro f t ht S htS
    have ht' : (rename e.symm f).IsMaximalMonomial (t.mapDomain e.symm) :=
      (isMaximalMonomial_rename_equiv e.symm).mpr ht
    have htS' : ∀ i : σ, (t.mapDomain e.symm) i < #(S (e i)) := fun i ↦ by
      simpa [Finsupp.mapDomain_equiv_apply] using htS (e i)
    obtain ⟨x, hx, hfx⟩ := ih ht' (fun i ↦ S (e i)) htS'
    refine ⟨x ∘ e.symm, fun j ↦ ?_, ?_⟩
    · simpa [Function.comp_apply] using hx (e.symm j)
    · simpa [eval_rename] using hfx
  | h_empty =>
    intro f t ht _ _
    have ht0 : t = 0 := Subsingleton.elim t 0
    have hf : f = C (f.coeff 0) := eq_C_of_isEmpty f
    refine ⟨PEmpty.elim, fun i ↦ PEmpty.elim i, ?_⟩
    rw [hf, eval_C, ← ht0]
    exact ht.coeff_ne_zero
  | @h_option σ _ ih =>
    classical
    intro f t ht S htS
    by_contra! hzero
    obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq (htS none)
    let P0 : Polynomial R := ∏ r ∈ S0, (Polynomial.X - Polynomial.C r)
    have hP0_monic : P0.Monic :=
      Polynomial.monic_prod_of_monic S0 _ fun r _ ↦ Polynomial.monic_X_sub_C r
    have hP0_natDeg : P0.natDegree = t none + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r]
      simp [hS0_card]
    have hP0_deg : P0.degree = ((t none + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hP0_monic.ne_zero, hP0_natDeg]
    have hP0_eval : ∀ r ∈ S0, P0.eval r = 0 := fun r hr ↦ by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hr (by simp)
    let Q : Polynomial (MvPolynomial σ R) := optionEquivLeft R σ f
    let P0' : Polynomial (MvPolynomial σ R) := P0.map C
    have hP0'_monic : P0'.Monic := hP0_monic.map C
    have hP0'_deg : P0'.degree = ((t none + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hP0'_monic.ne_zero, hP0_monic.natDegree_map, hP0_natDeg]
    let H : Polynomial (MvPolynomial σ R) := Q /ₘ P0'
    let Rem : Polynomial (MvPolynomial σ R) := Q %ₘ P0'
    have hdiv : Rem + P0' * H = Q := Polynomial.modByMonic_add_div Q P0'
    have hRem_deg : Rem.degree < ((t none + 1 : ℕ) : WithBot ℕ) := by
      rw [← hP0'_deg]
      exact Polynomial.degree_modByMonic_lt Q hP0'_monic
    have hRem_coeff_zero : ∀ m, t none < m → Rem.coeff m = 0 := by
      intro m hm
      by_contra hne
      have hle : (m : WithBot ℕ) ≤ Rem.degree := Polynomial.le_degree_of_ne_zero hne
      have hlt : (m : WithBot ℕ) < ((t none + 1 : ℕ) : WithBot ℕ) := lt_of_le_of_lt hle hRem_deg
      rw [Nat.cast_lt] at hlt
      omega
    let t' : σ →₀ ℕ := t.some
    have ht'_elim : t'.optionElim (t none) = t := Finsupp.optionElim_some t
    have hproj_eq : ∀ u' : σ →₀ ℕ, t' ≤ u' → coeffProj u' Rem = coeffProj u' Q := by
      intro u' hu'
      have hQ_deg : (coeffProj u' Q).degree < P0.degree := by
        rw [hP0_deg]
        refine degree_lt_of_forall_gt_coeff_eq_zero fun m hm ↦ ?_
        rw [coeff_coeffProj, optionEquivLeft_coeff_coeff]
        refine ht.coeff_eq_zero_of_lt (lt_of_le_of_ne ?_ ?_)
        · intro o
          cases o with
          | none => simpa using hm.le
          | some i => simpa [t'] using hu' i
        · intro heq
          have hnone := congrArg (fun g : Option σ →₀ ℕ ↦ g none) heq
          simp only [Finsupp.optionElim_apply_none] at hnone
          omega
      have hRem_proj_deg : (coeffProj u' Rem).degree < P0.degree := by
        rw [hP0_deg]
        refine degree_lt_of_forall_gt_coeff_eq_zero fun m hm ↦ ?_
        simp [coeff_coeffProj, hRem_coeff_zero m hm]
      have hdiv_proj : coeffProj u' Rem + P0 * coeffProj u' H = coeffProj u' Q := by
        rw [← coeffProj_map_C_mul, ← coeffProj_add, hdiv]
      have h1 := (Polynomial.div_modByMonic_unique (f := coeffProj u' Q)
        (coeffProj u' H) (coeffProj u' Rem) hP0_monic ⟨hdiv_proj, hRem_proj_deg⟩).2
      have h2 := (Polynomial.div_modByMonic_unique (f := coeffProj u' Q)
        (0 : Polynomial R) (coeffProj u' Q) hP0_monic ⟨by simp, hQ_deg⟩).2
      exact h1.symm.trans h2
    have hRem_max : (Rem.coeff (t none)).IsMaximalMonomial t' := by
      refine ⟨?_, fun u' hu' htu' ↦ ?_⟩
      · have hproj := congrArg (fun p : Polynomial R ↦ p.coeff (t none)) (hproj_eq t' le_rfl)
        simp only [coeff_coeffProj, Q, optionEquivLeft_coeff_coeff, ht'_elim] at hproj
        rw [hproj]
        exact ht.coeff_ne_zero
      · have hproj := congrArg (fun p : Polynomial R ↦ p.coeff (t none)) (hproj_eq u' htu')
        simp only [coeff_coeffProj, Q, optionEquivLeft_coeff_coeff] at hproj
        have hfu : f.coeff (u'.optionElim (t none)) ≠ 0 := by
          rw [← hproj]
          exact hu'
        have hle_opt : t ≤ u'.optionElim (t none) := fun o ↦ by
          cases o with
          | none => simp
          | some i => simpa [t'] using htu' i
        have heq_opt : u'.optionElim (t none) = t := ht.eq_of_le hfu hle_opt
        ext i
        have hi := congrArg (fun g : Option σ →₀ ℕ ↦ g (some i)) heq_opt
        simpa [t'] using hi
    have htS' : ∀ i : σ, t' i < #(S (some i)) := fun i ↦ htS (some i)
    obtain ⟨x, hx, hRem_eval⟩ := ih hRem_max (fun i ↦ S (some i)) htS'
    have hRem_map_deg : (Rem.map (eval x)).natDegree < #S0 := by
      rw [hS0_card]
      refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
      by_cases hRem0 : Rem = 0
      · simp [hRem0]
      · rw [Polynomial.degree_eq_natDegree hRem0, Nat.cast_lt] at hRem_deg
        exact hRem_deg
    have hRem_map_eval : ∀ r ∈ S0, (Rem.map (eval x)).eval r = 0 := by
      intro r hr
      have hdiv_eval : Rem.map (eval x) + P0'.map (eval x) * H.map (eval x) = Q.map (eval x) := by
        rw [← Polynomial.map_mul, ← Polynomial.map_add, hdiv]
      have hP0'_map : P0'.map (eval x) = P0 := by
        rw [Polynomial.map_map]
        have hcomp : (eval x).comp (C : R →+* MvPolynomial σ R) = RingHom.id R := by
          ext a
          simp
        rw [hcomp, Polynomial.map_id]
      have heval_Q : (Q.map (eval x)).eval r = 0 := by
        rw [← optionEquivLeft_elim_eval]
        refine hzero (fun o ↦ Option.elim o r x) fun o ↦ ?_
        cases o with
        | none => exact hS0_sub hr
        | some i => exact hx i
      have heval_sum := congrArg (Polynomial.eval r) hdiv_eval
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hP0'_map, hP0_eval r hr, zero_mul,
        add_zero, heval_Q] at heval_sum
      exact heval_sum
    have hRem_map_zero : Rem.map (eval x) = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Rem.map (eval x)) S0
        hRem_map_eval hRem_map_deg
    have hcoeff_zero := congrArg (fun p : Polynomial R ↦ p.coeff (t none)) hRem_map_zero
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff_zero
    exact hRem_eval hcoeff_zero

/-- Vanishing contrapositive of Lasoń's Generalized Combinatorial Nullstellensatz: if `f` vanishes
on the entire grid `∏ i, S i` and `t i < #(S i)` for all `i`, then `t` is not a maximal monomial
of `f`. -/
theorem not_isMaximalMonomial_of_eval_eq_zero {σ R : Type*} [Finite σ]
    [CommRing R] [IsDomain R] {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (S : σ → Finset R) (htS : ∀ i, t i < #(S i))
    (hzero : ∀ x : σ → R, (∀ i, x i ∈ S i) → eval x f = 0) :
    ¬ f.IsMaximalMonomial t := by
  intro ht
  obtain ⟨x, hx, hne⟩ := exists_eval_ne_zero_of_isMaximalMonomial ht S htS
  exact hne (hzero x hx)

/-- Recovery of Alon's Combinatorial Nullstellensatz as an immediate corollary of Lasoń's theorem
and `MvPolynomial.isMaximalMonomial_of_totalDegree_eq`. -/
theorem exists_eval_ne_zero_of_totalDegree_eq {σ R : Type*} [Finite σ]
    [CommRing R] [IsDomain R] {f : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht : f.coeff t ≠ 0) (hdeg : f.totalDegree = t.degree) (S : σ → Finset R)
    (htS : ∀ i, t i < #(S i)) :
    ∃ x : σ → R, (∀ i, x i ∈ S i) ∧ eval x f ≠ 0 :=
  exists_eval_ne_zero_of_isMaximalMonomial
    (isMaximalMonomial_of_totalDegree_eq ht hdeg) S htS

end LasonTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finTwo_witness_coeff (u : Fin 2 →₀ ℕ) :
    (X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ).coeff u =
      (if Finsupp.single 0 1 + Finsupp.single 1 1 = u then 1 else 0) +
        (if Finsupp.single 0 3 = u then 1 else 0) := by
  have h1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X]
  have h2 : (X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 0 3) 1 := by
    rw [X_pow_eq_monomial]
  rw [h1, h2]
  simp [eq_comm (a := u)]

/-- Separation from Alon's theorem: in `f = X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ`, the
exponent `t = Finsupp.single 0 1 + Finsupp.single 1 1` is a maximal monomial. -/
theorem isMaximalMonomial_finTwo_witness :
    (X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ).IsMaximalMonomial
      (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hne : Finsupp.single (0 : Fin 2) 3 ≠ t := by
    intro h
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) h
    simp [t] at h1
  refine ⟨?_, fun u hu htu ↦ ?_⟩
  · rw [finTwo_witness_coeff, ite_eq_left rfl, ite_eq_right hne]
    norm_num
  · rw [finTwo_witness_coeff] at hu
    by_cases hut : t = u
    · exact hut.symm
    · rw [ite_eq_right hut, zero_add] at hu
      have hu3 : Finsupp.single 0 3 = u := by
        by_contra h3
        rw [ite_eq_right h3] at hu
        exact hu rfl
      have h1 := htu 1
      rw [← hu3] at h1
      simp at h1

/-- Separation from Alon's theorem: `f = X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ` has
`f.totalDegree = 3`, whereas `t = Finsupp.single 0 1 + Finsupp.single 1 1` has `t.degree = 2`,
so Alon's degree equality `f.totalDegree = t.degree` fails. -/
theorem totalDegree_finTwo_witness :
    (X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ).totalDegree = 3 ∧
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have h1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = monomial t 1 := by
    simp [t, X]
  have h2 : (X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 0 3) 1 := by
    rw [X_pow_eq_monomial]
  have hdeg1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree = 2 := by
    rw [h1, totalDegree_monomial _ one_ne_zero]
    simp [t, Finsupp.sum_add_index]
  have hdeg2 : (X 0 ^ 3 : MvPolynomial (Fin 2) ℚ).totalDegree = 3 := by
    rw [h2, totalDegree_monomial _ one_ne_zero]
    simp
  have hdeg_f : (X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ).totalDegree = 3 := by
    rw [totalDegree_add_eq_right_of_totalDegree_lt (by omega), hdeg2]
  have hdeg_t : t.degree = 2 := by
    simp [t]
  exact ⟨hdeg_f, hdeg_t⟩

/-- Concrete non-vacuity witness on `{0, 1} × {0, 1}` for `X 0 * X 1 + X 0 ^ 3`. -/
theorem exists_eval_ne_zero_finTwo_witness :
    ∃ x : Fin 2 → ℚ, (∀ i, x i ∈ ({0, 1} : Finset ℚ)) ∧
      eval x (X 0 * X 1 + X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ by simp, ?_⟩
  simp only [map_add, map_mul, map_pow, eval_X]
  norm_num

private lemma finOne_witness_coeff (u : Fin 1 →₀ ℕ) :
    ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ).coeff u =
      (if Finsupp.single 0 2 = u then 1 else 0) -
        (if Finsupp.single 0 1 = u then 1 else 0) := by
  have hring : ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ) = X 0 ^ 2 - X 0 := by ring
  have h2 : (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = monomial (Finsupp.single 0 2) 1 := by
    rw [X_pow_eq_monomial]
  have h1 : (X 0 : MvPolynomial (Fin 1) ℚ) = monomial (Finsupp.single 0 1) 1 := by
    rw [X]
  rw [hring, h2, h1]
  simp [eq_comm (a := u)]

/-- Sharpness of maximality: `g = (X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ` has nonzero
coefficient at `t₁ = Finsupp.single 0 1`, yet `t₁` is not maximal in `g`. -/
theorem not_isMaximalMonomial_finOne_witness :
    ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ).coeff (Finsupp.single 0 1) ≠ 0 ∧
      ¬ ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ).IsMaximalMonomial (Finsupp.single 0 1) := by
  have hne21 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single 0 1 := by
    intro h
    have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    simp at h0
  refine ⟨?_, fun hmax ↦ ?_⟩
  · rw [finOne_witness_coeff, ite_eq_right hne21, ite_eq_left rfl]
    norm_num
  · have h2 : ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ).coeff (Finsupp.single 0 2) ≠ 0 := by
      rw [finOne_witness_coeff, ite_eq_left rfl, ite_eq_right hne21.symm]
      norm_num
    have hle : Finsupp.single (0 : Fin 1) 1 ≤ Finsupp.single 0 2 := fun i ↦ by
      fin_cases i
      simp
    exact hne21 (hmax.eq_of_le h2 hle)

/-- Sharpness of the cardinality bound: in `g = (X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ`, the
monomial `t₂ = Finsupp.single 0 2` is maximal, while on `S = fun _ ↦ {0, 1}` we have
`#(S 0) = 2 = t₂ 0`. -/
theorem isMaximalMonomial_finOne_sharpness_witness :
    ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ).IsMaximalMonomial (Finsupp.single 0 2) := by
  have hne12 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    simp at h0
  refine ⟨?_, fun u hu htu ↦ ?_⟩
  · rw [finOne_witness_coeff, ite_eq_left rfl, ite_eq_right hne12]
    norm_num
  · rw [finOne_witness_coeff] at hu
    by_cases hu2 : Finsupp.single (0 : Fin 1) 2 = u
    · exact hu2.symm
    · rw [ite_eq_right hu2, zero_sub, neg_ne_zero] at hu
      have hu1 : Finsupp.single (0 : Fin 1) 1 = u := by
        by_contra h1
        rw [ite_eq_right h1] at hu
        exact hu rfl
      have h0 := htu 0
      rw [← hu1] at h0
      simp at h0

/-- Vanishing witness on `S = fun _ ↦ ({0, 1} : Finset ℚ)` for `g = (X 0 - 1) * X 0`, showing
both that non-maximal monomials (`t₁ = 1 < 2 = #(S 0)`) can fail Lasoń's conclusion and that
maximal monomials (`t₂ = 2 = #(S 0)`) require strict inequality `t i < #(S i)`. -/
theorem eval_eq_zero_finOne_witness :
    ∀ x : Fin 1 → ℚ, (∀ i, x i ∈ ({0, 1} : Finset ℚ)) →
      eval x ((X 0 - 1) * X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by
  intro x hx
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx 0
  simp only [map_mul, map_sub, map_one, eval_X]
  rcases hx0 with h0 | h1
  · simp [h0]
  · simp [h1]

end Witnesses

end MvPolynomial
