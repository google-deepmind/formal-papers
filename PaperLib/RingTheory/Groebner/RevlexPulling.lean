/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse-Lexicographic Pulling Reductions and Toric Degree Invariance

This module develops under standard Lean axioms the binomial, Stanley–Reisner,
reverse-lexicographic, subspace-avoidance, and rational-span descent lemmas underlying the
Sturmfels–Sullivant characterization of 2-level toric configurations:

1. **Hyperplane degree and affine-sum invariance**: when a lattice configuration
   `a : I → (S →₀ ℕ)` satisfies `∑ j, w j * a i j = 1` for all `i : I`, any binomial relation
   `linearCombination ℕ a u = linearCombination ℕ a v` preserves total degree `u.degree = v.degree`
   and weighted evaluation `∑ i, u i * φ (aR i)` along any real affine functional `φ`.
2. **Toric initial-ideal reduction and Stanley–Reisner minimality**: monomial membership in
   `m.initialIdeal (toricIdeal ℂ a)` yields a strictly `m`-smaller binomial partner below the
   exponent, every exponent reduces modulo `toricIdeal ℂ a` to a face of the Stanley–Reisner
   complex, and squarefreeness forbids strictly reducing any exponent supported on such a face.
3. **Graded reverse-lexicographic trailing-variable comparison and rational descent**: variable
   orderings placing `p` penultimate and `q` last detect strict exponent drops in `q` or `p`,
   spanning sets avoid finite families of proper subspaces by positive `ℕ`-combinations, and
   `ℝ`-span membership among rational vectors descends to `ℚ`-span membership.

## Main results

- `PaperLib.MvPolynomial.sum_natCast_mul_coord_eq`
- `PaperLib.MvPolynomial.degree_eq_of_linearCombination_eq`
- `PaperLib.MvPolynomial.sum_affineMap_eq_of_linearCombination_eq`
- `PaperLib.MvPolynomial.squarefreeMonomial_support_mem_of_isSquarefree`
- `PaperLib.MvPolynomial.leadingTerm_monomial_sub_monomial`
- `PaperLib.MvPolynomial.exists_lt_of_monomial_mem_initialIdeal_toric`
- `PaperLib.MvPolynomial.not_lt_of_support_subset_stanleyReisner`
- `PaperLib.MvPolynomial.exists_minimal_mem_stanleyReisner`
- `PaperLib.MvPolynomial.comapEquiv_degRevLex_lt_of_max`
- `PaperLib.MvPolynomial.le_apply_of_comapEquiv_degRevLex_le_max`
- `PaperLib.MvPolynomial.comapEquiv_degRevLex_lt_of_penultimate`
- `PaperLib.MvPolynomial.exists_equiv_fin_penultimate_last`
- `PaperLib.MvPolynomial.exists_nat_combo_notMem_subspaces`
- `PaperLib.MvPolynomial.exists_rat_linearCombination_of_mem_real_span`

## References

- B. Sturmfels, *Gröbner Bases and Convex Polytopes*, Univ. Lecture Ser. **8**, American
  Mathematical Society, Providence, RI, 1996, doi:10.1090/ulect/008.
- S. Sullivant, *Compressed polytopes and statistical disclosure limitation*, Tohoku Math. J.
  **58** (2006), 433–445, doi:10.2748/tmj/1163775139.
- J. Herzog and T. Hibi, *Monomial Ideals*, Grad. Texts in Math. **260**, Springer, London, 2011,
  doi:10.1007/978-0-85729-106-6.
* J. A. De Loera, C. Hillar, P. N. Malkin, M. Omar, *Recognizing Graph Theoretic Properties with
  Polynomial Ideals*, arXiv:1002.4435 (2010) (source licensed under CC BY 3.0).
-/

public section

open _root_.MvPolynomial
open scoped MonomialOrder

namespace PaperLib.MvPolynomial

/-! ### 1. Hyperplane degree and affine-functional invariance -/

private theorem degree_natCast_eq_sum {I : Type*} [Fintype I] (z : I →₀ ℕ) :
    (z.degree : ℝ) = ∑ i : I, (z i : ℝ) := by
  classical
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact Finset.sum_subset (Finset.subset_univ z.support) fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero]

/-- Coordinatewise real equality of weighted sums attached to a toric `ℕ`-linear relation. -/
theorem sum_natCast_mul_coord_eq {I S : Type*} [Fintype I]
    {a : I → (S →₀ ℕ)} {u v : I →₀ ℕ}
    (huv : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v) (j : S) :
    ∑ i : I, (u i : ℝ) * ((a i j : ℕ) : ℝ) = ∑ i : I, (v i : ℝ) * ((a i j : ℕ) : ℝ) := by
  have hj : (Finsupp.linearCombination ℕ a u) j = (Finsupp.linearCombination ℕ a v) j :=
    congrArg (fun f : S →₀ ℕ ↦ f j) huv
  have hlin (z : I →₀ ℕ) :
      (((Finsupp.linearCombination ℕ a z) j : ℕ) : ℝ) =
        ∑ i : I, (z i : ℝ) * ((a i j : ℕ) : ℝ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [sum_apply, smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  have hjR :
      (((Finsupp.linearCombination ℕ a u) j : ℕ) : ℝ) =
        (((Finsupp.linearCombination ℕ a v) j : ℕ) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) hj
  rwa [hlin u, hlin v] at hjR

/-- When `a` lies on an affine hyperplane `∑ j, w j * a i j = 1`, equal `ℕ`-linear combinations of
`a` have equal total degree. -/
theorem degree_eq_of_linearCombination_eq {I S : Type*} [Finite I] [Fintype S]
    {a : I → (S →₀ ℕ)} {w : S → ℝ}
    (hw : ∀ i : I, ∑ j : S, w j * ((a i j : ℕ) : ℝ) = 1)
    {u v : I →₀ ℕ}
    (huv : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v) :
    u.degree = v.degree := by
  cases nonempty_fintype I
  have hsum (z : I →₀ ℕ) :
      (z.degree : ℝ) = ∑ j : S, w j * ∑ i : I, (z i : ℝ) * ((a i j : ℕ) : ℝ) := by
    rw [degree_natCast_eq_sum z]
    calc
      ∑ i : I, (z i : ℝ) = ∑ i : I, (z i : ℝ) * ∑ j : S, w j * ((a i j : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hw i, mul_one]
      _ = ∑ i : I, ∑ j : S, (z i : ℝ) * (w j * ((a i j : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : S, ∑ i : I, w j * ((z i : ℝ) * ((a i j : ℕ) : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : S, w j * ∑ i : I, (z i : ℝ) * ((a i j : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hR : (u.degree : ℝ) = (v.degree : ℝ) := by
    rw [hsum u, hsum v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_natCast_mul_coord_eq huv j]
  exact Nat.cast_injective hR

/-- When `a` lies on an affine hyperplane `∑ j, w j * a i j = 1`, any real affine functional `φ`
has equal `u`-weighted and `v`-weighted sums whenever `u` and `v` have equal `a`-combinations. -/
theorem sum_affineMap_eq_of_linearCombination_eq {I S : Type*} [Fintype I] [Fintype S]
    {a : I → (S →₀ ℕ)} {w : S → ℝ}
    (hw : ∀ i : I, ∑ j : S, w j * ((a i j : ℕ) : ℝ) = 1)
    (φ : (S → ℝ) →ᵃ[ℝ] ℝ) {u v : I →₀ ℕ}
    (huv : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v) :
    ∑ i : I, (u i : ℝ) * φ (fun j ↦ ((a i j : ℕ) : ℝ)) =
      ∑ i : I, (v i : ℝ) * φ (fun j ↦ ((a i j : ℕ) : ℝ)) := by
  classical
  have hφ (x : S → ℝ) : φ x = φ 0 + ∑ j : S, φ.linear (Pi.single j 1) * x j := by
    have hvadd : φ x = φ 0 + φ.linear x := by
      simpa [vadd_eq_add, add_comm] using φ.map_vadd 0 x
    rw [hvadd]
    congr 1
    have hx : x = ∑ j : S, x j • Pi.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hexp (z : I →₀ ℕ) :
      ∑ i : I, (z i : ℝ) * φ (fun j ↦ ((a i j : ℕ) : ℝ)) =
        (z.degree : ℝ) * φ 0 +
          ∑ j : S, φ.linear (Pi.single j 1) * ∑ i : I, (z i : ℝ) * ((a i j : ℕ) : ℝ) := by
    calc
      ∑ i : I, (z i : ℝ) * φ (fun j ↦ ((a i j : ℕ) : ℝ))
        = ∑ i : I, ((z i : ℝ) * φ 0 +
            ∑ j : S, (z i : ℝ) * (φ.linear (Pi.single j 1) * ((a i j : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hφ, mul_add, Finset.mul_sum]
      _ = (∑ i : I, (z i : ℝ)) * φ 0 +
            ∑ j : S, ∑ i : I, φ.linear (Pi.single j 1) * ((z i : ℝ) * ((a i j : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (z.degree : ℝ) * φ 0 +
            ∑ j : S, φ.linear (Pi.single j 1) * ∑ i : I, (z i : ℝ) * ((a i j : ℕ) : ℝ) := by
          rw [← degree_natCast_eq_sum z]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp u, hexp v, degree_eq_of_linearCombination_eq hw huv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_natCast_mul_coord_eq huv j]

/-! ### 2. Toric initial-ideal reduction and Stanley–Reisner minimality -/

/-- In a squarefree monomial ideal `J`, membership of `monomial u 1` implies membership of the
radical monomial `squarefreeMonomial R u.support`. -/
theorem squarefreeMonomial_support_mem_of_isSquarefree {ι R : Type*} [CommSemiring R]
    [Nontrivial R] {J : Ideal (MvPolynomial ι R)} (hJ : IsSquarefreeMonomialIdeal J)
    {u : ι →₀ ℕ} (hu : monomial u (1 : R) ∈ J) :
    squarefreeMonomial R u.support ∈ J := by
  classical
  have hmem : monomial u (1 : R) ∈ stanleyReisnerIdeal R (stanleyReisnerComplex J) :=
    (isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hJ).symm ▸ hu
  have hu_supp : u ∈ (monomial u (1 : R)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self u
  have hnot := (mem_stanleyReisnerIdeal_iff R).mp hmem u hu_supp
  rwa [coe_mem_stanleyReisnerComplex_iff, not_not] at hnot

/-- Leading term of a pure binomial `monomial u 1 - monomial v 1` when `v ≺[m] u`. -/
theorem leadingTerm_monomial_sub_monomial {σ R : Type*} [CommRing R] [Nontrivial R]
    (m : MonomialOrder σ) {u v : σ →₀ ℕ} (hvu : v ≺[m] u) :
    m.leadingTerm (monomial u (1 : R) - monomial v 1) = monomial u (1 : R) := by
  classical
  have hlt : m.degree (monomial v (1 : R)) ≺[m] m.degree (monomial u (1 : R)) := by
    simpa [MonomialOrder.degree_monomial] using hvu
  rw [m.leadingTerm_sub_of_lt hlt, m.leadingTerm_monomial]

/-- Any monomial `monomial γ 1` in `m.initialIdeal (toricIdeal ℂ a)` dominates an exponent `β ≤ γ`
admitting `α ≺[m] β` with the same `a`-linear combination. -/
theorem exists_lt_of_monomial_mem_initialIdeal_toric {I S : Type*}
    {a : I → (S →₀ ℕ)} {m : MonomialOrder I} {γ : I →₀ ℕ}
    (hmem : monomial γ (1 : ℂ) ∈ m.initialIdeal (TauCeti.toricIdeal ℂ a)) :
    ∃ α β : I →₀ ℕ,
      β ≤ γ ∧
      Finsupp.linearCombination ℕ a α = Finsupp.linearCombination ℕ a β ∧
      α ≺[m] β := by
  classical
  obtain ⟨f, hfI, hf0, hfdeg⟩ := MonomialOrder.monomial_mem_initialIdeal_iff.1 hmem
  let β := m.degree f
  have hβ_mem : β ∈ f.support := m.degree_mem_support hf0
  have hex : ∃ α ∈ f.support, α ≠ β ∧
      Finsupp.linearCombination ℕ a α = Finsupp.linearCombination ℕ a β := by
    by_contra! hall
    have hcoeff_ev :
        (aeval (fun i ↦ AddMonoidAlgebra.single (a i) (1 : ℂ)) f).coeff
          (Finsupp.linearCombination ℕ a β) = 0 := by
      rw [TauCeti.mem_toricIdeal_iff.1 hfI]
      rfl
    have hcoeff_sum :
        (aeval (fun i ↦ AddMonoidAlgebra.single (a i) (1 : ℂ)) f).coeff
          (Finsupp.linearCombination ℕ a β) = f.coeff β := by
      conv_lhs => rw [f.as_sum, map_sum]
      simp only [TauCeti.aeval_single_monomial, AddMonoidAlgebra.coeff_sum,
        AddMonoidAlgebra.coeff_single, sum_apply]
      simp_rw [Finsupp.single_apply]
      rw [Finset.sum_eq_single β]
      · simp
      · intro α hαf hαβ
        rw [ite_eq_right]
        intro heq
        exact False.elim (hall α hαf hαβ heq.symm)
      · intro hnot
        exact absurd hβ_mem hnot
    rw [hcoeff_sum] at hcoeff_ev
    exact mem_support_iff.1 hβ_mem hcoeff_ev
  obtain ⟨α, hαf, hαβ, hlin⟩ := hex
  have hle : m.toSyn α ≤ m.toSyn β := m.le_degree hαf
  have hne : m.toSyn α ≠ m.toSyn β := fun h ↦ hαβ (m.toSyn.injective h)
  exact ⟨α, β, hfdeg, hlin, lt_of_le_of_ne hle hne⟩

private theorem monomial_mem_of_support_subset {I R : Type*} [CommSemiring R]
    {J : Ideal (MvPolynomial I R)} {σ : Finset I}
    (hσ : squarefreeMonomial R σ ∈ J) {w : I →₀ ℕ}
    (hw : ∀ i ∈ σ, 1 ≤ w i) :
    monomial w (1 : R) ∈ J := by
  classical
  let s : I →₀ ℕ := ∑ i ∈ σ, Finsupp.single i 1
  have hsw : s ≤ w := fun i ↦ by
    by_cases hi : i ∈ σ
    · have hs1 : s i = 1 := by
        simp [s, sum_apply, Finsupp.single_apply, hi]
      rw [hs1]
      exact hw i hi
    · have hs0 : s i = 0 := by
        simp [s, sum_apply, Finsupp.single_apply, hi]
      rw [hs0]
      exact Nat.zero_le _
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp hsw
  have hsf : squarefreeMonomial R σ = monomial s 1 := squarefreeMonomial_eq_monomial R σ
  have hmul : monomial w (1 : R) = squarefreeMonomial R σ * monomial d 1 := by
    rw [hsf, monomial_mul_monomial, one_mul, ← hd]
  rw [hmul]
  exact Ideal.mul_mem_right _ _ hσ

/-- When `m.initialIdeal (toricIdeal ℂ a)` is squarefree and `σ` is a face of its Stanley–Reisner
complex, no `β` supported inside `σ` admits `α ≺[m] β` with the same `a`-combination. -/
theorem not_lt_of_support_subset_stanleyReisner {I S : Type*}
    {a : I → (S →₀ ℕ)} {m : MonomialOrder I}
    (hsq : IsSquarefreeMonomialIdeal (m.initialIdeal (TauCeti.toricIdeal ℂ a)))
    {σ : Finset I}
    (hσ : (σ : Set I) ∈ stanleyReisnerComplex (m.initialIdeal (TauCeti.toricIdeal ℂ a)))
    {α β : I →₀ ℕ} (hβσ : (β.support : Set I) ⊆ (σ : Set I))
    (hlin : Finsupp.linearCombination ℕ a α = Finsupp.linearCombination ℕ a β) :
    ¬ α ≺[m] β := by
  classical
  intro hlt
  have hbin : monomial β (1 : ℂ) - monomial α 1 ∈ TauCeti.toricIdeal ℂ a :=
    TauCeti.monomial_sub_monomial_mem_toricIdeal hlin.symm
  have hmon : monomial β (1 : ℂ) ∈ m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
    leadingTerm_monomial_sub_monomial (R := ℂ) m hlt ▸
      MonomialOrder.leadingTerm_mem_initialIdeal hbin
  have hsf_β : squarefreeMonomial ℂ β.support ∈ m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
    squarefreeMonomial_support_mem_of_isSquarefree hsq hmon
  obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset ℂ (Finset.coe_subset.mp hβσ)
  have hsf_σ : squarefreeMonomial ℂ σ ∈ m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
    hq ▸ Ideal.mul_mem_right q _ hsf_β
  exact (coe_mem_stanleyReisnerComplex_iff.mp hσ) hsf_σ

/-- Every exponent `u : I →₀ ℕ` reduces to an `m`-minimal representative `w ≼[m] u` with the same
`a`-combination whose support lies in `stanleyReisnerComplex (m.initialIdeal (toricIdeal ℂ a))`. -/
theorem exists_minimal_mem_stanleyReisner {I S : Type*}
    (a : I → (S →₀ ℕ)) (m : MonomialOrder I) (u : I →₀ ℕ) :
    ∃ w : I →₀ ℕ,
      Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a u ∧
      w ≼[m] u ∧
      (w.support : Set I) ∈
        stanleyReisnerComplex (m.initialIdeal (TauCeti.toricIdeal ℂ a)) := by
  classical
  let T : Set m.syn :=
    {s | ∃ w : I →₀ ℕ, m.toSyn w = s ∧
      Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a u}
  have huT : m.toSyn u ∈ T := ⟨u, rfl, rfl⟩
  have hT_ne : T.Nonempty := ⟨m.toSyn u, huT⟩
  obtain ⟨w, hw_syn, hw_lin⟩ := WellFounded.min_mem wellFounded_lt T hT_ne
  have hwu : w ≼[m] u := by
    rw [hw_syn]
    exact not_lt.mp fun hlt ↦ WellFounded.not_lt_min wellFounded_lt T huT hlt
  refine ⟨w, hw_lin, hwu, ?_⟩
  rw [coe_mem_stanleyReisnerComplex_iff]
  intro hsf_mem
  have hw_pos : ∀ i ∈ w.support, 1 ≤ w i := fun i hi ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hw_mem : monomial w (1 : ℂ) ∈ m.initialIdeal (TauCeti.toricIdeal ℂ a) :=
    monomial_mem_of_support_subset hsf_mem hw_pos
  obtain ⟨α, β, hβw, hαβ_lin, hαβ_lt⟩ := exists_lt_of_monomial_mem_initialIdeal_toric hw_mem
  obtain ⟨γ, hγ⟩ := le_iff_exists_add.mp hβw
  let w' : I →₀ ℕ := α + γ
  have hw'T : m.toSyn w' ∈ T := ⟨w', rfl, by
    rw [show w' = α + γ from rfl, map_add, hαβ_lin, ← map_add, ← hγ, hw_lin]⟩
  have hw'_lt : m.toSyn w' < WellFounded.min wellFounded_lt T hT_ne := by
    rw [← hw_syn, hγ, map_add, map_add]
    exact add_lt_add_left hαβ_lt (m.toSyn γ)
  exact WellFounded.not_lt_min wellFounded_lt T hw'T hw'_lt

/-! ### 3. Reverse-lexicographic trailing-variable comparison, subspace avoidance, and `ℚ`-span -/

private theorem mapDomain_degree_eq {I τ : Type*} (e : I ≃ τ) (u : I →₀ ℕ) :
    (u.mapDomain e).degree = u.degree := by
  change (u.mapDomain e).sum (fun _ k ↦ k) = u.sum (fun _ k ↦ k)
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Under `degRevLex.comapEquiv e` with `q` placed last (`e x ≤ e q`), among equal-degree
exponents a larger coordinate at `q` is strictly smaller in `degRevLex`. -/
theorem comapEquiv_degRevLex_lt_of_max {I : Type*} {n : ℕ}
    (e : I ≃ Fin n) {q : I} (hq : ∀ x : I, e x ≤ e q)
    {u v : I →₀ ℕ} (hdeg : u.degree = v.degree) (huv : u q < v q) :
    v ≺[TauCeti.MonomialOrder.degRevLex.comapEquiv e] u := by
  rw [MonomialOrder.comapEquiv_lt_iff, TauCeti.MonomialOrder.degRevLex_lt_iff,
    TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex, mapDomain_degree_eq]
  refine Or.inr ⟨hdeg.symm, e q, fun j hj ↦ ?_, ?_⟩
  · exact absurd hj (not_lt_of_ge (by simpa using hq (e.symm j)))
  · simpa [Finsupp.mapDomain_apply_of_injective e.injective] using huv

/-- Under `degRevLex.comapEquiv e` with `q` placed last, `w ≼ u` and `w.degree = u.degree` force
`u q ≤ w q`. -/
theorem le_apply_of_comapEquiv_degRevLex_le_max {I : Type*} {n : ℕ}
    (e : I ≃ Fin n) {q : I} (hq : ∀ x : I, e x ≤ e q)
    {w u : I →₀ ℕ} (hdeg : w.degree = u.degree)
    (hwu : w ≼[TauCeti.MonomialOrder.degRevLex.comapEquiv e] u) :
    u q ≤ w q := by
  by_contra! hlt
  have hgt := comapEquiv_degRevLex_lt_of_max e hq hdeg hlt
  exact not_lt_of_ge hwu hgt

/-- Under `degRevLex.comapEquiv e` with `q` last and `p` penultimate (`x ≠ q → e x ≤ e p`),
equal-degree exponents agreeing at `q` with `u p < v p` satisfy `v ≺ u`. -/
theorem comapEquiv_degRevLex_lt_of_penultimate {I : Type*} {n : ℕ}
    (e : I ≃ Fin n) {p q : I} (hp : ∀ x : I, x ≠ q → e x ≤ e p)
    {u v : I →₀ ℕ} (hdeg : u.degree = v.degree) (huq : u q = v q) (hup : u p < v p) :
    v ≺[TauCeti.MonomialOrder.degRevLex.comapEquiv e] u := by
  rw [MonomialOrder.comapEquiv_lt_iff, TauCeti.MonomialOrder.degRevLex_lt_iff,
    TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex, mapDomain_degree_eq]
  refine Or.inr ⟨hdeg.symm, e p, fun j hj ↦ ?_, ?_⟩
  · by_cases hxq : e.symm j = q
    · have hjq : j = e q := by
        simpa [hxq] using (e.apply_symm_apply j).symm
      rw [hjq]
      simpa [Finsupp.mapDomain_apply_of_injective e.injective] using huq.symm
    · have hle : j ≤ e p := by
        simpa using hp (e.symm j) hxq
      exact absurd hj (not_lt_of_ge hle)
  · simpa [Finsupp.mapDomain_apply_of_injective e.injective] using hup

/-- For any distinct elements `p ≠ q` in a finite type `I`, there exists an enumeration
`e : I ≃ Fin (Fintype.card I)` placing `q` last and `p` second-to-last. -/
theorem exists_equiv_fin_penultimate_last {I : Type*} [Fintype I]
    {p q : I} (hpq : p ≠ q) :
    ∃ e : I ≃ Fin (Fintype.card I),
      (∀ x : I, e x ≤ e q) ∧ (∀ x : I, x ≠ q → e x ≤ e p) := by
  classical
  let e₀ : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let rankKey : I → Fin 3 := fun x ↦
    if x = q then 2 else if x = p then 1 else 0
  let key : I → Fin 3 ×ₗ Fin (Fintype.card I) := fun x ↦ toLex (rankKey x, e₀ x)
  have hkey_inj : Function.Injective key := fun x y h ↦
    e₀.injective (congrArg Prod.snd (congrArg ofLex h))
  let S_img : Finset (Fin 3 ×ₗ Fin (Fintype.card I)) := Finset.univ.image key
  have hcard : S_img.card = Fintype.card I := Finset.card_image_of_injective _ hkey_inj
  let eqvImg : I ≃ S_img :=
    Equiv.ofBijective (fun x ↦ ⟨key x, Finset.mem_image_of_mem key (Finset.mem_univ x)⟩)
      ⟨fun x y h ↦ hkey_inj (congrArg Subtype.val h), fun y ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
        exact ⟨x, Subtype.ext hx⟩⟩
  let ordFin : S_img ≃o Fin (Fintype.card I) := (S_img.orderIsoOfFin hcard).symm
  let e : I ≃ Fin (Fintype.card I) := eqvImg.trans ordFin.toEquiv
  have hmono : ∀ a b : I, key a ≤ key b → e a ≤ e b := fun a b hab ↦
    ordFin.monotone (Subtype.mk_le_mk.mpr hab)
  refine ⟨e, fun x ↦ hmono x q ?_, fun x hxq ↦ hmono x p ?_⟩
  · by_cases hxq : x = q
    · subst hxq
      exact le_rfl
    · refine le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_))
      dsimp [rankKey]
      rw [ite_eq_right hxq, ite_eq_left rfl]
      split_ifs
      · decide
      · decide
  · by_cases hxp : x = p
    · subst hxp
      exact le_rfl
    · refine le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_))
      dsimp [rankKey]
      rw [ite_eq_right hxq, ite_eq_right hxp, ite_eq_right hpq, ite_eq_left rfl]
      decide

/-- If `{v i : i ∈ F}` spans a real vector space `E`, there exists a strictly positive integer
weighting `c : I → ℕ` on `F` whose linear combination avoids every member of a finite family of
proper subspaces of `E`. -/
theorem exists_nat_combo_notMem_subspaces {I E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Finset I} {v : I → E} (hspan : Submodule.span ℝ (v '' (F : Set I)) = ⊤)
    (Wset : Finset (Submodule ℝ E)) (hW : ∀ W ∈ Wset, W ≠ ⊤) :
    ∃ c : I → ℕ, (∀ i ∈ F, 1 ≤ c i) ∧
      ∀ W ∈ Wset, ∑ i ∈ F, (c i : ℝ) • v i ∉ W := by
  classical
  induction Wset using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | insert W₀ Ws _ ih =>
    obtain ⟨c, hc_pos, hc_Ws⟩ := ih (fun W hW_mem ↦ hW W (Finset.mem_insert_of_mem hW_mem))
    let x : E := ∑ i ∈ F, (c i : ℝ) • v i
    by_cases hx0 : x ∉ W₀
    · refine ⟨c, hc_pos, fun W hW_mem ↦ ?_⟩
      rcases Finset.mem_insert.mp hW_mem with rfl | hmem
      · exact hx0
      · exact hc_Ws W hmem
    · rw [not_not] at hx0
      have hW₀_ne : W₀ ≠ ⊤ := hW W₀ (Finset.mem_insert_self W₀ Ws)
      have hex_i₀ : ∃ i₀ ∈ F, v i₀ ∉ W₀ := by
        by_contra! hall
        have hle : Submodule.span ℝ (v '' (F : Set I)) ≤ W₀ := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          exact hall i (Finset.mem_coe.mp hi)
        rw [hspan, top_le_iff] at hle
        exact hW₀_ne hle
      obtain ⟨i₀, hi₀F, hi₀W₀⟩ := hex_i₀
      let T : Finset ℕ := Finset.Icc 1 (Ws.card + 1)
      let bad : Finset ℕ := Ws.biUnion fun W ↦ T.filter fun t : ℕ ↦ (t : ℝ) • x + v i₀ ∈ W
      have hbad_card : bad.card ≤ Ws.card := by
        calc
          bad.card ≤ ∑ W ∈ Ws, (T.filter fun t : ℕ ↦ (t : ℝ) • x + v i₀ ∈ W).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _W ∈ Ws, 1 := by
            refine Finset.sum_le_sum fun W hW_mem ↦ Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
            by_contra hne
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • x ∈ W := by
              have hdiff := W.sub_mem h1 h2
              rwa [add_sub_add_right_eq_sub, ← sub_smul] at hdiff
            have htr : ((t₁ : ℝ) - (t₂ : ℝ)) ≠ 0 :=
              sub_ne_zero.mpr (Nat.cast_injective.ne hne)
            have hxW : x ∈ W := by
              simpa [htr] using W.smul_mem ((t₁ : ℝ) - (t₂ : ℝ))⁻¹ hsub
            exact hc_Ws W hW_mem hxW
          _ = Ws.card := by simp
      have hT_card : T.card = Ws.card + 1 := by
        simp [T]
      have hex_t : (T \ bad).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : T ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨t, ht_mem⟩ := hex_t
      obtain ⟨htT, ht_not_bad⟩ := Finset.mem_sdiff.mp ht_mem
      have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp htT).1
      let c' : I → ℕ := fun i ↦ t * c i + if i = i₀ then 1 else 0
      have hc'_sum : ∑ i ∈ F, (c' i : ℝ) • v i = (t : ℝ) • x + v i₀ := by
        have hsplit (i : I) :
            (c' i : ℝ) • v i = (t : ℝ) • ((c i : ℝ) • v i) +
              (if i = i₀ then (1 : ℝ) else 0) • v i := by
          dsimp [c']
          split_ifs
          · push_cast
            rw [add_smul, mul_smul, one_smul]
          · push_cast
            rw [add_zero, mul_smul, zero_smul, add_zero]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum]
        congr 1
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hii₀
          simp [hii₀]
        · intro hnot
          exact absurd hi₀F hnot
      refine ⟨c', fun i hi ↦ ?_, fun W hW_mem ↦ ?_⟩
      · dsimp [c']
        exact le_trans (Nat.mul_le_mul ht_pos (hc_pos i hi)) (Nat.le_add_right _ _)
      · rw [hc'_sum]
        rcases Finset.mem_insert.mp hW_mem with hWW₀ | hmem
        · rw [hWW₀]
          intro hmem0
          have hv0 : v i₀ ∈ W₀ := by
            have hsub := W₀.sub_mem hmem0 (W₀.smul_mem (t : ℝ) hx0)
            simpa using hsub
          exact hi₀W₀ hv0
        · intro hmemW
          exact ht_not_bad (Finset.mem_biUnion.mpr ⟨W, hmem, Finset.mem_filter.mpr ⟨htT, hmemW⟩⟩)

/-- If the real cast of `a p` lies in the `ℝ`-span of `{a i : i ∈ K}` in `S → ℝ`, then `a p` is
already a `ℚ`-linear combination of `{a i : i ∈ K}` in `S → ℚ`. -/
theorem exists_rat_linearCombination_of_mem_real_span {I S : Type*} [Finite S]
    {a : I → (S →₀ ℕ)} (K : Finset I) {p : I}
    (hp : (fun j : S ↦ ((a p j : ℕ) : ℝ)) ∈
      Submodule.span ℝ ((fun i j ↦ ((a i j : ℕ) : ℝ)) '' (K : Set I))) :
    ∃ μ : I → ℚ, ∀ j : S,
      ((a p j : ℕ) : ℚ) = ∑ i ∈ K, μ i * ((a i j : ℕ) : ℚ) := by
  classical
  cases nonempty_fintype S
  let aQ : I → (S → ℚ) := fun i j ↦ ((a i j : ℕ) : ℚ)
  let U : Submodule ℚ (S → ℚ) := Submodule.span ℚ (aQ '' (K : Set I))
  have hpU : aQ p ∈ U := by
    by_contra hnot
    obtain ⟨f, hfp, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let d : S → ℝ := fun j ↦ (f (Pi.single j 1) : ℝ)
    let φR : (S → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ j : S, d j * x j
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hf_eq (z : S → ℚ) : (f z : ℝ) = φR (fun j ↦ (z j : ℝ)) := by
      have hz : z = ∑ j : S, z j • Pi.single j (1 : ℚ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hz, map_sum]
      simp only [map_smul, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, φR, LinearMap.coe_mk,
        AddHom.coe_mk, d]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hker : Submodule.span ℝ ((fun i j ↦ ((a i j : ℕ) : ℝ)) '' (K : Set I)) ≤
        LinearMap.ker φR := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hiU : aQ i ∈ U := Submodule.subset_span ⟨i, hi, rfl⟩
      have hfi0 : f (aQ i) = 0 :=
        (Submodule.eq_bot_iff _).mp hfU (f (aQ i)) ⟨aQ i, hiU, rfl⟩
      have hcast : (f (aQ i) : ℝ) = φR (fun j ↦ ((a i j : ℕ) : ℝ)) := by
        simpa [aQ] using hf_eq (aQ i)
      rw [← hcast, hfi0, Rat.cast_zero]
    have hp0 : φR (fun j ↦ ((a p j : ℕ) : ℝ)) = 0 := hker hp
    have hfpR : (f (aQ p) : ℝ) = 0 := by
      simpa [aQ, hp0] using hf_eq (aQ p)
    exact hfp (Rat.cast_eq_zero.mp hfpR)
  rw [Submodule.mem_span_image_finset_iff_exists_fun] at hpU
  obtain ⟨μ, hμ⟩ := hpU
  refine ⟨fun i ↦ if hi : i ∈ K then μ ⟨i, hi⟩ else 0, fun j ↦ ?_⟩
  have hj : aQ p j = (∑ i : K, μ i • aQ i.val) j := (congrFun hμ j).symm
  change aQ p j = ∑ i ∈ K, (if hi : i ∈ K then μ ⟨i, hi⟩ else 0) * aQ i j
  rw [hj, Finset.sum_apply, ← Finset.sum_attach K]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.property, aQ]

end PaperLib.MvPolynomial

end
