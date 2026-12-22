/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.InitialIdealDim

import PaperLib.RingTheory.Groebner.MinimalBasis
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Möller's S-Polynomial Chain Criterion and Radicality from Squarefree Initial Ideals

This module formalizes two foundational Gröbner-basis criteria on `MvPolynomial σ R` under
standard Lean axioms:

1. **Möller's S-polynomial chain criterion** (`MonomialOrder.HasSPolynomialChain`,
   `MonomialOrder.isGroebnerBasis_span_iff_hasSPolynomialChain`): over any commutative ring `R`, a
   subset `G ⊆ MvPolynomial σ R` whose nonzero elements have unit leading coefficients is a Gröbner
   basis of `Ideal.span G` if and only if every pair of nonzero elements `f, g ∈ G` is connected by
   a finite chain `f = M₀, M₁, …, Mₖ = g` in `G \ {0}` with `m.degree (M i) ≤ m.degree f ⊔
   m.degree g` whose consecutive S-polynomials `m.sPolynomial (M i.castSucc) (M i.succ)` expand as
   finite sums `∑ j, monomial (α j) (c j) * P j` (`P j ∈ G`) of nonzero terms strictly below
   `m.degree (M i.castSucc) ⊔ m.degree (M i.succ)`.
2. **Radicality transfer from initial ideals and squarefree Gröbner bases**
   (`MvPolynomial.isRadical_span_monomial_of_squarefree`, `MonomialOrder.isRadical_of_initialIdeal`,
   `MonomialOrder.IsGroebnerBasis.isRadical_of_squarefree`): over any commutative ring `R`, if
   `(m.initialIdeal I).IsRadical` then `I.IsRadical`; consequently, over any reduced commutative
   ring `R`, any Gröbner basis of `I` whose nonzero elements have unit leading coefficients and
   squarefree leading exponents (`∀ i, m.degree g i ≤ 1`) witnesses that both `m.initialIdeal I`
   and `I` are radical.

## Main definitions

- `MonomialOrder.HasSPolynomialChain`: S-polynomial chain relation between two generators in `G`.

## Main results

- S-polynomial chain combinators: `MonomialOrder.hasSPolynomialChain_iff`,
  `MonomialOrder.HasSPolynomialChain.refl`, `MonomialOrder.HasSPolynomialChain.symm`,
  `MonomialOrder.HasSPolynomialChain.mono`,
  `MonomialOrder.HasSPolynomialChain.of_sPolynomial_eq_sum`,
  `MonomialOrder.HasSPolynomialChain.of_isRemainder_zero`,
  `MonomialOrder.HasSPolynomialChain.of_disjoint_support`,
  `MonomialOrder.HasSPolynomialChain.trans_of_degree_le`.
- Möller's chain criterion and superset stability:
  `MonomialOrder.isGroebnerBasis_span_of_hasSPolynomialChain`,
  `MonomialOrder.isGroebnerBasis_span_iff_hasSPolynomialChain`,
  `MonomialOrder.isGroebnerBasis_span_iff_hasSPolynomialChain_field`,
  `MonomialOrder.isGroebnerBasis_span_iff_hasSPolynomialChain_of_zero_notMem`,
  `MonomialOrder.IsGroebnerBasis.superset_of_subset_span`.
- Radicality from initial ideals and squarefree Gröbner bases:
  `MvPolynomial.isRadical_span_monomial_of_squarefree`,
  `MonomialOrder.isRadical_of_initialIdeal`,
  `MonomialOrder.radical_eq_self_of_initialIdeal`,
  `MonomialOrder.IsGroebnerBasis.isRadical_initialIdeal_of_squarefree`,
  `MonomialOrder.IsGroebnerBasis.isRadical_of_squarefree`,
  `MonomialOrder.IsGroebnerBasis.isRadical_of_squarefree_field`.
- Non-vacuity and sharpness witnesses over `ℚ`:
  `MonomialOrder.hasSPolynomialChain_two_step_witness`,
  `MonomialOrder.isGroebnerBasis_two_step_chain_witness`,
  `MonomialOrder.isRadical_hyperbola_witness`,
  `MonomialOrder.isRadical_and_not_isRadical_initialIdeal_parabola_witness`.

## References

* [T. Becker and V. Weispfenning, *Gröbner Bases*][Becker-Weispfenning1993] (1993), Springer New
  York, Chapter 5, doi:10.1007/978-1-4612-0913-3, ISBN 978-1-4612-6944-1.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, Chapter 15,
  doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms: An Introduction to
  Computational Algebraic Geometry and Commutative Algebra*][coxlittleoshea1997] (1997), Springer,
  Chapter 2, §§5–6; Chapter 4, §2, ISBN 978-0-387-94680-1.
* Josua Illian, Li Li, *Gr\"obner bases for bipartite determinantal ideals*, arXiv:2305.01724
  (2023) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped MonomialOrder

namespace MonomialOrder

/-! ### 1. S-polynomial chains and algebraic combinators -/

section ChainDefsAndOps

variable {σ R : Type*} [CommRing R]

/-- Two polynomials `f` and `g` are connected by an S-polynomial chain in `G` with respect to `m`
if there exists a finite chain `f = M₀, M₁, …, Mₖ = g` of nonzero members of `G` whose leading
exponents divide `m.degree f ⊔ m.degree g` such that each consecutive S-polynomial
`m.sPolynomial (M i.castSucc) (M i.succ)` is a finite sum of nonzero scalar-monomial multiples
`monomial (α j) (c j) * P j` (`P j ∈ G`) of degree strictly below
`m.degree (M i.castSucc) ⊔ m.degree (M i.succ)`. -/
@[expose]
def HasSPolynomialChain (m : MonomialOrder σ) (G : Set (MvPolynomial σ R))
    (f g : MvPolynomial σ R) : Prop :=
  ∃ (k : ℕ) (M : Fin (k + 1) → MvPolynomial σ R),
    M 0 = f ∧ M (Fin.last k) = g ∧
    (∀ i, M i ∈ G ∧ M i ≠ 0 ∧ m.degree (M i) ≤ m.degree f ⊔ m.degree g) ∧
    ∀ i : Fin k, ∃ (n : ℕ) (c : Fin n → R) (α : Fin n → σ →₀ ℕ)
      (P : Fin n → MvPolynomial σ R),
      m.sPolynomial (M i.castSucc) (M i.succ) =
        ∑ j, monomial (α j) (c j) * P j ∧
      ∀ j, P j ∈ G ∧ monomial (α j) (c j) * P j ≠ 0 ∧
        m.degree (monomial (α j) (c j) * P j) ≺[m]
          m.degree (M i.castSucc) ⊔ m.degree (M i.succ)

variable {m : MonomialOrder σ} {G G' : Set (MvPolynomial σ R)} {f g h : MvPolynomial σ R}

/-- Unfolding equivalence for `MonomialOrder.HasSPolynomialChain`. -/
@[grind =]
theorem hasSPolynomialChain_iff :
    m.HasSPolynomialChain G f g ↔
      ∃ (k : ℕ) (M : Fin (k + 1) → MvPolynomial σ R),
        M 0 = f ∧ M (Fin.last k) = g ∧
        (∀ i, M i ∈ G ∧ M i ≠ 0 ∧ m.degree (M i) ≤ m.degree f ⊔ m.degree g) ∧
        ∀ i : Fin k, ∃ (n : ℕ) (c : Fin n → R) (α : Fin n → σ →₀ ℕ)
          (P : Fin n → MvPolynomial σ R),
          m.sPolynomial (M i.castSucc) (M i.succ) =
            ∑ j, monomial (α j) (c j) * P j ∧
          ∀ j, P j ∈ G ∧ monomial (α j) (c j) * P j ≠ 0 ∧
            m.degree (monomial (α j) (c j) * P j) ≺[m]
              m.degree (M i.castSucc) ⊔ m.degree (M i.succ) :=
  Iff.rfl

/-- Every nonzero element of `G` is connected to itself by a `0`-step S-polynomial chain. -/
theorem HasSPolynomialChain.refl (hf : f ∈ G) (hf0 : f ≠ 0) :
    m.HasSPolynomialChain G f f :=
  ⟨0, fun _ ↦ f, rfl, rfl, fun _ ↦ ⟨hf, hf0, le_sup_left⟩, fun i ↦ Fin.elim0 i⟩

/-- Reversing an S-polynomial chain and negating the scalar coefficients yields a chain in the
opposite direction. -/
theorem HasSPolynomialChain.symm (hfg : m.HasSPolynomialChain G f g) :
    m.HasSPolynomialChain G g f := by
  obtain ⟨k, M, hM0, hMk, hM, hstep⟩ := hfg
  refine ⟨k, fun i ↦ M i.rev, by simpa using hMk, by simpa using hM0, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hGi, h0i, hdegi⟩ := hM i.rev
    exact ⟨hGi, h0i, hdegi.trans_eq (sup_comm _ _)⟩
  · obtain ⟨n, c, α, P, hsum, hP⟩ := hstep i.rev
    refine ⟨n, fun j ↦ -c j, α, P, ?_, fun j ↦ ?_⟩
    · have hcast : (i.castSucc).rev = (i.rev).succ := Fin.rev_castSucc i
      have hsucc : (i.succ).rev = (i.rev).castSucc := Fin.rev_succ i
      dsimp only
      rw [hcast, hsucc, m.sPolynomial_antisymm, hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_neg]
    · obtain ⟨hPj, hnej, hdegj⟩ := hP j
      have hcast : (i.castSucc).rev = (i.rev).succ := Fin.rev_castSucc i
      have hsucc : (i.succ).rev = (i.rev).castSucc := Fin.rev_succ i
      have hneg : monomial (α j) (-c j) * P j = -(monomial (α j) (c j) * P j) := by
        simp [map_neg]
      dsimp only
      rw [hneg, hcast, hsucc]
      exact ⟨hPj, neg_ne_zero.2 hnej, by simpa [sup_comm] using hdegj⟩

/-- Enlarging the generator set `G` preserves S-polynomial chains. -/
theorem HasSPolynomialChain.mono (hGG' : G ⊆ G') (hfg : m.HasSPolynomialChain G f g) :
    m.HasSPolynomialChain G' f g := by
  obtain ⟨k, M, hM0, hMk, hM, hstep⟩ := hfg
  refine ⟨k, M, hM0, hMk, fun i ↦ ⟨hGG' (hM i).1, (hM i).2⟩, fun i ↦ ?_⟩
  obtain ⟨n, c, α, P, hsum, hP⟩ := hstep i
  exact ⟨n, c, α, P, hsum, fun j ↦ ⟨hGG' (hP j).1, (hP j).2⟩⟩

/-- **One-step S-polynomial chain constructor from a finite sum.** If `f, g ∈ G \ {0}` and
`m.sPolynomial f g = ∑ j ∈ s, monomial (α j) (c j) * P j` with `P j ∈ G` and every nonzero summand
having degree strictly below `m.degree f ⊔ m.degree g`, then `m.HasSPolynomialChain G f g`. -/
theorem HasSPolynomialChain.of_sPolynomial_eq_sum {ι : Type*} (hf : f ∈ G) (hf0 : f ≠ 0)
    (hg : g ∈ G) (hg0 : g ≠ 0) (s : Finset ι) (c : ι → R) (α : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (hsum : m.sPolynomial f g = ∑ j ∈ s, monomial (α j) (c j) * P j)
    (hP : ∀ j ∈ s, P j ∈ G)
    (hdeg : ∀ j ∈ s, monomial (α j) (c j) * P j ≠ 0 →
      m.degree (monomial (α j) (c j) * P j) ≺[m] m.degree f ⊔ m.degree g) :
    m.HasSPolynomialChain G f g := by
  classical
  let s' := s.filter fun j ↦ monomial (α j) (c j) * P j ≠ 0
  let e : s' ≃ Fin s'.card := s'.equivFin
  refine ⟨1, ![f, g], rfl, rfl, ?_, fun i ↦ ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hf, hf0, le_sup_left⟩
    · exact ⟨hg, hg0, le_sup_right⟩
  · fin_cases i
    refine ⟨s'.card, fun j ↦ c (e.symm j).val, fun j ↦ α (e.symm j).val,
      fun j ↦ P (e.symm j).val, ?_, fun j ↦ ?_⟩
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hsum, ← Finset.sum_filter_ne_zero (s := s) (f := fun j ↦ monomial (α j) (c j) * P j)]
      rw [← Finset.sum_attach s']
      exact Fintype.sum_equiv e _ _ fun _ ↦ by simp
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      obtain ⟨hj_mem, hj_ne⟩ := Finset.mem_filter.1 (e.symm j).property
      exact ⟨hP _ hj_mem, hj_ne, hdeg _ hj_mem hj_ne⟩

/-- If `f, g ∈ G \ {0}` and `0` is a remainder of `m.sPolynomial f g` on division by `G`, then
`f` and `g` are connected by a `1`-step S-polynomial chain in `G`. -/
theorem HasSPolynomialChain.of_isRemainder_zero (hf : f ∈ G) (hf0 : f ≠ 0) (hg : g ∈ G)
    (hg0 : g ≠ 0) (hrem : m.IsRemainder (m.sPolynomial f g) G 0) :
    m.HasSPolynomialChain G f g := by
  classical
  rcases eq_or_ne (m.sPolynomial f g) 0 with hS0 | hS0
  · exact of_sPolynomial_eq_sum hf hf0 hg hg0 (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ f) (by simp [hS0]) (by simp) (by simp)
  obtain ⟨q, hq, hdegq⟩ := hrem.exists_linearCombination
  rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at hq
  let idx : Finset (Σ _ : G, σ →₀ ℕ) := q.support.sigma fun b ↦ (q b).support
  refine of_sPolynomial_eq_sum hf hf0 hg hg0 idx (fun p ↦ (q p.1).coeff p.2)
    (fun p ↦ p.2) (fun p ↦ (p.1 : MvPolynomial σ R)) ?_ (fun p _ ↦ p.1.property) ?_
  · rw [hq, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_eq_mul]
    dsimp only
    rw [← Finset.sum_mul, ← (q b).as_sum]
  · intro p hp hpne
    obtain ⟨hb_supp, ha_supp⟩ := Finset.mem_sigma.1 hp
    have hb0 : (p.1 : MvPolynomial σ R) ≠ 0 := fun h0 ↦ hpne (by simp [h0])
    have hqb0 : q p.1 ≠ 0 := Finsupp.mem_support_iff.1 hb_supp
    have hle_sum : m.toSyn (m.degree (p.1 : MvPolynomial σ R)) + m.toSyn (m.degree (q p.1)) ≤
        m.toSyn (m.degree (m.sPolynomial f g)) :=
      (m.toWithBotSyn_withBotDegree_add_le_iff hb0 hqb0 hS0).1 (hdegq p.1)
    calc m.toSyn (m.degree (monomial p.2 ((q p.1).coeff p.2) * (p.1 : MvPolynomial σ R)))
        ≤ m.toSyn (p.2 + m.degree (p.1 : MvPolynomial σ R)) :=
          m.toSyn_degree_monomial_mul_le _ _ _
      _ = m.toSyn (m.degree (p.1 : MvPolynomial σ R)) + m.toSyn p.2 := by
          rw [map_add, add_comm]
      _ ≤ m.toSyn (m.degree (p.1 : MvPolynomial σ R)) + m.toSyn (m.degree (q p.1)) := by
          gcongr; exact m.le_degree ha_supp
      _ ≤ m.toSyn (m.degree (m.sPolynomial f g)) := hle_sum
      _ < m.toSyn (m.degree f ⊔ m.degree g) := m.degree_sPolynomial_lt_sup_degree hS0

/-- **Coprime leading-monomial chain criterion.** If `f, g ∈ G \ {0}` have unit leading
coefficients and disjoint leading-monomial supports, then `m.HasSPolynomialChain G f g`. -/
theorem HasSPolynomialChain.of_disjoint_support (hf : f ∈ G) (hf0 : f ≠ 0) (hg : g ∈ G)
    (hg0 : g ≠ 0) (hfu : IsUnit (m.leadingCoeff f)) (hgu : IsUnit (m.leadingCoeff g))
    (hdisj : Disjoint (m.degree f).support (m.degree g).support) :
    m.HasSPolynomialChain G f g := by
  have hrem : m.IsRemainder (m.sPolynomial f g) G 0 :=
    (m.isRemainder_sPolynomial_zero_of_disjoint_support (fun _ ↦ hfu) (fun _ ↦ hgu)
      hdisj).zero_mono (Set.pair_subset hf hg)
  exact of_isRemainder_zero hf hf0 hg hg0 hrem

/-- **Concatenation of S-polynomial chains.** Splicing a chain from `f` to `h` with a chain from
`h` to `g` when `m.degree h ≤ m.degree f ⊔ m.degree g` yields a chain from `f` to `g`. -/
theorem HasSPolynomialChain.trans_of_degree_le (hfh : m.HasSPolynomialChain G f h)
    (hhg : m.HasSPolynomialChain G h g) (hdeg : m.degree h ≤ m.degree f ⊔ m.degree g) :
    m.HasSPolynomialChain G f g := by
  obtain ⟨k₁, M₁, hM₁0, hM₁k, hM₁, hstep₁⟩ := hfh
  obtain ⟨k₂, M₂, hM₂0, hM₂k, hM₂, hstep₂⟩ := hhg
  let M : Fin (k₁ + k₂ + 1) → MvPolynomial σ R := fun i ↦
    if hi : (i : ℕ) ≤ k₁ then M₁ ⟨i, Nat.lt_succ_of_le hi⟩
    else M₂ ⟨(i : ℕ) - k₁, by omega⟩
  have hM_left (i : Fin (k₁ + k₂ + 1)) (hi : (i : ℕ) ≤ k₁) :
      M i = M₁ ⟨i, Nat.lt_succ_of_le hi⟩ := dite_eq_left hi
  have hM_right (i : Fin (k₁ + k₂ + 1)) (hi : k₁ ≤ (i : ℕ)) :
      M i = M₂ ⟨(i : ℕ) - k₁, by omega⟩ := by
    rcases eq_or_lt_of_le hi with heq | hlt
    · simp only [M, ← heq, le_rfl, ↓reduceDIte, Nat.sub_self]
      have hlast : (⟨k₁, Nat.lt_succ_self k₁⟩ : Fin (k₁ + 1)) = Fin.last k₁ := rfl
      have hzero : (⟨0, Nat.zero_lt_succ k₂⟩ : Fin (k₂ + 1)) = 0 := rfl
      rw [hlast, hM₁k, hzero, hM₂0]
    · exact dite_eq_right (not_le.2 hlt)
  refine ⟨k₁ + k₂, M, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [M] using hM₁0
  · rw [hM_right (Fin.last (k₁ + k₂)) (Nat.le_add_right k₁ k₂)]
    simp only [Fin.val_last, Nat.add_sub_cancel_left]
    exact hM₂k
  · by_cases hi : (i : ℕ) ≤ k₁
    · rw [hM_left i hi]
      obtain ⟨hGi, h0i, hdi⟩ := hM₁ ⟨i, Nat.lt_succ_of_le hi⟩
      exact ⟨hGi, h0i, hdi.trans (sup_le le_sup_left hdeg)⟩
    · rw [hM_right i (le_of_not_ge hi)]
      obtain ⟨hGi, h0i, hdi⟩ := hM₂ ⟨(i : ℕ) - k₁, by omega⟩
      exact ⟨hGi, h0i, hdi.trans (sup_le hdeg le_sup_right)⟩
  · by_cases hi : (i : ℕ) < k₁
    · let i₁ : Fin k₁ := ⟨i, hi⟩
      have hc : M i.castSucc = M₁ i₁.castSucc := hM_left i.castSucc (le_of_lt hi)
      have hs : M i.succ = M₁ i₁.succ := hM_left i.succ hi
      rw [hc, hs]
      exact hstep₁ i₁
    · have hge : k₁ ≤ (i : ℕ) := le_of_not_gt hi
      let i₂ : Fin k₂ := ⟨(i : ℕ) - k₁, by omega⟩
      have hc : M i.castSucc = M₂ i₂.castSucc := hM_right i.castSucc hge
      have hs : M i.succ = M₂ i₂.succ := by
        rw [hM_right i.succ (Nat.le_succ_of_le hge)]
        congr 1; ext; dsimp [i₂]; omega
      rw [hc, hs]
      exact hstep₂ i₂

end ChainDefsAndOps

/-! ### 2. Proof of Möller's chain criterion -/

section MoellerCriterion

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {G G' : Set (MvPolynomial σ R)}

variable (m) in
private noncomputable def chainDegreeSpan (G : Set (MvPolynomial σ R)) (s : Set m.syn) :
    Submodule R (MvPolynomial σ R) :=
  Submodule.span R {p | ∃ b ∈ G, b ≠ 0 ∧ ∃ a, m.toSyn (a + m.degree b) ∈ s ∧ p = monomial a 1 * b}

private theorem monomial_one_mul_mem_chainDegreeSpan {s : Set m.syn} {b : MvPolynomial σ R}
    (hb : b ∈ G) (hb0 : b ≠ 0) {a : σ →₀ ℕ} (has : m.toSyn (a + m.degree b) ∈ s) :
    monomial a 1 * b ∈ chainDegreeSpan m G s :=
  Submodule.subset_span ⟨b, hb, hb0, a, has, rfl⟩

private theorem chainDegreeSpan_mono {s t : Set m.syn} (hst : s ⊆ t) :
    chainDegreeSpan m G s ≤ chainDegreeSpan m G t :=
  Submodule.span_mono fun _ ⟨b, hb, hb0, a, has, hp⟩ ↦ ⟨b, hb, hb0, a, hst has, hp⟩

private theorem mem_chainDegreeSpan_self {b : MvPolynomial σ R} (hb : b ∈ G) :
    b ∈ chainDegreeSpan m G (Set.Iic (m.toSyn (m.degree b))) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact zero_mem _
  · simpa using monomial_one_mul_mem_chainDegreeSpan (s := Set.Iic _) hb hb0 (a := 0) (by simp)

private theorem monomial_mul_mem_chainDegreeSpan_of_map {s t : Set m.syn}
    {p : MvPolynomial σ R} (hp : p ∈ chainDegreeSpan m G s) (c : σ →₀ ℕ) (r : R)
    (hst : ∀ a ∈ s, m.toSyn c + a ∈ t) :
    monomial c r * p ∈ chainDegreeSpan m G t := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b, hb, hb0, a, has, rfl⟩ := hp
    have hcab : monomial c r * (monomial a 1 * b) = r • (monomial (c + a) 1 * b) := by
      simp only [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, monomial_mul_monomial, mul_one]
    rw [hcab]
    refine Submodule.smul_mem _ _ (monomial_one_mul_mem_chainDegreeSpan hb hb0 ?_)
    rw [add_assoc, map_add]
    exact hst _ has
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r' x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem monomial_mul_mem_chainDegreeSpan {d : m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ chainDegreeSpan m G (Set.Iic d)) (c : σ →₀ ℕ) (r : R) :
    monomial c r * p ∈ chainDegreeSpan m G (Set.Iic (m.toSyn c + d)) :=
  monomial_mul_mem_chainDegreeSpan_of_map hp c r fun _ ha ↦ by
    simp only [Set.mem_Iic] at ha ⊢; gcongr

private theorem monomial_mul_mem_chainDegreeSpan_Iio {d : m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ chainDegreeSpan m G (Set.Iio d)) (c : σ →₀ ℕ) (r : R) :
    monomial c r * p ∈ chainDegreeSpan m G (Set.Iio (m.toSyn c + d)) :=
  monomial_mul_mem_chainDegreeSpan_of_map hp c r fun _ ha ↦ by
    simp only [Set.mem_Iio] at ha ⊢; gcongr

private theorem mul_mem_chainDegreeSpan {d : m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ chainDegreeSpan m G (Set.Iic d)) (q : MvPolynomial σ R) :
    q * p ∈ chainDegreeSpan m G (Set.Iic (m.toSyn (m.degree q) + d)) := by
  have hq : q * p = ∑ c ∈ q.support, monomial c (q.coeff c) * p := by
    rw [← Finset.sum_mul, ← q.as_sum]
  rw [hq]
  refine Submodule.sum_mem _ fun c hc ↦
    chainDegreeSpan_mono ?_ (monomial_mul_mem_chainDegreeSpan hp c _)
  exact Set.Iic_subset_Iic.2 (by gcongr; exact m.le_degree hc)

private theorem exists_mem_chainDegreeSpan_of_mem_span {f : MvPolynomial σ R}
    (hf : f ∈ Ideal.span G) : ∃ d, f ∈ chainDegreeSpan m G (Set.Iic d) := by
  induction hf using Submodule.span_induction with
  | mem b hb => exact ⟨_, mem_chainDegreeSpan_self hb⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hx⟩ := hx
    obtain ⟨d₂, hy⟩ := hy
    exact ⟨d₁ ⊔ d₂, add_mem (chainDegreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (chainDegreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul q x _ hx =>
    obtain ⟨d, hx⟩ := hx
    exact ⟨_, mul_mem_chainDegreeSpan hx q⟩

private theorem eq_zero_or_exists_mem_chainDegreeSpan_Iic {d : m.syn} {f : MvPolynomial σ R}
    (hf : f ∈ chainDegreeSpan m G (Set.Iio d)) :
    f = 0 ∨ ∃ d' < d, f ∈ chainDegreeSpan m G (Set.Iic d') := by
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b, hb, hb0, a, had, rfl⟩ := hp
    exact .inr ⟨_, had, monomial_one_mul_mem_chainDegreeSpan hb hb0 le_rfl⟩
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | ⟨d₁, hd₁, hx⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨d₂, hd₂, hy⟩
    · rw [add_zero]; exact .inr ⟨d₁, hd₁, hx⟩
    exact .inr ⟨d₁ ⊔ d₂, max_lt hd₁ hd₂, add_mem
      (chainDegreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (chainDegreeSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul r x _ hx =>
    rcases hx with rfl | ⟨d', hd', hx⟩
    · exact .inl (smul_zero r)
    exact .inr ⟨d', hd', Submodule.smul_mem _ r hx⟩

private theorem exists_le_of_mem_chainDegreeSpan {s : Set m.syn} {f : MvPolynomial σ R}
    (hf : f ∈ chainDegreeSpan m G s) {e : σ →₀ ℕ} (he : f.coeff e ≠ 0) :
    ∃ b ∈ G, b ≠ 0 ∧ ∃ a, m.toSyn (a + m.degree b) ∈ s ∧ m.toSyn e ≤ m.toSyn (a + m.degree b) := by
  by_contra! H
  have hle : chainDegreeSpan m G s ≤ LinearMap.ker (lcoeff R e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, hb0, a, has, rfl⟩
    simpa using m.coeff_eq_zero_of_lt
      ((m.toSyn_degree_monomial_mul_le a 1 b).trans_lt (H b hb hb0 a has))
  exact he (by simpa using hle hf)

private theorem degree_monomial_mul_of_isUnit_leadingCoeff {α : σ →₀ ℕ} {c : R}
    {P : MvPolynomial σ R} (hP : IsUnit (m.leadingCoeff P)) (hne : monomial α c * P ≠ 0) :
    m.degree (monomial α c * P) = α + m.degree P := by
  have hc0 : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
  apply m.toSyn.injective
  refine le_antisymm (m.toSyn_degree_monomial_mul_le α c P) (m.le_degree ?_)
  rw [mem_support_iff, coeff_monomial_mul, ← leadingCoeff]
  obtain ⟨u, hu⟩ := hP
  rw [← hu]
  intro hmul
  exact hc0 (by simpa using congrArg (· * (↑u⁻¹ : R)) hmul)

private theorem normalized_sub_eq_monomial_mul_sPolynomial {D : σ →₀ ℕ}
    {M₁ M₂ : MvPolynomial σ R} (h₁ : m.degree M₁ ≤ D) (h₂ : m.degree M₂ ≤ D)
    (u₁ u₂ : Rˣ) (hu₁ : (u₁ : R) = m.leadingCoeff M₁) (hu₂ : (u₂ : R) = m.leadingCoeff M₂) :
    monomial (D - m.degree M₁) (↑u₁⁻¹ : R) * M₁ -
        monomial (D - m.degree M₂) (↑u₂⁻¹ : R) * M₂ =
      monomial (D - (m.degree M₁ ⊔ m.degree M₂)) (↑(u₁ * u₂)⁻¹ : R) *
        m.sPolynomial M₁ M₂ := by
  have hL : m.degree M₁ ⊔ m.degree M₂ ≤ D := sup_le h₁ h₂
  have e₁ : D - (m.degree M₁ ⊔ m.degree M₂) +
      ((m.degree M₁ ⊔ m.degree M₂) - m.degree M₁) = D - m.degree M₁ :=
    tsub_add_tsub_cancel hL le_sup_left
  have e₂ : D - (m.degree M₁ ⊔ m.degree M₂) +
      ((m.degree M₁ ⊔ m.degree M₂) - m.degree M₂) = D - m.degree M₂ :=
    tsub_add_tsub_cancel hL le_sup_right
  have hc₁ : (↑(u₁ * u₂)⁻¹ : R) * m.leadingCoeff M₂ = (↑u₁⁻¹ : R) := by
    rw [← hu₂, mul_inv_rev, Units.val_mul, mul_comm (↑u₂⁻¹ : R), mul_assoc, Units.inv_mul, mul_one]
  have hc₂ : (↑(u₁ * u₂)⁻¹ : R) * m.leadingCoeff M₁ = (↑u₂⁻¹ : R) := by
    rw [← hu₁, mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  simp only [sPolynomial_def, mul_sub, ← mul_assoc, monomial_mul_monomial, e₁, e₂, hc₁, hc₂]

private theorem fin_sum_sub_succ {A : Type*} [AddCommGroup A] :
    ∀ (k : ℕ) (Q : Fin (k + 1) → A),
      (∑ i : Fin k, (Q i.castSucc - Q i.succ)) = Q 0 - Q (Fin.last k)
  | 0, Q => by simp
  | k + 1, Q => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [fin_sum_sub_succ k (fun i ↦ Q i.castSucc)]
    simp [sub_add_sub_cancel]

private theorem mem_chainDegreeSpan_Iio_of_coeff_eq_zero
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hchain : ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g) {D : σ →₀ ℕ}
    {f : MvPolynomial σ R} (hf : f ∈ chainDegreeSpan m G (Set.Iic (m.toSyn D)))
    (hfD : f.coeff D = 0) :
    f ∈ chainDegreeSpan m G (Set.Iio (m.toSyn D)) := by
  -- Step 1: If no generator in `G \ {0}` divides `D`, every spanning monomial multiple is `< D`.
  by_cases htop : ∃ b₀ ∈ G, b₀ ≠ 0 ∧ m.degree b₀ ≤ D
  swap
  · simp only [not_exists, not_and] at htop
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨b, hb, hb0, a, had, rfl⟩
    refine monomial_one_mul_mem_chainDegreeSpan hb hb0 (lt_of_le_of_ne had fun h ↦ ?_)
    exact htop b hb hb0 (m.toSyn.injective h ▸ le_add_self)
  -- Step 2: Fix a reference generator `b₀` dividing `D` and project via `Id - coeff_D · q₀`.
  obtain ⟨b₀, hb₀, hb₀0, hb₀D⟩ := htop
  obtain ⟨u₀, hu₀⟩ := hG b₀ hb₀ hb₀0
  set q₀ := monomial (D - m.degree b₀) (↑u₀⁻¹ : R) * b₀
  have hle : chainDegreeSpan m G (Set.Iic (m.toSyn D)) ≤
      (chainDegreeSpan m G (Set.Iio (m.toSyn D))).comap
        (LinearMap.id - (lcoeff R D).smulRight q₀) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, hb0, a, had, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, lcoeff_apply]
    -- Step 3: Telescope degree-`D` generators along an S-polynomial chain from `b` to `b₀`.
    rcases eq_or_ne (a + m.degree b) D with rfl | hne
    · obtain ⟨k, M, hM0, hMk, hM, hstep⟩ := hchain b hb hb0 b₀ hb₀ hb₀0
      have hMD (i : Fin (k + 1)) : m.degree (M i) ≤ a + m.degree b :=
        (hM i).2.2.trans (sup_le le_add_self hb₀D)
      let u : Fin (k + 1) → Rˣ := fun i ↦ (hG (M i) (hM i).1 (hM i).2.1).unit
      have hu (i : Fin (k + 1)) : (u i : R) = m.leadingCoeff (M i) := IsUnit.unit_spec _
      let Q : Fin (k + 1) → MvPolynomial σ R := fun i ↦
        monomial ((a + m.degree b) - m.degree (M i)) (↑(u i)⁻¹ : R) * M i
      have hQ0 : m.leadingCoeff b • Q 0 = monomial a 1 * b := by
        dsimp [Q]
        rw [hM0, add_tsub_cancel_right, smul_eq_C_mul, ← mul_assoc, C_mul_monomial]
        have hcb : m.leadingCoeff b * (↑(u 0)⁻¹ : R) = 1 := by
          rw [← hM0, ← hu 0, Units.mul_inv]
        rw [hcb]
      have hQk : Q (Fin.last k) = q₀ := by
        dsimp [Q, q₀]
        have hulast : u (Fin.last k) = u₀ := Units.ext (by rw [hu (Fin.last k), hMk, ← hu₀])
        rw [hMk, hulast]
      rw [coeff_monomial_mul, one_mul, ← leadingCoeff, ← hQ0, ← hQk, ← smul_sub,
        ← fin_sum_sub_succ k Q]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      dsimp [Q]
      rw [normalized_sub_eq_monomial_mul_sPolynomial (hMD i.castSucc) (hMD i.succ)
        (u i.castSucc) (u i.succ) (hu i.castSucc) (hu i.succ)]
      set L := m.degree (M i.castSucc) ⊔ m.degree (M i.succ)
      have hLD : L ≤ a + m.degree b := sup_le (hMD i.castSucc) (hMD i.succ)
      obtain ⟨n, c, α, P, hSsum, hP⟩ := hstep i
      have hSmem : m.sPolynomial (M i.castSucc) (M i.succ) ∈
          chainDegreeSpan m G (Set.Iio (m.toSyn L)) := by
        rw [hSsum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        obtain ⟨hPjG, hnej, hdegj⟩ := hP j
        have hPj0 : P j ≠ 0 := fun h0 ↦ hnej (by simp [h0])
        have hdeg_eq : m.degree (monomial (α j) (c j) * P j) = α j + m.degree (P j) :=
          degree_monomial_mul_of_isUnit_leadingCoeff (hG (P j) hPjG hPj0) hnej
        have hrew : monomial (α j) (c j) * P j = c j • (monomial (α j) 1 * P j) := by
          simp [smul_eq_C_mul, ← mul_assoc, C_mul_monomial]
        rw [hrew]
        exact Submodule.smul_mem _ _
          (monomial_one_mul_mem_chainDegreeSpan hPjG hPj0 (hdeg_eq ▸ hdegj))
      have heq_syn : m.toSyn ((a + m.degree b) - L) + m.toSyn L =
          m.toSyn (a + m.degree b) := by
        rw [← map_add, tsub_add_cancel_of_le hLD]
      exact heq_syn ▸ monomial_mul_mem_chainDegreeSpan_Iio hSmem _ _
    · have hlt : m.toSyn (a + m.degree b) < m.toSyn D :=
        lt_of_le_of_ne had (m.toSyn.injective.ne hne)
      rw [m.coeff_eq_zero_of_lt ((m.toSyn_degree_monomial_mul_le a 1 b).trans_lt hlt),
        zero_smul, sub_zero]
      exact monomial_one_mul_mem_chainDegreeSpan hb hb0 hlt
  simpa [hfD] using hle hf

private theorem exists_degree_le_degree_of_mem_chainDegreeSpan
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hchain : ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g) (d : m.syn)
    {f : MvPolynomial σ R} (hf : f ∈ chainDegreeSpan m G (Set.Iic d)) (hf0 : f ≠ 0) :
    ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree f := by
  induction d using WellFoundedLT.induction generalizing f with
  | ind d ih =>
    obtain ⟨b, hb, hb0, a, had, hfa⟩ :=
      exists_le_of_mem_chainDegreeSpan hf (m.coeff_degree_ne_zero_iff.2 hf0)
    rcases eq_or_ne (m.toSyn (m.degree f)) d with hfd | hfd
    · have heq : a + m.degree b = m.degree f := m.toSyn.injective (le_antisymm (hfd ▸ had) hfa)
      exact ⟨b, hb, hb0, heq ▸ le_add_self⟩
    · have hlt : m.toSyn (m.degree f) < d := lt_of_le_of_ne (hfa.trans had) hfd
      obtain ⟨D, rfl⟩ := m.toSyn.surjective d
      have hfD := mem_chainDegreeSpan_Iio_of_coeff_eq_zero hG hchain hf (m.coeff_eq_zero_of_lt hlt)
      obtain hf' | ⟨d', hd', hf'⟩ := eq_zero_or_exists_mem_chainDegreeSpan_Iic hfD
      · exact absurd hf' hf0
      exact ih d' hd' hf' hf0

/-- **Möller's S-polynomial chain criterion (sufficiency).** Over any commutative ring `R`, if
every nonzero element of `G` has a unit leading coefficient and every pair of nonzero elements of
`G` is connected by an S-polynomial chain in `G`, then `G` is a Gröbner basis of `Ideal.span G`. -/
theorem isGroebnerBasis_span_of_hasSPolynomialChain
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hchain : ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g) :
    m.IsGroebnerBasis G (Ideal.span G) := by
  refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree hG).2
    ⟨Ideal.subset_span, fun f hf hf0 ↦ ?_⟩
  obtain ⟨d, hfd⟩ := exists_mem_chainDegreeSpan_of_mem_span (m := m) hf
  exact exists_degree_le_degree_of_mem_chainDegreeSpan hG hchain d hfd hf0

/-- **Möller's S-polynomial chain criterion.** A set `G` whose nonzero elements have unit leading
coefficients is a Gröbner basis of `Ideal.span G` if and only if every pair of nonzero elements of
`G` is connected by an S-polynomial chain in `G`. -/
theorem isGroebnerBasis_span_iff_hasSPolynomialChain
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g :=
  ⟨fun h _ hf hf0 _ hg hg0 ↦
    HasSPolynomialChain.of_isRemainder_zero hf hf0 hg hg0 (h.isRemainder_sPolynomial_zero hf hg),
   isGroebnerBasis_span_of_hasSPolynomialChain hG⟩

end MoellerCriterion

section MoellerFieldAndSuperset

/-- **Möller's chain criterion over a field.** Over a field `K`, a subset `G ⊆ MvPolynomial σ K` is
a Gröbner basis of `Ideal.span G` if and only if every pair of nonzero members of `G` is connected
by an S-polynomial chain in `G`. -/
theorem isGroebnerBasis_span_iff_hasSPolynomialChain_field {σ K : Type*} [Field K]
    {m : MonomialOrder σ} {G : Set (MvPolynomial σ K)} :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g :=
  m.isGroebnerBasis_span_iff_hasSPolynomialChain fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0

/-- **Möller's chain criterion for nonzero generator families over a field.** When `0 ∉ G`, `G` is
a Gröbner basis of `Ideal.span G` if and only if every pair `f, g ∈ G` is connected by an
S-polynomial chain in `G`. -/
theorem isGroebnerBasis_span_iff_hasSPolynomialChain_of_zero_notMem {σ K : Type*} [Field K]
    {m : MonomialOrder σ} {G : Set (MvPolynomial σ K)} (hG0 : (0 : MvPolynomial σ K) ∉ G) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ f ∈ G, ∀ g ∈ G, m.HasSPolynomialChain G f g := by
  rw [isGroebnerBasis_span_iff_hasSPolynomialChain_field]
  exact ⟨fun h f hf g hg ↦ h f hf (fun h0 ↦ hG0 (h0 ▸ hf)) g hg (fun h0 ↦ hG0 (h0 ▸ hg)),
    fun h f hf _ g hg _ ↦ h f hf g hg⟩

/-- Adjoining redundant generators `G' \ G ⊆ Ideal.span G` to a Gröbner basis `G` of `Ideal.span G`
preserves both the spanned ideal and the Gröbner-basis property. -/
theorem IsGroebnerBasis.superset_of_subset_span {σ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {G G' : Set (MvPolynomial σ R)}
    (hG : m.IsGroebnerBasis G (Ideal.span G)) (hGG' : G ⊆ G') (hG'span : G' ⊆ Ideal.span G) :
    Ideal.span G' = Ideal.span G ∧ m.IsGroebnerBasis G' (Ideal.span G') := by
  have hspan : Ideal.span G' = Ideal.span G :=
    le_antisymm (Ideal.span_le.2 hG'span) (Ideal.span_mono hGG')
  exact ⟨hspan, hspan ▸ hG.mono hGG' hG'span⟩

end MoellerFieldAndSuperset

end MonomialOrder

/-! ### 3. Radicality from initial ideals and squarefree Gröbner bases -/

section SquarefreeMonomialRadical

/-- Over a reduced commutative ring `R`, any monomial ideal in `MvPolynomial σ R` generated by
squarefree exponents (`∀ i, α i ≤ 1`) is radical. -/
theorem MvPolynomial.isRadical_span_monomial_of_squarefree {σ R : Type*} [CommRing R] [IsReduced R]
    {S : Set (σ →₀ ℕ)} (hsq : ∀ α ∈ S, ∀ i, α i ≤ 1) :
    (Ideal.span ((fun α ↦ monomial α (1 : R)) '' S)).IsRadical := by
  classical
  set J : Ideal (MvPolynomial σ R) := Ideal.span ((fun α ↦ monomial α (1 : R)) '' S)
  intro f ⟨n, hfn⟩
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun β hβ ↦ ?_
  -- Step 1: Reduce to checking divisibility of each exponent `β ∈ f.support` by some `α ∈ S`.
  have hex : ∃ α ∈ S, α ≤ β := by
    by_contra! hnot
    -- Step 2: Project out variables outside `β.support`; squarefreeness kills `J`, hence `ρ f = 0`.
    let ρ : MvPolynomial σ R →+* MvPolynomial σ R :=
      eval₂Hom C (fun i ↦ if i ∈ β.support then X i else 0)
    have hρ_mono (γ : σ →₀ ℕ) (c : R) :
        ρ (monomial γ c) = if γ.support ⊆ β.support then monomial γ c else 0 := by
      dsimp only [ρ]
      rw [eval₂Hom_monomial]
      by_cases hsub : γ.support ⊆ β.support
      · rw [ite_eq_left hsub, monomial_eq]
        congr 1
        exact Finset.prod_congr rfl fun i hi ↦ by dsimp only; rw [ite_eq_left (hsub hi)]
      · rw [ite_eq_right hsub]
        obtain ⟨i, hiγ, hiβ⟩ := Finset.not_subset.1 hsub
        rw [Finsupp.prod, Finset.prod_eq_zero hiγ, mul_zero]
        rw [ite_eq_right hiβ, zero_pow (Finsupp.mem_support_iff.1 hiγ)]
    have hkill : ∀ p ∈ J, ρ p = 0 := fun p hp ↦
      Submodule.span_induction
        (fun _ ⟨α, hαS, hαeq⟩ ↦ by
          subst hαeq
          rw [hρ_mono, ite_eq_right]
          intro hsub
          refine hnot α hαS fun i ↦ ?_
          rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
          · simp [h0]
          · have hiβ : β i ≠ 0 := Finsupp.mem_support_iff.1
              (hsub (Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 hpos)))
            exact (hsq α hαS i).trans (Nat.one_le_iff_ne_zero.2 hiβ))
        (map_zero ρ)
        (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    have hpow : (ρ f) ^ n = 0 := by rw [← map_pow]; exact hkill _ hfn
    have hzero : ρ f = 0 := isNilpotent_iff_eq_zero.1 ⟨n, hpow⟩
    -- Step 3: Compare the coefficient at `β` to contradict `β ∈ f.support`.
    have hcoeff : (ρ f).coeff β = f.coeff β := by
      conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single β]
      · rw [hρ_mono, ite_eq_left Finset.Subset.rfl, coeff_monomial, ite_eq_left rfl]
      · intro γ _ hγβ
        rw [hρ_mono]
        split_ifs <;> simp [coeff_monomial, hγβ.symm]
      · intro hβ'
        exact absurd hβ hβ'
    exact (mem_support_iff.1 hβ) (by simp [← hcoeff, hzero])
  obtain ⟨α, hαS, hαβ⟩ := hex
  have hmul : monomial β (f.coeff β) = monomial (β - α) (f.coeff β) * monomial α (1 : R) := by
    rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hαβ]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, hαS, rfl⟩)

end SquarefreeMonomialRadical

namespace MonomialOrder

section RadicalTransfer

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)}

/-- **Radicality transfer from the initial ideal.** Over any commutative ring `R`, if the initial
ideal `m.initialIdeal I` is radical, then `I` itself is radical. -/
theorem isRadical_of_initialIdeal (hinit : (m.initialIdeal I).IsRadical) : I.IsRadical := by
  classical
  -- Step 1: Choose a representative `g` congruent to `f` mod `I` with `m`-minimal degree.
  intro f ⟨n, hfn⟩
  by_contra hfI
  let S : Set m.syn := { d | ∃ g : MvPolynomial σ R, f - g ∈ I ∧ m.toSyn (m.degree g) = d }
  have hS_ne : S.Nonempty := ⟨m.toSyn (m.degree f), f, by simp, rfl⟩
  let d₀ : m.syn := WellFounded.min wellFounded_lt S hS_ne
  obtain ⟨g, hfgI, hgd₀⟩ : d₀ ∈ S := WellFounded.min_mem wellFounded_lt S hS_ne
  have hg0 : g ≠ 0 := fun h0 ↦ hfI (by simpa [h0] using hfgI)
  have hgnI : g ^ n ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hfn ⊢
    have hq : Ideal.Quotient.mk I g = Ideal.Quotient.mk I f :=
      (Ideal.Quotient.eq.2 hfgI).symm
    rw [map_pow, hq, ← map_pow, hfn]
  -- Step 2: Show `m.leadingTerm g ∈ m.initialIdeal I` by radicality of `m.initialIdeal I`.
  have hlt_mem : m.leadingTerm g ∈ m.initialIdeal I := by
    by_cases hnil : IsNilpotent (m.leadingCoeff g)
    · obtain ⟨k, hk⟩ := hnil
      refine hinit ⟨k, ?_⟩
      rw [leadingTerm, monomial_pow, hk, monomial_zero]
      exact zero_mem _
    · refine hinit ⟨n, ?_⟩
      rw [← m.leadingTerm_pow_of_not_isNilpotent n hnil]
      exact m.leadingTerm_mem_initialIdeal hgnI
  have hcoeff_mem : m.leadingCoeff g ∈
      Ideal.span (m.leadingCoeff '' {h ∈ (I : Set (MvPolynomial σ R)) | m.degree h ≤ m.degree g}) :=
    by simpa [leadingTerm] using coeff_mem_span_leadingCoeff hlt_mem (m.degree g)
  -- Step 3: Lift the leading-coefficient relation to `q ∈ I` cancelling `m.leadingTerm g`.
  let C : Ideal R :=
    { carrier := { c : R | ∃ q ∈ I,
        m.toWithBotSyn (m.withBotDegree q) ≤ m.toWithBotSyn (m.withBotDegree g) ∧
        q.coeff (m.degree g) = c }
      zero_mem' := ⟨0, zero_mem I, by simp, by simp⟩
      add_mem' := fun ⟨q₁, hq₁I, hq₁d, hq₁c⟩ ⟨q₂, hq₂I, hq₂d, hq₂c⟩ ↦
        ⟨q₁ + q₂, add_mem hq₁I hq₂I,
          (m.withBotDegree_add_le q₁ q₂).trans (max_le hq₁d hq₂d),
          by simp [hq₁c, hq₂c]⟩
      smul_mem' := fun r _ ⟨q, hqI, hqd, hqc⟩ ↦
        ⟨C r * q, Ideal.mul_mem_left I (C r) hqI,
          (m.toWithBotSyn_withBotDegree_mul_le (C r) q).trans <| by
            have hCr : m.toWithBotSyn (m.withBotDegree (C r : MvPolynomial σ R)) ≤ 0 :=
              (m.toWithBotSyn_withBotDegree_le_toSyn_degree (C r)).trans (by simp)
            simpa using add_le_add hCr hqd,
          by rw [coeff_C_mul, smul_eq_mul, hqc]⟩ }
  have hspan_le : Ideal.span
      (m.leadingCoeff '' {h ∈ (I : Set (MvPolynomial σ R)) | m.degree h ≤ m.degree g}) ≤ C := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨h, ⟨hhI, hhd⟩, rfl⟩
    rcases eq_or_ne h 0 with rfl | hh0
    · exact ⟨0, zero_mem I, by simp, by simp⟩
    refine ⟨monomial (m.degree g - m.degree h) 1 * h, Ideal.mul_mem_left I _ hhI, ?_, ?_⟩
    · refine (m.toWithBotSyn_withBotDegree_le_toSyn_degree _).trans ?_
      rw [(m.withBotDegree_eq_coe_degree_iff _).2 hg0, m.toWithBotSyn_apply_coe]
      exact WithBot.coe_le_coe.2 <|
        (m.toSyn_degree_monomial_mul_le _ _ _).trans_eq (by rw [tsub_add_cancel_of_le hhd])
    · have hcoeff_eq : (monomial (m.degree g - m.degree h) (1 : R) * h).coeff
          ((m.degree g - m.degree h) + m.degree h) = m.leadingCoeff h := by
        rw [coeff_monomial_mul, one_mul, leadingCoeff]
      rwa [tsub_add_cancel_of_le hhd] at hcoeff_eq
  obtain ⟨q, hqI, hqd, hqc⟩ := hspan_le hcoeff_mem
  have hsub_lt := m.withBotDegree_sub_lt hg0 hqd hqc
  have hfgqI : f - (g - q) ∈ I := by
    have heq : f - (g - q) = (f - g) + q := by abel
    rw [heq]
    exact add_mem hfgI hqI
  have hgq0 : g - q ≠ 0 := fun h0 ↦ hfI (by simpa [h0] using hfgqI)
  have hlt_syn : m.toSyn (m.degree (g - q)) < d₀ := by
    rw [(m.withBotDegree_eq_coe_degree_iff _).2 hgq0,
      (m.withBotDegree_eq_coe_degree_iff _).2 hg0,
      m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe, hgd₀] at hsub_lt
    exact hsub_lt
  exact wellFounded_lt.not_lt_min S ⟨g - q, hfgqI, rfl⟩ hlt_syn

/-- If `m.initialIdeal I` is radical, then `I.radical = I`. -/
theorem radical_eq_self_of_initialIdeal (hinit : (m.initialIdeal I).IsRadical) :
    I.radical = I :=
  (m.isRadical_of_initialIdeal hinit).radical

/-- Over a reduced commutative ring `R`, if `G` is a Gröbner basis of `I` whose nonzero elements
have unit leading coefficients and squarefree leading exponents, then `m.initialIdeal I` is
radical. -/
theorem IsGroebnerBasis.isRadical_initialIdeal_of_squarefree [IsReduced R]
    {G : Set (MvPolynomial σ R)} (hG : m.IsGroebnerBasis G I)
    (hu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hsq : ∀ g ∈ G, g ≠ 0 → ∀ i, m.degree g i ≤ 1) :
    (m.initialIdeal I).IsRadical := by
  have hinit_eq : m.initialIdeal I =
      Ideal.span ((fun α ↦ monomial α (1 : R)) '' (m.degree '' (G \ {0}))) := by
    rw [hG.initialIdeal_eq_span, ← m.span_leadingTerm_sdiff_singleton_zero]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨g, ⟨hgG, hg0⟩, rfl⟩
      rw [SetLike.mem_coe, ← C_mul_leadingCoeff_monomial_degree]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m.degree g, ⟨g, ⟨hgG, hg0⟩, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨g, ⟨hgG, hg0⟩, rfl⟩, rfl⟩
      have hg0' : g ≠ 0 := by simpa using hg0
      obtain ⟨u, hgu⟩ := hu g hgG hg0'
      have hmul : monomial (m.degree g) (1 : R) = C (↑u⁻¹ : R) * m.leadingTerm g := by
        rw [leadingTerm, ← hgu, C_mul_monomial, Units.inv_mul]
      dsimp only
      rw [SetLike.mem_coe, hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, ⟨hgG, hg0⟩, rfl⟩)
  rw [hinit_eq]
  refine MvPolynomial.isRadical_span_monomial_of_squarefree ?_
  rintro _ ⟨g, ⟨hgG, hg0⟩, rfl⟩ i
  exact hsq g hgG (by simpa using hg0) i

/-- **Squarefree Gröbner basis implies radical ideal.** Over a reduced commutative ring `R`, if `G`
is a Gröbner basis of `I` whose nonzero elements have unit leading coefficients and squarefree
leading exponents, then `I` is radical. -/
theorem IsGroebnerBasis.isRadical_of_squarefree [IsReduced R] {G : Set (MvPolynomial σ R)}
    (hG : m.IsGroebnerBasis G I) (hu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hsq : ∀ g ∈ G, g ≠ 0 → ∀ i, m.degree g i ≤ 1) :
    I.IsRadical :=
  m.isRadical_of_initialIdeal (hG.isRadical_initialIdeal_of_squarefree hu hsq)

/-- **Squarefree Gröbner basis implies radical ideal (field specialization).** Over a field `K`,
any ideal `I ⊆ MvPolynomial σ K` admitting a Gröbner basis whose nonzero elements have squarefree
leading exponents is radical. -/
theorem IsGroebnerBasis.isRadical_of_squarefree_field {K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {G : Set (MvPolynomial σ K)} (hG : m.IsGroebnerBasis G I)
    (hsq : ∀ g ∈ G, g ≠ 0 → ∀ i, m.degree g i ≤ 1) :
    I.IsRadical :=
  hG.isRadical_of_squarefree (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0) hsq

end RadicalTransfer

/-! ### 4. Concrete non-vacuity and sharpness witnesses over `ℚ` -/

section Witnesses

private theorem hasSPolynomialChain_two_step_left :
    let G : Set (MvPolynomial (Fin 3) ℚ) := {X 0 * X 1, X 1, X 1 * X 2}
    (MonomialOrder.lex (σ := Fin 3)).HasSPolynomialChain G (X 0 * X 1) (X 1) := by
  intro G
  let m : MonomialOrder (Fin 3) := MonomialOrder.lex
  have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℚ) ≠ 0 := MvPolynomial.X_ne_zero i
  have hdeg01 : m.degree (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [m.degree_mul (hX 0) (hX 1), m.degree_X, m.degree_X]
  have hlc01 : m.leadingCoeff (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) = 1 := by
    rw [m.leadingCoeff_mul, m.monic_X, m.monic_X, one_mul]
  have hS₁ : m.sPolynomial (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) (X 1) = 0 := by
    rw [sPolynomial, hdeg01, m.degree_X, hlc01, m.monic_X]
    have hd₁ : Finsupp.single (1 : Fin 3) 1 - (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      ext j; fin_cases j <;> simp
    have hd₂ : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) - Finsupp.single 1 1 =
        Finsupp.single 0 1 := by
      ext j; fin_cases j <;> simp
    rw [hd₁, hd₂, monomial_zero', C_1, one_mul, ← X, sub_self]
  exact HasSPolynomialChain.of_sPolynomial_eq_sum (by simp [G]) (mul_ne_zero (hX 0) (hX 1))
    (by simp [G]) (hX 1) (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (by simp [m, hS₁]) (by simp) (by simp)

private theorem hasSPolynomialChain_two_step_right :
    let G : Set (MvPolynomial (Fin 3) ℚ) := {X 0 * X 1, X 1, X 1 * X 2}
    (MonomialOrder.lex (σ := Fin 3)).HasSPolynomialChain G (X 1) (X 1 * X 2) := by
  intro G
  let m : MonomialOrder (Fin 3) := MonomialOrder.lex
  have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℚ) ≠ 0 := MvPolynomial.X_ne_zero i
  have hdeg12 : m.degree (X 1 * X 2 : MvPolynomial (Fin 3) ℚ) =
      Finsupp.single 1 1 + Finsupp.single 2 1 := by
    rw [m.degree_mul (hX 1) (hX 2), m.degree_X, m.degree_X]
  have hlc12 : m.leadingCoeff (X 1 * X 2 : MvPolynomial (Fin 3) ℚ) = 1 := by
    rw [m.leadingCoeff_mul, m.monic_X, m.monic_X, one_mul]
  have hS₂ : m.sPolynomial (X 1 : MvPolynomial (Fin 3) ℚ) (X 1 * X 2) = 0 := by
    rw [sPolynomial, m.degree_X, hdeg12, m.monic_X, hlc12]
    have hd₁ : (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1) - Finsupp.single 1 1 =
        Finsupp.single 2 1 := by
      ext j; fin_cases j <;> simp
    have hd₂ : Finsupp.single (1 : Fin 3) 1 - (Finsupp.single 1 1 + Finsupp.single 2 1) = 0 := by
      ext j; fin_cases j <;> simp
    rw [hd₁, hd₂, ← X, monomial_zero', C_1, one_mul, mul_comm (X 2) (X 1), sub_self]
  exact HasSPolynomialChain.of_sPolynomial_eq_sum (by simp [G]) (hX 1) (by simp [G])
    (mul_ne_zero (hX 1) (hX 2)) (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (by simp [m, hS₂]) (by simp) (by simp)

/-- In `ℚ[x₀, x₁, x₂]` under `MonomialOrder.lex`, `x₀ x₁` and `x₁ x₂` are joined in
`{x₀ x₁, x₁, x₁ x₂}` by a genuine `2`-step S-polynomial chain through the pivot `x₁`. -/
theorem hasSPolynomialChain_two_step_witness :
    let G : Set (MvPolynomial (Fin 3) ℚ) := {X 0 * X 1, X 1, X 1 * X 2}
    (MonomialOrder.lex (σ := Fin 3)).HasSPolynomialChain G (X 0 * X 1) (X 1 * X 2) := by
  intro G
  let m : MonomialOrder (Fin 3) := MonomialOrder.lex
  refine hasSPolynomialChain_two_step_left.trans_of_degree_le
    hasSPolynomialChain_two_step_right ?_
  rw [m.degree_mul (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1), m.degree_X, m.degree_X]
  exact le_trans le_add_self le_sup_left

/-- Applying `isGroebnerBasis_span_of_hasSPolynomialChain` to `{x₀ x₁, x₁, x₁ x₂} ⊆ ℚ[x₀, x₁, x₂]`
certifies that `{x₀ x₁, x₁, x₁ x₂}` is a lexicographic Gröbner basis of the ideal it generates. -/
theorem isGroebnerBasis_two_step_chain_witness :
    let G : Set (MvPolynomial (Fin 3) ℚ) := {X 0 * X 1, X 1, X 1 * X 2}
    (MonomialOrder.lex (σ := Fin 3)).IsGroebnerBasis G (Ideal.span G) := by
  intro G
  let m : MonomialOrder (Fin 3) := MonomialOrder.lex
  have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℚ) ≠ 0 := MvPolynomial.X_ne_zero i
  have hf0 : (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) ≠ 0 := mul_ne_zero (hX 0) (hX 1)
  have hg0 : (X 1 * X 2 : MvPolynomial (Fin 3) ℚ) ≠ 0 := mul_ne_zero (hX 1) (hX 2)
  refine m.isGroebnerBasis_span_of_hasSPolynomialChain
    (fun _ _ h0 ↦ m.isUnit_leadingCoeff.2 h0) ?_
  rintro f (rfl | rfl | rfl) _ g (rfl | rfl | rfl) _
  · exact HasSPolynomialChain.refl (by simp [G]) hf0
  · exact hasSPolynomialChain_two_step_left
  · exact hasSPolynomialChain_two_step_witness
  · exact hasSPolynomialChain_two_step_left.symm
  · exact HasSPolynomialChain.refl (by simp [G]) (hX 1)
  · exact hasSPolynomialChain_two_step_right
  · exact hasSPolynomialChain_two_step_witness.symm
  · exact hasSPolynomialChain_two_step_right.symm
  · exact HasSPolynomialChain.refl (by simp [G]) hg0

/-- Positive witness for `IsGroebnerBasis.isRadical_of_squarefree_field`: the hyperbola ideal
`⟨x₀ x₁ - 1⟩ ⊆ ℚ[x₀, x₁]` has squarefree `lex`-leading exponent `x₀ x₁` and is therefore radical. -/
theorem isRadical_hyperbola_witness :
    (Ideal.span ({X 0 * X 1 - 1} : Set (MvPolynomial (Fin 2) ℚ))).IsRadical := by
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let p : MvPolynomial (Fin 2) ℚ := X 0 * X 1 - 1
  have hGB : m.IsGroebnerBasis {p} (Ideal.span {p}) := by
    refine m.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
      (fun _ _ h0 ↦ m.isUnit_leadingCoeff.2 h0) ?_
    rintro _ rfl _ rfl
    simp
  have hdeg01 : m.degree (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [m.degree_mul (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1), m.degree_X, m.degree_X]
  have hdegp : m.degree p = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    dsimp [p]
    rw [m.degree_sub_of_lt, hdeg01]
    rw [m.degree_one, hdeg01]
    change MonomialOrder.lex.toSyn (0 : Fin 2 →₀ ℕ) <
      MonomialOrder.lex.toSyn (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
    rw [MonomialOrder.lex_lt_iff]
    exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
  refine hGB.isRadical_of_squarefree_field ?_
  rintro _ rfl _ i
  rw [hdegp]
  fin_cases i <;> simp

/-- **Sharpness of `isRadical_of_initialIdeal` (converse fails).** The parabola ideal
`I = ⟨x₀² - x₁⟩ ⊆ ℚ[x₀, x₁]` is radical (indeed prime), whereas its `lex`-initial ideal
`⟨x₀²⟩` is not radical since `x₀² ∈ in_lex(I)` and `x₀ ∉ in_lex(I)`. -/
theorem isRadical_and_not_isRadical_initialIdeal_parabola_witness :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2 - X 1}
    I.IsRadical ∧ ¬ ((MonomialOrder.lex (σ := Fin 2)).initialIdeal I).IsRadical := by
  intro I
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 - X 1
  constructor
  · -- Step 1: `I = ker (aeval ![X, X ^ 2] : ℚ[x₀, x₁] →ₐ[ℚ] Polynomial ℚ)`, hence prime/radical.
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ 2]
    have hI_eq_ker : I = RingHom.ker φ.toRingHom := by
      refine le_antisymm (Ideal.span_le.2 ?_) fun p hp ↦ ?_
      · rintro _ rfl
        simp [RingHom.mem_ker, φ]
      · -- Divide out `x₁` via `x₁ ≡ x₀² (mod I)`: `p - aeval ![X 0, X 0 ^ 2] p ∈ I`.
        let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
          MvPolynomial.aeval ![X 0, X 0 ^ 2]
        have hmod : ∀ q : MvPolynomial (Fin 2) ℚ,
            Ideal.Quotient.mk I (ψ q) = Ideal.Quotient.mk I q := by
          intro q
          have hhom : (Ideal.Quotient.mkₐ ℚ I).comp ψ = Ideal.Quotient.mkₐ ℚ I := by
            apply MvPolynomial.algHom_ext
            intro i
            fin_cases i
            · simp [ψ]
            · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ψ, aeval_X,
                Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
          exact AlgHom.congr_fun hhom q
        have hsub : p - ψ p ∈ I := Ideal.Quotient.eq.1 (hmod p).symm
        have hφp : φ p = 0 := RingHom.mem_ker.1 hp
        let ι : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Polynomial.aeval (X 0)
        have hιφ : ∀ q : MvPolynomial (Fin 2) ℚ, ι (φ q) = ψ q := by
          intro q
          have hhom : ι.comp φ = ψ := by
            apply MvPolynomial.algHom_ext
            intro i; fin_cases i <;> simp [ι, φ, ψ]
          exact AlgHom.congr_fun hhom q
        have hψ0 : ψ p = 0 := by
          rw [← hιφ p, hφp, map_zero]
        simpa [hψ0] using hsub
    rw [hI_eq_ker]
    exact (RingHom.ker_isPrime φ.toRingHom).isRadical
  · -- Step 2: `m.initialIdeal I = ⟨X 0 ^ 2⟩`, which contains `X 0 ^ 2` but not `X 0`.
    have hdeg02 : m.degree (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = Finsupp.single 0 2 := by
      rw [sq, m.degree_mul (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 0), m.degree_X]
      ext i; fin_cases i <;> simp
    have hlt_deg : m.degree (X 1 : MvPolynomial (Fin 2) ℚ) ≺[m]
        m.degree (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
      rw [m.degree_X, hdeg02]
      change MonomialOrder.lex.toSyn (Finsupp.single (1 : Fin 2) 1) <
        MonomialOrder.lex.toSyn (Finsupp.single (0 : Fin 2) 2)
      rw [MonomialOrder.lex_lt_iff]
      refine ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, ?_⟩
      simp
    have hlt_f : m.leadingTerm f = X 0 ^ 2 := by
      dsimp [f]
      rw [m.leadingTerm_sub_of_lt hlt_deg]
      have hlc : m.leadingCoeff (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = 1 := by
        rw [sq, m.leadingCoeff_mul, m.monic_X, one_mul]
      have hsingle : Finsupp.single (0 : Fin 2) 2 = Finsupp.single 0 1 + Finsupp.single 0 1 := by
        ext i; fin_cases i <;> simp
      rw [leadingTerm, hdeg02, hlc, sq, X, monomial_mul_monomial, one_mul, hsingle]
    have hinit : m.initialIdeal I = Ideal.span {X 0 ^ 2} := by
      dsimp [I]
      rw [m.initialIdeal_span_singleton, hlt_f]
    rw [hinit]
    intro hrad
    have hmem : (X 0 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.span ({X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) :=
      hrad ⟨2, Ideal.subset_span rfl⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem
    let ev : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
      (MvPolynomial.aeval ![Polynomial.X, 0]).toRingHom
    have hev := congrArg ev hq
    simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero] at hev
    have hdeg_eq := congrArg Polynomial.natDegree hev
    have hq0 : aeval ![(Polynomial.X : Polynomial ℚ), 0] q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hev
      exact Polynomial.X_ne_zero hev
    rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0,
      Polynomial.natDegree_X_pow] at hdeg_eq
    omega

end Witnesses

end MonomialOrder
