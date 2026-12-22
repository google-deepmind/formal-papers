/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.SumOfSquares.ThetaBody
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import PaperLib.RingTheory.Groebner.FacetHeight
import PaperLib.RingTheory.Groebner.RevlexPulling
import Mathlib.Tactic.FinCases

/-!
# Sturmfels–Sullivant Characterization of 2-Level Toric Configurations

This module formalizes under standard Lean axioms the Sturmfels–Sullivant characterization of
2-level (compressed) finite lattice-point configurations in a hyperplane via squarefreeness of
every reverse-lexicographic initial ideal of the associated complex toric ideal
`TauCeti.toricIdeal ℂ a`:

1. **Explicit base cases and non-compressed counterexample**:
   - `MvPolynomial.toricIdeal_fin_one_eq_bot` and
     `MvPolynomial.toricIdeal_fin_one_isSquarefree_and_isTwoLevel`: any singleton configuration
     `a : Fin 1 → (σ →₀ ℕ)` (`[Finite σ]`) has squarefree revlex initial ideals (`⊥` when
     `a 0 ≠ 0`, `⟨X 0⟩` when `a 0 = 0`) and `IsTwoLevel` real point set.
   - `MvPolynomial.toricIdeal_segment_eq_bot` and
     `MvPolynomial.toricIdeal_segment_isSquarefree_and_isTwoLevel`: the unit segment in
     `Fin 2 →₀ ℕ` has `⊥` toric ideal, squarefree revlex initial ideals, and `IsTwoLevel`.
   - `MvPolynomial.toricTrapezoid` and
     `MvPolynomial.toricTrapezoid_not_isSquarefree_and_not_isTwoLevel`: the four-point lattice
     trapezoid `(0,0,1), (1,0,1), (0,1,1), (1,2,1)` in `Fin 3 →₀ ℕ` (lying in the hyperplane
     `z = 1`) has a non-squarefree `degRevLex` initial ideal containing `X 2 ^ 2 * X 1` (from
     `X 2 ^ 2 * X 1 - X 3 * X 0 ^ 2 ∈ toricIdeal`) and is not `IsTwoLevel`.
2. **Sturmfels–Sullivant theorem**:
   - `MvPolynomial.sullivant_sturmfels_isTwoLevel_of_forall_revlex_squarefree`: an injective finite
     lattice configuration `a : I → (S →₀ ℕ)` lying in a hyperplane `∑ j, w j * a i j = 1` whose
     `degRevLex.comapEquiv e` initial ideals of `TauCeti.toricIdeal ℂ a` are all squarefree
     monomial ideals has a 2-level point set.
3. **First-order theta-exactness and constant-sum corollaries**:
   - `MvPolynomial.sullivant_sturmfels_isThetaExact_one_of_forall_revlex_squarefree`: deduction of
     `Optimization.SumOfSquares.IsThetaExact 1 I` for any real ideal `I` cutting out the
     configuration via `Optimization.SumOfSquares.isThetaExact_one_iff_isTwoLevel`.
   - `MvPolynomial.sullivant_sturmfels_isTwoLevel_of_sum_eq_const` and
     `MvPolynomial.sullivant_sturmfels_isThetaExact_one_of_sum_eq_const`: constant-sum
     specializations (`∑ j, a i j = c ≠ 0`, covering e.g. permutation matrices).

## Main definitions

- `MvPolynomial.toricTrapezoid`

## Main results

- `MvPolynomial.toricIdeal_fin_one_eq_bot`
- `MvPolynomial.toricIdeal_fin_one_isSquarefree_and_isTwoLevel`
- `MvPolynomial.toricIdeal_segment_eq_bot`
- `MvPolynomial.toricIdeal_segment_isSquarefree_and_isTwoLevel`
- `MvPolynomial.toricTrapezoid_not_isSquarefree_and_not_isTwoLevel`
- `MvPolynomial.sullivant_sturmfels_isTwoLevel_of_forall_revlex_squarefree`
- `MvPolynomial.sullivant_sturmfels_isThetaExact_one_of_forall_revlex_squarefree`
- `MvPolynomial.sullivant_sturmfels_isTwoLevel_of_sum_eq_const`
- `MvPolynomial.sullivant_sturmfels_isThetaExact_one_of_sum_eq_const`

## References

- B. Sturmfels, *Gröbner Bases and Convex Polytopes*, Univ. Lecture Ser. **8**, American
  Mathematical Society, Providence, RI, 1996, doi:10.1090/ulect/008, Corollary 8.9.
- S. Sullivant, *Compressed polytopes and statistical disclosure limitation*, Tohoku Math. J.
  **58** (2006), 433–445, doi:10.2748/tmj/1163775139, Corollary 2.5.
- J. Gouveia, P. A. Parrilo, and R. R. Thomas, *Theta bodies for polynomial ideals*, SIAM J.
  Optim. **20** (2010), 2097–2118.
* J. A. De Loera, C. Hillar, P. N. Malkin, M. Omar, *Recognizing Graph Theoretic Properties with
  Polynomial Ideals*, arXiv:1002.4435 (2010) (source licensed under CC BY 3.0).
-/

public section

open scoped MonomialOrder

namespace MvPolynomial

/-! ### 1. Private helpers for 2-levelness and affine polynomials -/

section PrivateHelpers

private theorem totalDegree_neg_le' {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree :=
  (neg_one_smul ℝ p) ▸ totalDegree_smul_le (-1) p

private theorem totalDegree_sub_le' {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree :=
  (sub_eq_add_neg p q).symm ▸
    (totalDegree_add p (-q)).trans (max_le_max_left _ (totalDegree_neg_le' q))

private theorem isTwoLevel_of_fintype' {ι σ : Type*} [Finite ι] {V : Set (σ → ℝ)}
    (g : ι → MvPolynomial σ ℝ) (hdeg : ∀ j, (g j).totalDegree ≤ 1)
    (hconv : convexHull ℝ V = {x : σ → ℝ | ∀ j, 0 ≤ eval x (g j)})
    (htwo : ∀ j, ∃ α : ℝ, ∀ x ∈ V, eval x (g j) = 0 ∨ eval x (g j) = α) :
    Optimization.SumOfSquares.IsTwoLevel V := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine Optimization.SumOfSquares.isTwoLevel_iff.mpr
    ⟨Fintype.card ι, fun j ↦ g (e.symm j), fun j ↦ hdeg _, ?_, fun j ↦ htwo _⟩
  rw [hconv]
  ext x
  simpa only [Set.mem_ofPred_eq] using e.symm.forall_congr_right.symm

private theorem isTwoLevel_singleton' {σ : Type*} [Finite σ] (v₀ : σ → ℝ) :
    Optimization.SumOfSquares.IsTwoLevel ({v₀} : Set (σ → ℝ)) := by
  classical
  cases nonempty_fintype σ
  let g : σ ⊕ σ → MvPolynomial σ ℝ :=
    Sum.elim (fun i ↦ X i - C (v₀ i)) (fun i ↦ C (v₀ i) - X i)
  refine isTwoLevel_of_fintype' g (fun j ↦ ?_) ?_ (fun j ↦ ⟨0, fun v hv ↦ ?_⟩)
  · rcases j with i | i
    · exact (totalDegree_sub_le' _ _).trans (by simp [totalDegree_X])
    · exact (totalDegree_sub_le' _ _).trans (by simp [totalDegree_X])
  · rw [convexHull_singleton]
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ funext fun i ↦ ?_⟩
    · subst hx
      rcases j with i | i
      · simp [g]
      · simp [g]
    · have h1 := hx (Sum.inl i)
      have h2 := hx (Sum.inr i)
      simp only [g, Sum.elim_inl, Sum.elim_inr, map_sub, eval_X, eval_C] at h1 h2
      linarith
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    left
    rcases j with i | i
    · simp [g]
    · simp [g]

private theorem eval_totalDegree_le_one_fin_three {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.totalDegree ≤ 1) (x : Fin 3 → ℝ) :
    eval x p = p.coeff 0 + x 0 * p.coeff (Finsupp.single 0 1) +
      x 1 * p.coeff (Finsupp.single 1 1) + x 2 * p.coeff (Finsupp.single 2 1) := by
  classical
  have hdecomp : p = C (p.coeff 0) + C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 1 + C (p.coeff (Finsupp.single 2 1)) * X 2 := by
    ext d
    have hcoeff_single (k : Fin 3) (c : ℝ) :
        (C c * X k : MvPolynomial (Fin 3) ℝ).coeff d =
          if d = Finsupp.single k 1 then c else 0 := by
      rw [X, C_mul_monomial, mul_one, coeff_monomial]
    have hcoeff_add (a b : MvPolynomial (Fin 3) ℝ) : (a + b).coeff d = a.coeff d + b.coeff d := rfl
    rw [hcoeff_add, hcoeff_add, hcoeff_add, coeff_C, hcoeff_single, hcoeff_single, hcoeff_single]
    by_cases hsum : d 0 + d 1 + d 2 ≤ 1
    · have hcases : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
          (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by omega
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have hd0 : d = 0 := by
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        subst hd0
        have hn0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          Ne.symm (Finsupp.single_ne_zero.2 one_ne_zero)
        have hn1 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 :=
          Ne.symm (Finsupp.single_ne_zero.2 one_ne_zero)
        have hn2 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 :=
          Ne.symm (Finsupp.single_ne_zero.2 one_ne_zero)
        simp [hn0, hn1, hn2]
      · have hd1 : d = Finsupp.single 0 1 := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
          · simp [h2]
        subst hd1
        have h11 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        have h12 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h ↦ by
          simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        simp [h11, h12]
      · have hd2 : d = Finsupp.single 1 1 := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
          · simp [h2]
        subst hd2
        have h21 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
          simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
        have h22 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h ↦ by
          simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
        simp [h21, h22]
      · have hd3 : d = Finsupp.single 2 1 := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
          · simp [h2]
        subst hd3
        have h31 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
          simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
        have h32 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
        simp [h31, h32]
    · have hd_not : d ∉ p.support := fun hd ↦ hsum <| by
        have hle := (MvPolynomial.le_totalDegree hd).trans hp
        simpa [Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hle
      have hpc : p.coeff d = 0 := notMem_support_iff.1 hd_not
      have hne0 : d ≠ 0 := fun h ↦ by
        subst h
        simp at hsum
      have hnes0 : d ≠ Finsupp.single (0 : Fin 3) 1 := fun h ↦ by
        subst h
        simp at hsum
      have hnes1 : d ≠ Finsupp.single (1 : Fin 3) 1 := fun h ↦ by
        subst h
        simp at hsum
      have hnes2 : d ≠ Finsupp.single (2 : Fin 3) 1 := fun h ↦ by
        subst h
        simp at hsum
      simp [hpc, hne0, hnes0, hnes1, hnes2]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_mul, eval_C, eval_X]
  ring

end PrivateHelpers

/-! ### 2. Base cases and non-compressed counterexample (standard Lean axioms) -/

section BaseAndSharpness

/-- Any nonzero single-point configuration `a : Fin 1 → (σ →₀ ℕ)` has trivial toric ideal `⊥`. -/
theorem toricIdeal_fin_one_eq_bot {σ : Type*} (R : Type*) [CommRing R]
    {a : Fin 1 → (σ →₀ ℕ)} (ha : a 0 ≠ 0) :
    TauCeti.toricIdeal R a = ⊥ := by
  rw [TauCeti.toricIdeal_eq_span, Ideal.span_eq_bot]
  rintro _ ⟨u, v, huv, rfl⟩
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ha
  have hcoord := congrArg (fun f : σ →₀ ℕ ↦ f j) huv
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, smul_apply, smul_eq_mul,
    zero_smul, implies_true] at hcoord
  have hu0 : u 0 = v 0 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) hcoord
  have huv_eq : u = v := Finsupp.ext fun i ↦ (Subsingleton.elim i 0) ▸ hu0
  rw [huv_eq, sub_self]

/-- **Base case on `Fin 1` (under standard Lean axioms)**: for any single-point configuration
`a : Fin 1 → (σ →₀ ℕ)` (`[Finite σ]`), every reverse-lexicographic initial ideal of
`TauCeti.toricIdeal ℂ a` is a squarefree monomial ideal, and the corresponding point set is
2-level. -/
theorem toricIdeal_fin_one_isSquarefree_and_isTwoLevel {σ : Type*} [Finite σ]
    (a : Fin 1 → (σ →₀ ℕ)) :
    (∀ e : Fin 1 ≃ Fin (Fintype.card (Fin 1)),
      IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal
          (TauCeti.toricIdeal ℂ a))) ∧
    Optimization.SumOfSquares.IsTwoLevel (Set.range fun i j ↦ ((a i j : ℕ) : ℝ)) := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · rcases eq_or_ne (a 0) 0 with ha0 | hane
    · set m := TauCeti.MonomialOrder.degRevLex.comapEquiv e
      have hle : m.initialIdeal (TauCeti.toricIdeal ℂ a) = Ideal.span {X (0 : Fin 1)} := by
        refine le_antisymm (MonomialOrder.initialIdeal_le_iff.2 fun p hp ↦ ?_)
          (Ideal.span_le.2 fun q hq ↦ ?_)
        · rcases eq_or_ne p 0 with rfl | hp0
          · simp
          · have hdeg_ne : m.degree p ≠ 0 := by
              intro hdeg0
              have hsupp : ∀ α ∈ p.support, α = 0 := fun α hα ↦ by
                have hle0 : m.toSyn α ≤ m.toSyn 0 := hdeg0 ▸ m.le_degree hα
                have hge0 : m.toSyn 0 ≤ m.toSyn α := by simp
                exact m.toSyn.injective (le_antisymm hle0 hge0)
              have hpC : p = C (p.coeff 0) := by
                have hsub : p.support ⊆ {0} := fun α hα ↦ Finset.mem_singleton.2 (hsupp α hα)
                conv_lhs => rw [p.as_sum]
                rw [Finset.sum_subset hsub (fun α _ hα ↦ by simp [notMem_support_iff.1 hα]),
                  Finset.sum_singleton, monomial_zero']
              have h0_mem : (0 : Fin 1 →₀ ℕ) ∈ p.support := by
                simpa [hdeg0] using m.degree_mem_support hp0
              have hc0 : p.coeff 0 ≠ 0 := mem_support_iff.1 h0_mem
              have heval := (TauCeti.mem_toricIdeal_iff.1 hp)
              rw [hpC, ← monomial_zero', TauCeti.aeval_single_monomial] at heval
              exact hc0 (AddMonoidAlgebra.single_eq_zero.1 heval)
            have hsingle : Finsupp.single (0 : Fin 1) 1 ≤ m.degree p := fun i ↦ by
              rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
              by_contra hlt
              have h0 : (m.degree p) 0 = 0 := by omega
              exact hdeg_ne (Finsupp.ext fun j ↦ (Subsingleton.elim j 0) ▸ h0)
            obtain ⟨d, hd⟩ := le_iff_exists_add.mp hsingle
            rw [MonomialOrder.leadingTerm, hd, ← one_mul (m.leadingCoeff p),
              ← monomial_mul_monomial, ← X]
            exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · rw [Set.mem_singleton_iff.1 hq]
          have hmem_sub : monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℂ) - monomial 0 1 ∈
              TauCeti.toricIdeal ℂ a := by
            rw [TauCeti.monomial_sub_monomial_mem_toricIdeal_iff]
            simp [Finsupp.linearCombination_apply, ha0]
          have hlt0 : (0 : Fin 1 →₀ ℕ) ≺[m] Finsupp.single 0 1 := by
            rw [map_zero]
            exact m.toSyn_lt_iff_ne_zero.2
              ((m.toSyn_eq_zero_iff (Finsupp.single 0 1)).not.2
                (Finsupp.single_ne_zero.2 one_ne_zero))
          have hlt_eq := PaperLib.MvPolynomial.leadingTerm_monomial_sub_monomial (R := ℂ) m hlt0
          rw [← X] at hlt_eq
          exact hlt_eq ▸ MonomialOrder.leadingTerm_mem_initialIdeal hmem_sub
      rw [hle]
      simpa [Set.image_singleton, squarefreeMonomial_singleton] using
        isSquarefreeMonomialIdeal_span_image (R := ℂ) ({{0}} : Set (Finset (Fin 1)))
    · rw [toricIdeal_fin_one_eq_bot ℂ hane, MonomialOrder.initialIdeal_bot]
      exact isSquarefreeMonomialIdeal_bot
  · have hrange :
        (Set.range fun (i : Fin 1) (j : σ) ↦ ((a i j : ℕ) : ℝ)) =
          {fun j ↦ ((a 0 j : ℕ) : ℝ)} := by
      ext x
      simp [eq_comm]
    exact hrange ▸ isTwoLevel_singleton' _

/-- The unit segment configuration `a 0 = single 0 1, a 1 = single 1 1` in `Fin 2 →₀ ℕ` has
trivial toric ideal `⊥`. -/
theorem toricIdeal_segment_eq_bot (R : Type*) [CommRing R] :
    TauCeti.toricIdeal R (fun i : Fin 2 ↦ Finsupp.single i (1 : ℕ)) = ⊥ := by
  rw [TauCeti.toricIdeal_eq_span, Ideal.span_eq_bot]
  rintro _ ⟨u, v, huv, rfl⟩
  have hlin (w : Fin 2 →₀ ℕ) :
      Finsupp.linearCombination ℕ (fun i : Fin 2 ↦ Finsupp.single i (1 : ℕ)) w = w := by
    ext j
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Fin.sum_univ_two]
    fin_cases j
    · simp
    · simp
  rw [hlin u, hlin v] at huv
  rw [huv, sub_self]

/-- **Segment base case (under standard Lean axioms)**: the unit segment
`a 0 = single 0 1, a 1 = single 1 1` in `Fin 2 →₀ ℕ` has squarefree reverse-lexicographic initial
ideals for every variable ordering and a 2-level real configuration. -/
theorem toricIdeal_segment_isSquarefree_and_isTwoLevel :
    (∀ e : Fin 2 ≃ Fin (Fintype.card (Fin 2)),
      IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal
          (TauCeti.toricIdeal ℂ (fun i : Fin 2 ↦ Finsupp.single i (1 : ℕ))))) ∧
    Optimization.SumOfSquares.IsTwoLevel
      (Set.range fun (i j : Fin 2) ↦ ((Finsupp.single i (1 : ℕ) j : ℕ) : ℝ)) := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · rw [toricIdeal_segment_eq_bot ℂ, MonomialOrder.initialIdeal_bot]
    exact isSquarefreeMonomialIdeal_bot
  · set V : Set (Fin 2 → ℝ) :=
      Set.range fun (i j : Fin 2) ↦ ((Finsupp.single i (1 : ℕ) j : ℕ) : ℝ)
    let g : Fin 4 → MvPolynomial (Fin 2) ℝ := ![X 0, X 1, X 0 + X 1 - 1, 1 - X 0 - X 1]
    have hg_deg : ∀ j : Fin 4, (g j).totalDegree ≤ 1 := by
      intro j
      fin_cases j
      · exact (totalDegree_X (0 : Fin 2)).le
      · exact (totalDegree_X (1 : Fin 2)).le
      · exact (totalDegree_sub_le' _ _).trans (max_le ((totalDegree_add _ _).trans
          (max_le (totalDegree_X 0).le (totalDegree_X 1).le)) (by simp))
      · exact (totalDegree_sub_le' _ _).trans (max_le ((totalDegree_sub_le' _ _).trans
          (max_le (by simp) (totalDegree_X 0).le)) (totalDegree_X 1).le)
    refine Optimization.SumOfSquares.isTwoLevel_iff.mpr ⟨4, g, hg_deg, ?_, fun j ↦ ?_⟩
    · refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
      · rintro _ ⟨i, rfl⟩ j
        fin_cases i
        · fin_cases j
          · simp [g]
          · simp [g]
          · simp [g]
          · simp [g]
        · fin_cases j
          · simp [g]
          · simp [g]
          · simp [g]
          · simp [g]
      · intro x hx y hy a b ha hb hab j
        have hconv : Convex ℝ {z : Fin 2 → ℝ | 0 ≤ eval z (g j)} :=
          fun u hu w hw c d hc hd hcd ↦ by
            change 0 ≤ eval (c • u + d • w) (g j)
            change 0 ≤ eval u (g j) at hu
            change 0 ≤ eval w (g j) at hw
            fin_cases j
            · dsimp [g] at hu hw ⊢
              simp only [eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hw ⊢
              nlinarith
            · dsimp [g] at hu hw ⊢
              simp only [eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hw ⊢
              nlinarith
            · dsimp [g] at hu hw ⊢
              simp only [map_sub, map_add, map_one, eval_X, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul] at hu hw ⊢
              nlinarith
            · dsimp [g] at hu hw ⊢
              simp only [map_sub, map_one, eval_X, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul] at hu hw ⊢
              nlinarith
        exact hconv (hx j) (hy j) ha hb hab
      · intro x hx
        have h0 : 0 ≤ x 0 := by simpa [g] using hx 0
        have h1 : 0 ≤ x 1 := by simpa [g] using hx 1
        have h2 : 0 ≤ x 0 + x 1 - 1 := by simpa [g] using hx 2
        have h3 : 0 ≤ 1 - x 0 - x 1 := by simpa [g] using hx 3
        have hsum : x 0 + x 1 = 1 := by linarith
        let v₀ : Fin 2 → ℝ := fun j ↦ ((Finsupp.single (0 : Fin 2) (1 : ℕ) j : ℕ) : ℝ)
        let v₁ : Fin 2 → ℝ := fun j ↦ ((Finsupp.single (1 : Fin 2) (1 : ℕ) j : ℕ) : ℝ)
        have hxeq : x = x 0 • v₀ + x 1 • v₁ := by
          ext j
          fin_cases j
          · simp [v₀, v₁]
          · simp [v₀, v₁]
        rw [hxeq]
        exact convex_convexHull ℝ V (subset_convexHull ℝ V ⟨0, rfl⟩)
          (subset_convexHull ℝ V ⟨1, rfl⟩) h0 h1 hsum
    · fin_cases j
      · refine ⟨1, ?_⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · simp [g]
        · simp [g]
      · refine ⟨1, ?_⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · simp [g]
        · simp [g]
      · refine ⟨0, ?_⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · simp [g]
        · simp [g]
      · refine ⟨0, ?_⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · simp [g]
        · simp [g]

/-- The four-point lattice trapezoid `(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 2, 1)` in
`Fin 3 →₀ ℕ`, lying on the hyperplane `z = 1`. -/
@[expose] noncomputable def toricTrapezoid : Fin 4 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 2 1
  | 1 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 2 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 3 => Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1

/-- Definitional formula for `MvPolynomial.toricTrapezoid`. -/
theorem toricTrapezoid_def :
    toricTrapezoid = fun i : Fin 4 ↦ match i with
      | 0 => Finsupp.single 2 1
      | 1 => Finsupp.single 0 1 + Finsupp.single 2 1
      | 2 => Finsupp.single 1 1 + Finsupp.single 2 1
      | 3 => Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1 :=
  rfl

/-- Pointwise evaluation of `MvPolynomial.toricTrapezoid` at index `0`. -/
@[simp]
theorem toricTrapezoid_zero : toricTrapezoid 0 = Finsupp.single 2 1 := rfl

/-- Pointwise evaluation of `MvPolynomial.toricTrapezoid` at index `1`. -/
@[simp]
theorem toricTrapezoid_one :
    toricTrapezoid 1 = Finsupp.single 0 1 + Finsupp.single 2 1 := rfl

/-- Pointwise evaluation of `MvPolynomial.toricTrapezoid` at index `2`. -/
@[simp]
theorem toricTrapezoid_two :
    toricTrapezoid 2 = Finsupp.single 1 1 + Finsupp.single 2 1 := rfl

/-- Pointwise evaluation of `MvPolynomial.toricTrapezoid` at index `3`. -/
@[simp]
theorem toricTrapezoid_three :
    toricTrapezoid 3 = Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1 := rfl

private theorem toricTrapezoid_linearCombination_eq_imp {α β : Fin 4 →₀ ℕ}
    (hβ : β ≤ Finsupp.single 1 1 + Finsupp.single 2 1)
    (hAB : Finsupp.linearCombination ℕ toricTrapezoid α =
      Finsupp.linearCombination ℕ toricTrapezoid β) :
    α = β := by
  have hlin (w : Fin 4 →₀ ℕ) :
      Finsupp.linearCombination ℕ toricTrapezoid w =
        w 0 • toricTrapezoid 0 + w 1 • toricTrapezoid 1 +
          w 2 • toricTrapezoid 2 + w 3 • toricTrapezoid 3 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Fin.sum_univ_four]
  rw [hlin α, hlin β] at hAB
  have hc (j : Fin 3) := congrArg (fun f : Fin 3 →₀ ℕ ↦ f j) hAB
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    toricTrapezoid_zero, toricTrapezoid_one, toricTrapezoid_two, toricTrapezoid_three,
    Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    mul_zero, mul_one, zero_add, add_zero] at hc0 hc1 hc2
  have hβ0 : β 0 = 0 := Nat.eq_zero_of_le_zero <| by
    simpa [Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)] using hβ 0
  have hβ1 : β 1 ≤ 1 := by
    simpa [Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1)] using hβ 1
  have hβ2 : β 2 ≤ 1 := by
    simpa [Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2)] using hβ 2
  have hβ3 : β 3 = 0 := Nat.eq_zero_of_le_zero <| by
    simpa [Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3)] using hβ 3
  ext i
  fin_cases i
  · change α 0 = β 0
    omega
  · change α 1 = β 1
    omega
  · change α 2 = β 2
    omega
  · change α 3 = β 3
    omega

/-- **Non-compressed lattice trapezoid counterexample (under standard Lean axioms)**: the
four-point lattice trapezoid `toricTrapezoid` is injective and lies on the hyperplane `z = 1`, yet
its toric ideal contains `X 2 ^ 2 * X 1 - X 3 * X 0 ^ 2`, its `degRevLex` initial ideal contains
`X 2 ^ 2 * X 1` and is not squarefree, and its point set is not 2-level. -/
theorem toricTrapezoid_not_isSquarefree_and_not_isTwoLevel :
    Function.Injective toricTrapezoid ∧
    (∃ w : Fin 3 → ℝ, ∀ i : Fin 4,
      ∑ j : Fin 3, w j * ((toricTrapezoid i j : ℕ) : ℝ) = 1) ∧
    (X 2 ^ 2 * X 1 - X 3 * X 0 ^ 2 : MvPolynomial (Fin 4) ℂ) ∈
      TauCeti.toricIdeal ℂ toricTrapezoid ∧
    (X 2 ^ 2 * X 1 : MvPolynomial (Fin 4) ℂ) ∈
      (TauCeti.MonomialOrder.degRevLex.comapEquiv (Equiv.refl (Fin 4))).initialIdeal
        (TauCeti.toricIdeal ℂ toricTrapezoid) ∧
    ¬ IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv (Equiv.refl (Fin 4))).initialIdeal
          (TauCeti.toricIdeal ℂ toricTrapezoid)) ∧
    ¬ Optimization.SumOfSquares.IsTwoLevel
        (Set.range fun i j ↦ ((toricTrapezoid i j : ℕ) : ℝ)) := by
  let u : Fin 4 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 1 1
  let v : Fin 4 →₀ ℕ := Finsupp.single 3 1 + Finsupp.single 0 2
  have hu_eq : (X 2 ^ 2 * X 1 : MvPolynomial (Fin 4) ℂ) = monomial u 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  have hv_eq : (X 3 * X 0 ^ 2 : MvPolynomial (Fin 4) ℂ) = monomial v 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  have hlin_uv : Finsupp.linearCombination ℕ toricTrapezoid u =
      Finsupp.linearCombination ℕ toricTrapezoid v := by
    ext j
    fin_cases j
    · simp [u, v, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four,
        toricTrapezoid]
    · simp [u, v, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four,
        toricTrapezoid]
    · simp [u, v, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four,
        toricTrapezoid]
  have hbin_mem : (X 2 ^ 2 * X 1 - X 3 * X 0 ^ 2 : MvPolynomial (Fin 4) ℂ) ∈
      TauCeti.toricIdeal ℂ toricTrapezoid := by
    rw [hu_eq, hv_eq, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff]
    exact hlin_uv
  have hvu_lt : v ≺[TauCeti.MonomialOrder.degRevLex] u := by
    rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    refine Or.inr ⟨by simp [u, v], 3, fun j hj ↦ absurd hj (Fin.not_lt.2 (Fin.le_last j)),
      by simp [u, v]⟩
  have hlt_eq :
      TauCeti.MonomialOrder.degRevLex.leadingTerm
          (X 2 ^ 2 * X 1 - X 3 * X 0 ^ 2 : MvPolynomial (Fin 4) ℂ) =
        X 2 ^ 2 * X 1 := by
    rw [hu_eq, hv_eq]
    exact PaperLib.MvPolynomial.leadingTerm_monomial_sub_monomial (R := ℂ)
      TauCeti.MonomialOrder.degRevLex hvu_lt
  have hmon_mem : (X 2 ^ 2 * X 1 : MvPolynomial (Fin 4) ℂ) ∈
      (TauCeti.MonomialOrder.degRevLex.comapEquiv (Equiv.refl (Fin 4))).initialIdeal
        (TauCeti.toricIdeal ℂ toricTrapezoid) := by
    rw [MonomialOrder.comapEquiv_refl, ← hlt_eq]
    exact MonomialOrder.leadingTerm_mem_initialIdeal hbin_mem
  refine ⟨?_, ?_, hbin_mem, hmon_mem, ?_, ?_⟩
  · intro i₁ i₂ h
    have hval : ∀ i : Fin 4,
        toricTrapezoid i 0 + 2 * toricTrapezoid i 1 = (![0, 1, 2, 5] : Fin 4 → ℕ) i := by
      intro i
      fin_cases i
      · simp
      · simp
      · simp
      · simp
    have heq : (![0, 1, 2, 5] : Fin 4 → ℕ) i₁ = (![0, 1, 2, 5] : Fin 4 → ℕ) i₂ := by
      rw [← hval i₁, ← hval i₂, h]
    have hinj_vec : ∀ a b : Fin 4,
        (![0, 1, 2, 5] : Fin 4 → ℕ) a = (![0, 1, 2, 5] : Fin 4 → ℕ) b → a = b := by
      decide
    exact hinj_vec i₁ i₂ heq
  · refine ⟨![0, 0, 1], fun i ↦ ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
  · rw [MonomialOrder.comapEquiv_refl]
    rw [MonomialOrder.comapEquiv_refl] at hmon_mem
    intro hsq
    have h12_mem : squarefreeMonomial ℂ u.support ∈
        TauCeti.MonomialOrder.degRevLex.initialIdeal (TauCeti.toricIdeal ℂ toricTrapezoid) :=
      PaperLib.MvPolynomial.squarefreeMonomial_support_mem_of_isSquarefree hsq (hu_eq ▸ hmon_mem)
    have hsupp_u : u.support = ({1, 2} : Finset (Fin 4)) := by
      ext i
      fin_cases i
      · simp [u]
      · simp [u]
      · simp [u]
      · simp [u]
    have hsf_eq : squarefreeMonomial ℂ u.support =
        monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (1 : ℂ) := by
      rw [hsupp_u, squarefreeMonomial_eq_monomial, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    rw [hsf_eq, MonomialOrder.monomial_mem_initialIdeal_iff] at h12_mem
    obtain ⟨f, hfI, hf0, hfdeg⟩ := h12_mem
    let β := TauCeti.MonomialOrder.degRevLex.degree f
    have hβ_mem : β ∈ f.support := TauCeti.MonomialOrder.degRevLex.degree_mem_support hf0
    have hcoeff_ev :
        (aeval (fun i ↦ AddMonoidAlgebra.single (toricTrapezoid i) (1 : ℂ)) f).coeff
          (Finsupp.linearCombination ℕ toricTrapezoid β) = 0 := by
      rw [TauCeti.mem_toricIdeal_iff.1 hfI]
      rfl
    have hcoeff_sum :
        (aeval (fun i ↦ AddMonoidAlgebra.single (toricTrapezoid i) (1 : ℂ)) f).coeff
          (Finsupp.linearCombination ℕ toricTrapezoid β) = f.coeff β := by
      conv_lhs => rw [f.as_sum, map_sum]
      simp only [TauCeti.aeval_single_monomial, AddMonoidAlgebra.coeff_sum,
        AddMonoidAlgebra.coeff_single, sum_apply]
      simp_rw [Finsupp.single_apply]
      rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hαβ
        rw [ite_eq_right]
        intro heq
        exact hαβ (toricTrapezoid_linearCombination_eq_imp hfdeg heq.symm)
      · intro hnot
        exact absurd hβ_mem hnot
    rw [hcoeff_sum] at hcoeff_ev
    exact mem_support_iff.1 hβ_mem hcoeff_ev
  · set V : Set (Fin 3 → ℝ) := Set.range fun i j ↦ ((toricTrapezoid i j : ℕ) : ℝ)
    intro htwo_lev
    obtain ⟨m, g, hdeg, hconv, htwo⟩ := Optimization.SumOfSquares.isTwoLevel_iff.mp htwo_lev
    let q : Fin 3 → ℝ := ![0, -1, 1]
    have hq_notMem : q ∉ convexHull ℝ V := fun hq ↦ by
      have hsub : convexHull ℝ V ⊆ {x : Fin 3 → ℝ | 0 ≤ x 1} := convexHull_min
        (by
          rintro _ ⟨i, rfl⟩
          exact Nat.cast_nonneg (α := ℝ) _)
        (fun x hx y hy a b ha hb _ ↦ add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
      have hq1 : 0 ≤ q 1 := hsub hq
      have hqm : q 1 = -1 := rfl
      linarith
    rw [hconv] at hq_notMem
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hq_notMem
    obtain ⟨j, hj⟩ := hq_notMem
    obtain ⟨α, hα⟩ := htwo j
    let p₀ : Fin 3 → ℝ := fun k ↦ ((toricTrapezoid 0 k : ℕ) : ℝ)
    let p₁ : Fin 3 → ℝ := fun k ↦ ((toricTrapezoid 1 k : ℕ) : ℝ)
    let p₂ : Fin 3 → ℝ := fun k ↦ ((toricTrapezoid 2 k : ℕ) : ℝ)
    let p₃ : Fin 3 → ℝ := fun k ↦ ((toricTrapezoid 3 k : ℕ) : ℝ)
    have hv0_nn : 0 ≤ eval p₀ (g j) := (hconv ▸ subset_convexHull ℝ V ⟨0, rfl⟩) j
    have hv1_nn : 0 ≤ eval p₁ (g j) := (hconv ▸ subset_convexHull ℝ V ⟨1, rfl⟩) j
    have h0 := hα p₀ ⟨0, rfl⟩
    have h2 := hα p₂ ⟨2, rfl⟩
    have h3 := hα p₃ ⟨3, rfl⟩
    have hev_q : eval q (g j) =
        (g j).coeff 0 - (g j).coeff (Finsupp.single 1 1) +
          (g j).coeff (Finsupp.single 2 1) := by
      rw [eval_totalDegree_le_one_fin_three (hdeg j) q]
      simp [q]
      ring
    have hev_0 : eval p₀ (g j) =
        (g j).coeff 0 + (g j).coeff (Finsupp.single 2 1) := by
      rw [eval_totalDegree_le_one_fin_three (hdeg j) p₀]
      simp [p₀]
    have hev_1 : eval p₁ (g j) =
        (g j).coeff 0 + (g j).coeff (Finsupp.single 0 1) +
          (g j).coeff (Finsupp.single 2 1) := by
      rw [eval_totalDegree_le_one_fin_three (hdeg j) p₁]
      simp [p₁, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have hev_2 : eval p₂ (g j) =
        (g j).coeff 0 + (g j).coeff (Finsupp.single 1 1) +
          (g j).coeff (Finsupp.single 2 1) := by
      rw [eval_totalDegree_le_one_fin_three (hdeg j) p₂]
      simp [p₂, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have hev_3 : eval p₃ (g j) =
        (g j).coeff 0 + (g j).coeff (Finsupp.single 0 1) +
          2 * (g j).coeff (Finsupp.single 1 1) + (g j).coeff (Finsupp.single 2 1) := by
      rw [eval_totalDegree_le_one_fin_three (hdeg j) p₃]
      simp [p₃, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have hrel1 : eval q (g j) = 2 * eval p₀ (g j) - eval p₂ (g j) := by linarith
    have hrel2 : eval p₃ (g j) + 2 * eval p₀ (g j) = eval p₁ (g j) + 2 * eval p₂ (g j) := by
      linarith
    rcases h2 with h2 | h2
    · linarith [hrel1, h2]
    · rcases h0 with h0 | h0
      · rcases h3 with h3 | h3
        · linarith [hrel1, hrel2, h0, h2, h3]
        · linarith [hrel1, hrel2, h0, h2, h3]
      · linarith [hrel1, hrel2, h0, h2]

end BaseAndSharpness

/-! ### 3. Sturmfels–Sullivant theorem -/

section SturmfelsSullivant

/-- **Sturmfels–Sullivant characterization of 2-level toric configurations**: let
`a : I → (S →₀ ℕ)` be an injective finite family of exponent vectors lying in an affine hyperplane
`∑ j, w j * a i j = 1`. If the initial ideal
`(degRevLex.comapEquiv e).initialIdeal (toricIdeal ℂ a)`
is a squarefree monomial ideal for every variable ordering `e : I ≃ Fin (Fintype.card I)`, then
the configuration `Set.range fun i j ↦ ((a i j : ℕ) : ℝ)` is 2-level.

References:
* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, Univ. Lecture Ser. **8**, AMS (1996),
  Corollary 8.9.
* S. Sullivant, *Compressed polytopes and statistical disclosure limitation*, Tohoku Math. J.
  **58** (2006), 433–445, Corollary 2.5. -/
theorem sullivant_sturmfels_isTwoLevel_of_forall_revlex_squarefree
    {I S : Type*} [Fintype I] [Fintype S]
    {a : I → (S →₀ ℕ)} (hinj : Function.Injective a)
    (hw : ∃ w : S → ℝ, ∀ i : I, ∑ j : S, w j * ((a i j : ℕ) : ℝ) = 1)
    (hsq : ∀ e : I ≃ Fin (Fintype.card I),
      MvPolynomial.IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal (TauCeti.toricIdeal ℂ a))) :
    Optimization.SumOfSquares.IsTwoLevel (Set.range fun i j ↦ ((a i j : ℕ) : ℝ)) :=
  PaperLib.MvPolynomial.isTwoLevel_of_forall_revlex_squarefree hinj hw hsq

end SturmfelsSullivant

/-! ### 4. First-order theta-exactness and constant-sum corollaries -/

section Corollaries

/-- **First-order theta-exactness via Sturmfels–Sullivant**: any real polynomial ideal
`I : Ideal (MvPolynomial σ ℝ)` whose real variety `MvPolynomial.zeroLocus ℝ I` is the point
configuration `Set.range fun i j ↦ ((a i j : ℕ) : ℝ)` satisfying the hyperplane and squarefree
revlex initial-ideal hypotheses is `TH_1`-exact (`Optimization.SumOfSquares.IsThetaExact 1 I`). -/
theorem sullivant_sturmfels_isThetaExact_one_of_forall_revlex_squarefree
    {ι σ : Type*} [Fintype ι] [Fintype σ]
    {a : ι → (σ →₀ ℕ)} (hinj : Function.Injective a)
    (hw : ∃ w : σ → ℝ, ∀ i : ι, ∑ j : σ, w j * ((a i j : ℕ) : ℝ) = 1)
    (hsq : ∀ e : ι ≃ Fin (Fintype.card ι),
      IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal (TauCeti.toricIdeal ℂ a)))
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal)
    (hV : MvPolynomial.zeroLocus ℝ I = Set.range fun i j ↦ ((a i j : ℕ) : ℝ)) :
    Optimization.SumOfSquares.IsThetaExact 1 I := by
  have hfin : (MvPolynomial.zeroLocus ℝ I).Finite := by
    rw [hV]
    exact Set.finite_range _
  rw [Optimization.SumOfSquares.isThetaExact_one_iff_isTwoLevel hI hfin, hV]
  exact sullivant_sturmfels_isTwoLevel_of_forall_revlex_squarefree hinj hw hsq

/-- **Constant-sum specialization (2-levelness)**: if an injective configuration `a : ι → (σ →₀ ℕ)`
has constant coordinate sum `∑ j, ((a i j : ℕ) : ℝ) = c` with `c ≠ 0` (for example, permutation
matrices with sum `n`), and every reverse-lexicographic initial ideal of `TauCeti.toricIdeal ℂ a`
is squarefree, then `Set.range fun i j ↦ ((a i j : ℕ) : ℝ)` is 2-level. -/
theorem sullivant_sturmfels_isTwoLevel_of_sum_eq_const
    {ι σ : Type*} [Fintype ι] [Fintype σ]
    {a : ι → (σ →₀ ℕ)} (hinj : Function.Injective a) {c : ℝ} (hc : c ≠ 0)
    (hsum : ∀ i : ι, ∑ j : σ, ((a i j : ℕ) : ℝ) = c)
    (hsq : ∀ e : ι ≃ Fin (Fintype.card ι),
      IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal (TauCeti.toricIdeal ℂ a))) :
    Optimization.SumOfSquares.IsTwoLevel (Set.range fun i j ↦ ((a i j : ℕ) : ℝ)) :=
  sullivant_sturmfels_isTwoLevel_of_forall_revlex_squarefree hinj
    ⟨fun _ ↦ c⁻¹, fun i ↦ by
      rw [← Finset.mul_sum, hsum i, inv_mul_cancel₀ hc]⟩ hsq

/-- **Constant-sum specialization (`TH_1`-exactness)**: under the constant-sum hypothesis
`∑ j, ((a i j : ℕ) : ℝ) = c ≠ 0` and squarefree revlex initial ideals, any real ideal `I`
with `MvPolynomial.zeroLocus ℝ I = Set.range fun i j ↦ ((a i j : ℕ) : ℝ)` satisfies
`Optimization.SumOfSquares.IsThetaExact 1 I`. -/
theorem sullivant_sturmfels_isThetaExact_one_of_sum_eq_const
    {ι σ : Type*} [Fintype ι] [Fintype σ]
    {a : ι → (σ →₀ ℕ)} (hinj : Function.Injective a) {c : ℝ} (hc : c ≠ 0)
    (hsum : ∀ i : ι, ∑ j : σ, ((a i j : ℕ) : ℝ) = c)
    (hsq : ∀ e : ι ≃ Fin (Fintype.card ι),
      IsSquarefreeMonomialIdeal
        ((TauCeti.MonomialOrder.degRevLex.comapEquiv e).initialIdeal (TauCeti.toricIdeal ℂ a)))
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal)
    (hV : MvPolynomial.zeroLocus ℝ I = Set.range fun i j ↦ ((a i j : ℕ) : ℝ)) :
    Optimization.SumOfSquares.IsThetaExact 1 I :=
  sullivant_sturmfels_isThetaExact_one_of_forall_revlex_squarefree hinj
    ⟨fun _ ↦ c⁻¹, fun i ↦ by
      rw [← Finset.mul_sum, hsum i, inv_mul_cancel₀ hc]⟩ hsq hI hV

end Corollaries

end MvPolynomial

end
