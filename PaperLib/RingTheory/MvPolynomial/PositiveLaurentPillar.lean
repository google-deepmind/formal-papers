module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent

import Mathlib.Tactic.Linarith
import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.Decidability

/-!
# Einsiedler–Mouat–Tuncel Decidability Theorem for Positive Laurent Polynomials

This module proves unconditionally under standard Lean axioms the published theorem of Einsiedler,
Mouat, and Tuncel (2003) reducing decidability of whether a finitely generated Laurent submodule of
`(ℝ[X₁^{±1}, ..., Xₖ^{±1}])ⁿ` contains a positive Laurent tuple to decidability of the box
positivity problem `ExistPosOnBox` on rational positive boxes `[p, q]ᵏ` (`0 < p ≤ q`).

Alongside the main decidability theorem and its specializations to fixed `(k, n)`, this module
provides the `n = 0` and `k = 0` base cases, a negative/sharpness witness with no positive Laurent
tuple, and a positive witness demonstrating sharpness of the positivity requirement `0 < p` for
`ExistPosOnBox`.

## Main declarations

* `AddMonoidAlgebra.einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple`: unconditional
  proof of the Einsiedler–Mouat–Tuncel decidability theorem (Einsiedler–Mouat–Tuncel 2003,
  *Monatshefte für Mathematik* 140(4), 267–283, Lemma 5.3 & Procedure 6.3).
* `AddMonoidAlgebra.computablePred_exists_isPosLaurentTuple_fixed`: specialization to fixed
  `(k, n)` on `List (Fin n → MvPolynomial (Fin k) ℚ)`.
* `AddMonoidAlgebra.computablePred_exists_isPosCoeffTuple_fixed`: polynomial-submodule decidability
  specialization for fixed `(k, n)`.
* `AddMonoidAlgebra.computablePred_exists_isPosLaurentTuple_zero_rank`: `n = 0` base case.
* `AddMonoidAlgebra.computablePred_exists_isPosLaurentTuple_zero_vars`: `k = 0` base case proved
  directly from `hExistPos`.
* `AddMonoidAlgebra.exists_laurentSpan_no_isPosLaurentTuple`: negative witness in `k = 1, n = 2`
  where both `ExistPosOnBox` and positive Laurent tuple existence fail.
* `AddMonoidAlgebra.exists_laurentSpan_isPosLaurentTuple`: positive witness in `k = 1, n = 1`
  (`1 + X₀`) where a positive Laurent tuple exists, `ExistPosOnBox` holds for all `0 < p`, and
  `ExistPosOnBox` fails on `[-1, 1]`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace AddMonoidAlgebra

/-! ### 1. Einsiedler–Mouat–Tuncel Decidability Theorem and Corollaries -/

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {φ : α → β} (hP : ComputablePred P) (hφ : Computable φ) :
    ComputablePred fun a ↦ P (φ a) := by
  obtain ⟨decP, hdec⟩ := hP
  refine ⟨fun a ↦ decP (φ a), ?_⟩
  exact hdec.comp hφ

/-- **Einsiedler–Mouat–Tuncel decidability theorem for positive Laurent polynomials**
(M. Einsiedler, R. Mouat, and S. Tuncel, *When Does a Submodule of
$(\mathbb{R}[x_1, \dots, x_k])^n$ Contain a Positive Element?*, Monatshefte für Mathematik 140
(2003), no. 4, 267–283, Lemma 5.3 & Procedure 6.3): if the box positivity predicate
`0 < p ∧ p ≤ q ∧ ExistPosOnBox (laurentSpanRealOfLists k n G) p q` is computable on rational
inputs `(k, n, G, p, q)`, then the existence of a positive Laurent polynomial tuple in
`laurentSpanRealOfLists k n G` is computable on `(k, n, G)`. -/
theorem einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          ExistPosOnBox (laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) ↦
        ∃ f ∈ laurentSpanRealOfLists x.1.1 x.1.2 x.2, IsPosLaurentTuple f :=
  PaperLib.computablePred_exists_isPosLaurentTuple hExistPos

/-- Specialization of `einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple` to fixed
`(k, n)` on lists of rational `n`-tuples of `k`-variable polynomials. -/
theorem computablePred_exists_isPosLaurentTuple_fixed (k n : ℕ)
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          ExistPosOnBox (laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    ComputablePred
      fun G : List (Fin n → MvPolynomial (Fin k) ℚ) ↦
        ∃ f ∈ laurentSpanOfList
          (G.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)),
          IsPosLaurentTuple f := by
  have hmain := einsiedlerMouatTuncel_computablePred_exists_isPosLaurentTuple hExistPos
  have hmap : Computable
      (fun G : List (Fin n → MvPolynomial (Fin k) ℚ) ↦
        ((k, n), G.map (MvPolynomial.toMonomialLists k n))) := by
    have henc : Primrec (fun G : List (Fin n → MvPolynomial (Fin k) ℚ) ↦
        G.map (MvPolynomial.toMonomialLists k n)) :=
      Primrec.list_map Primrec.id
        ((MvPolynomial.primrec_toMonomialLists (R := ℚ) k n).comp Primrec.snd).to₂
    exact (Primrec.pair (Primrec.const (k, n)) henc).to_comp
  refine (computablePred_comp hmain hmap).of_eq fun G ↦ ?_
  have hspan :
      laurentSpanRealOfLists k n (G.map (MvPolynomial.toMonomialLists k n)) =
        laurentSpanOfList (G.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)) := by
    rw [laurentSpanRealOfLists_def, List.map_map]
    congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    funext i
    simp only [Function.comp_apply, MvPolynomial.tupleOfMonomialLists_toMonomialLists]
  rw [hspan]

/-- Specialization to fixed `(k, n)` for polynomial submodules: decidability of whether
`MvPolynomial.polySpanOfList` of a list of rational polynomial tuples contains a positive
polynomial tuple over `ℝ`. -/
theorem computablePred_exists_isPosCoeffTuple_fixed (k n : ℕ)
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          ExistPosOnBox (laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    ComputablePred
      fun G : List (Fin n → MvPolynomial (Fin k) ℚ) ↦
        ∃ f ∈ MvPolynomial.polySpanOfList
          (G.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)),
          MvPolynomial.IsPosCoeffTuple f :=
  (computablePred_exists_isPosLaurentTuple_fixed k n hExistPos).of_eq fun _ ↦
    (exists_isPosCoeffTuple_mem_polySpan_iff_laurentSpan _).symm

/-! ### 2. Unmarked Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

/-- Base case `n = 0`: every `0`-tuple Laurent submodule contains the unique `0`-tuple, which is
vacuously positive, so the membership predicate is unconditionally computable. -/
theorem computablePred_exists_isPosLaurentTuple_zero_rank :
    ComputablePred
      fun x : ℕ × List (List (List (List ℕ × ℚ))) ↦
        ∃ f ∈ laurentSpanRealOfLists x.1 0 x.2, IsPosLaurentTuple f := by
  have htrue : ComputablePred (fun _ : ℕ × List (List (List (List ℕ × ℚ))) ↦ True) :=
    ⟨fun _ ↦ isTrue trivial, Computable.const true⟩
  refine htrue.of_eq fun x ↦ ?_
  simp only [true_iff]
  exact ⟨0, Submodule.zero_mem _, fun i ↦ Fin.elim0 i⟩

private lemma evalLaurent_fin_zero (f : AddMonoidAlgebra ℝ (Fin 0 →₀ ℤ)) :
    evalLaurent Fin.elim0 f = f.coeff 0 := by
  have hsub : ∀ m : Fin 0 →₀ ℤ, m = 0 := fun m ↦ by ext j; exact Fin.elim0 j
  rw [evalLaurent_def, Finsupp.sum]
  by_cases h0 : f.coeff 0 = 0
  · have hsupp : f.coeff.support = ∅ := by
      ext m
      simp [Finsupp.mem_support_iff, hsub m, h0]
    rw [hsupp, Finset.sum_empty, h0]
  · have hsupp : f.coeff.support = {0} := by
      ext m
      simp [Finsupp.mem_support_iff, hsub m, h0]
    simp [hsupp]

/-- Base case `k = 0`: when there are zero indeterminates, existence of a positive Laurent tuple is
equivalent to `ExistPosOnBox` on `[1, 1]⁰`, so decidability follows directly from `hExistPos`
under standard Lean axioms. -/
theorem computablePred_exists_isPosLaurentTuple_zero_vars
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          ExistPosOnBox (laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    ComputablePred
      fun x : ℕ × List (List (List (List ℕ × ℚ))) ↦
        ∃ f ∈ laurentSpanRealOfLists 0 x.1 x.2, IsPosLaurentTuple f := by
  have hmap : Computable
      (fun x : ℕ × List (List (List (List ℕ × ℚ))) ↦
        ((0, x.1), x.2, (1 : ℚ), (1 : ℚ))) :=
    (Primrec.pair
      (Primrec.pair (Primrec.const 0) Primrec.fst)
      (Primrec.pair Primrec.snd
        (Primrec.pair (Primrec.const (1 : ℚ)) (Primrec.const (1 : ℚ))))).to_comp
  refine (computablePred_comp hExistPos hmap).of_eq fun x ↦ ?_
  have h1 : (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 := ⟨zero_lt_one, le_rfl⟩
  simp only [h1, true_and]
  constructor
  · intro hbox
    obtain ⟨f, hfM, hfpos⟩ := hbox Fin.elim0 (fun j ↦ Fin.elim0 j)
    refine ⟨f, hfM, fun i ↦ ?_⟩
    have hcoeff : 0 < (f i).coeff 0 := by
      simpa [evalLaurent_fin_zero] using hfpos i
    refine ⟨fun m ↦ ?_, fun hzero ↦ ?_⟩
    · have hm : m = 0 := by ext j; exact Fin.elim0 j
      rw [hm]
      exact le_of_lt hcoeff
    · rw [hzero, coeff_zero, zero_apply] at hcoeff
      exact lt_irrefl 0 hcoeff
  · intro hex
    exact existPosOnBox_of_exists_isPosLaurentTuple hex (by norm_num : (0 : ℝ) < ((1 : ℚ) : ℝ))

/-- Negative witness (`k = 1, n = 2`): the Laurent submodule generated by the constant pair
`(1, -1)` fails `ExistPosOnBox` on `[1, 2]` and contains no positive Laurent tuple. -/
theorem exists_laurentSpan_no_isPosLaurentTuple :
    ∃ G : List (List (List (List ℕ × ℚ))),
      ¬ ExistPosOnBox (laurentSpanRealOfLists 1 2 G) 1 2 ∧
      ¬ ∃ f ∈ laurentSpanRealOfLists 1 2 G, IsPosLaurentTuple f := by
  let G : List (List (List (List ℕ × ℚ))) := [[ [([], (1 : ℚ))], [([], (-1 : ℚ))] ]]
  have hnotBox : ¬ ExistPosOnBox (laurentSpanRealOfLists 1 2 G) 1 2 := by
    intro hbox
    let a : Fin 1 → ℝ := fun _ ↦ 1
    obtain ⟨f, hfM, hfpos⟩ := hbox a fun _ ↦ ⟨le_rfl, by norm_num⟩
    rw [laurentSpanRealOfLists_def, mem_laurentSpanOfList_iff_exists_sum] at hfM
    obtain ⟨h, rfl⟩ := hfM
    have hsum0 :
        (∑ j : Fin (G.map fun t i ↦
            MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.tupleOfMonomialLists 1 2 t i)).length,
          h j • fun i ↦ MvPolynomial.toLaurentHom
            ((G.map fun t i' ↦ MvPolynomial.map (algebraMap ℚ ℝ)
              (MvPolynomial.tupleOfMonomialLists 1 2 t i')).get j i)) 0 +
        (∑ j : Fin (G.map fun t i ↦
            MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.tupleOfMonomialLists 1 2 t i)).length,
          h j • fun i ↦ MvPolynomial.toLaurentHom
            ((G.map fun t i' ↦ MvPolynomial.map (algebraMap ℚ ℝ)
              (MvPolynomial.tupleOfMonomialLists 1 2 t i')).get j i)) 1 = 0 := by
      simp [G]
    have heval := congrArg (evalLaurent a) hsum0
    rw [evalLaurent_add, evalLaurent_zero] at heval
    have hpos0 := hfpos 0
    have hpos1 := hfpos 1
    linarith
  exact ⟨G, hnotBox,
    fun hpos ↦ hnotBox (existPosOnBox_of_exists_isPosLaurentTuple hpos zero_lt_one)⟩

/-- Positive and sharpness witness (`k = 1, n = 1`): the Laurent submodule generated by `1 + X₀`
contains a positive Laurent tuple, satisfies `ExistPosOnBox` on every positive box `[p, q]`
(`0 < p`), yet fails `ExistPosOnBox` on `[-1, 1]`, showing that positivity `0 < p` is sharp. -/
theorem exists_laurentSpan_isPosLaurentTuple :
    ∃ G : List (List (List (List ℕ × ℚ))),
      (∃ f ∈ laurentSpanRealOfLists 1 1 G, IsPosLaurentTuple f) ∧
      (∀ p q : ℝ, 0 < p → ExistPosOnBox (laurentSpanRealOfLists 1 1 G) p q) ∧
      ¬ ExistPosOnBox (laurentSpanRealOfLists 1 1 G) (-1) 1 := by
  let G : List (List (List (List ℕ × ℚ))) := [[ [([], (1 : ℚ)), ([1], (1 : ℚ))] ]]
  have h0_exp : (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 ↦ (0 : ℕ)) = 0 :=
    Finsupp.ext fun j ↦ by simp
  have h1_exp :
      (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 ↦ (1 : ℕ)) = Finsupp.single (0 : Fin 1) 1 :=
    Finsupp.ext fun j ↦ by fin_cases j; simp
  have hgen :
      MvPolynomial.map (algebraMap ℚ ℝ)
        (MvPolynomial.tupleOfMonomialLists 1 1 [ [([], (1 : ℚ)), ([1], (1 : ℚ))] ] 0) =
        (1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) := by
    simp only [MvPolynomial.tupleOfMonomialLists_apply, MvPolynomial.ofMonomialList_cons,
      MvPolynomial.ofMonomialList_nil, add_zero, map_add, MvPolynomial.map_monomial, map_one,
      List.getD_cons_zero, Fin.val_zero]
    have hget0 : (fun j : Fin 1 ↦ ([] : List ℕ).getD j.val 0) = fun _ ↦ 0 :=
      funext fun j ↦ by fin_cases j; rfl
    have hget1 : (fun j : Fin 1 ↦ ([1] : List ℕ).getD j.val 0) = fun _ ↦ 1 :=
      funext fun j ↦ by fin_cases j; rfl
    rw [hget0, hget1, h0_exp, h1_exp, MvPolynomial.monomial_zero', map_one, MvPolynomial.X]
  have hspan :
      laurentSpanRealOfLists 1 1 G =
        laurentSpanOfList [fun _ : Fin 1 ↦ (1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)] := by
    rw [laurentSpanRealOfLists_def]
    change laurentSpanOfList
      [fun i : Fin 1 ↦ MvPolynomial.map (algebraMap ℚ ℝ)
        (MvPolynomial.tupleOfMonomialLists 1 1 [ [([], (1 : ℚ)), ([1], (1 : ℚ))] ] i)] = _
    congr 2
    funext i
    fin_cases i
    exact hgen
  have hpos_poly : MvPolynomial.IsPosCoeff (1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) := by
    refine ⟨MvPolynomial.isNonnegCoeff_one.add (MvPolynomial.isNonnegCoeff_X 0), fun h0 ↦ ?_⟩
    have hev := congrArg (MvPolynomial.eval fun _ : Fin 1 ↦ (0 : ℝ)) h0
    simp at hev
  have hex : ∃ f ∈ laurentSpanRealOfLists 1 1 G, IsPosLaurentTuple f := by
    rw [hspan]
    refine ⟨fun _ ↦ MvPolynomial.toLaurentHom (1 + MvPolynomial.X 0), ?_,
      fun _ ↦ isPosLaurent_toLaurentHom_iff.mpr hpos_poly⟩
    rw [mem_laurentSpanOfList_iff_exists_sum]
    refine ⟨fun _ ↦ 1, ?_⟩
    funext i
    simp
  have hnotNegBox : ¬ ExistPosOnBox (laurentSpanRealOfLists 1 1 G) (-1) 1 := by
    rw [hspan]
    intro hbox
    let a : Fin 1 → ℝ := fun _ ↦ -1
    have ha_ne : ∀ j : Fin 1, a j ≠ 0 := fun _ ↦ by norm_num [a]
    obtain ⟨f, hfM, hfpos⟩ := hbox a fun _ ↦ ⟨le_rfl, by norm_num⟩
    rw [mem_laurentSpanOfList_iff_exists_sum] at hfM
    obtain ⟨h, rfl⟩ := hfM
    have hval :
        evalLaurent a
          ((∑ j : Fin [fun _ : Fin 1 ↦ (1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)].length,
            h j • fun i ↦ MvPolynomial.toLaurentHom
              (([fun _ : Fin 1 ↦ (1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)].get j) i)) 0) =
          0 := by
      have h1 : evalLaurent a 1 = 1 := by
        rw [← map_one MvPolynomial.toLaurentHom, evalLaurent_toLaurentHom_eq_eval]
        simp
      simp [evalLaurent_mul ha_ne, a, h1]
    have hpos0 := hfpos 0
    linarith
  exact ⟨G, hex, fun p q hp ↦ existPosOnBox_of_exists_isPosLaurentTuple hex hp, hnotNegBox⟩

end AddMonoidAlgebra
