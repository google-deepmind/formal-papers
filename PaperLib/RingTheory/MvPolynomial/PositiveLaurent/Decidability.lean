module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.Patching
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.ShiftComp

import Mathlib.Computability.RE
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import Mathlib.Tactic.Linarith

/-!
# Decidability of Positive Laurent Polynomial Tuple Existence

This module proves the Einsiedler–Mouat–Tuncel decidability theorem
(`PaperLib.computablePred_exists_isPosLaurentTuple`) unconditionally under standard Lean axioms,
given an oracle `hExistPos` for rational positive box positivity `ExistPosOnBox`:

1. **Positive semi-decidability (`rePred_exists_isPosLaurentTuple`)**: existence of a positive
   Laurent tuple in `laurentSpanRealOfLists k n G` is equivalent to existence of a rational
   polynomial linear combination `tupleLinComb k n cs G` with strictly positive coefficients,
   which is computably checkable and projects to an `REPred`.
2. **Negative semi-decidability (`rePred_not_exists_isPosLaurentTuple`)**: non-existence of a
   positive Laurent tuple is witnessed by a finite bottom-up refutation trace `ValidTrace tr`,
   where each trace node is either a box-positivity failure on `[p, q]ᵏ` (`0 < p ≤ q`) or a
   `GL_k(ℤ)` + Rabinowitsch saturation + Gröbner-fan + affine Motzkin certificate reducing to
   strictly earlier trace entries in `k - 1` variables.
3. **Decidability (`computablePred_exists_isPosLaurentTuple`)**: combining the two `REPred`s via
   `ComputablePred.computable_iff_re_compl_re'` yields a `ComputablePred` for
   `∃ f ∈ laurentSpanRealOfLists x.1.1 x.1.2 x.2, IsPosLaurentTuple f`.

## References

* M. Einsiedler, R. Mouat, and S. Tuncel, *When Does a Submodule of
  $(\mathbb{R}[x_1, \dots, x_k])^n$ Contain a Positive Element?*, Monatshefte für Mathematik 140
  (2003), no. 4, 267–283, Lemma 5.3 & Procedure 6.3.
* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonomialOrder Matrix

namespace PaperLib

/-! ### 1. Positive Semi-Decidability (`REPred`) -/

section PositiveRE

/-- Computable witness predicate asserting that the rational polynomial linear combination
`tupleLinComb x.1.1 x.1.2 cs x.2` has positive coefficients in every coordinate. -/
def posWitnessP (x : (ℕ × ℕ) × List RatTuple) (cs : List RatPoly) : Prop :=
  isPosCoeffTupleP x.1.1 x.1.2 (tupleLinComb x.1.1 x.1.2 cs x.2)

theorem computablePred_posWitnessP :
    ComputablePred fun p : ((ℕ × ℕ) × List RatTuple) × List RatPoly ↦
      posWitnessP p.1 p.2 :=
  (computablePred_comp_of_eq computablePred_isPosCoeffTupleP
    (Computable.pair (Computable.fst.comp Computable.fst)
      (computable_comp_of_eq computable_tupleLinComb
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair Computable.snd (Computable.snd.comp Computable.fst)))))).of_eq
    fun _ ↦ Iff.rfl

theorem exists_posWitnessP_iff (x : (ℕ × ℕ) × List RatTuple) :
    (∃ cs : List RatPoly, posWitnessP x cs) ↔
      ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2,
        AddMonoidAlgebra.IsPosLaurentTuple f := by
  rcases x with ⟨⟨k, n⟩, G⟩
  rw [←
    AddMonoidAlgebra.exists_isPosCoeffTuple_mem_polySpanRealOfLists_iff_laurentSpanRealOfLists]
  rw [MvPolynomial.polySpanRealOfLists_def,
    show (G.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ)
        (MvPolynomial.tupleOfMonomialLists k n g i)) =
      (G.map (MvPolynomial.tupleOfMonomialLists k n)).map
        (fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)) by
      rw [List.map_map]; rfl]
  rw [MvPolynomial.exists_rat_isPosCoeffTuple_mem_span_iff]
  let G_rat := G.map (MvPolynomial.tupleOfMonomialLists k n)
  constructor
  · rintro ⟨cs, hcs⟩
    rw [posWitnessP, isPosCoeffTupleP_iff, tupleOfMonomialLists_tupleLinComb] at hcs
    refine ⟨_, ?_, hcs⟩
    rw [MvPolynomial.mem_polySpanOfList_iff_exists_sum]
    have hlen : G_rat.length = G.length := List.length_map _
    refine ⟨fun j ↦ MvPolynomial.ofMonomialList k (cs.getD j.val []), ?_⟩
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
    simp [G_rat]
  · rintro ⟨f, hf_mem, hf_pos⟩
    rw [MvPolynomial.mem_polySpanOfList_iff_exists_sum] at hf_mem
    obtain ⟨h, rfl⟩ := hf_mem
    have hlen : G_rat.length = G.length := List.length_map _
    let cs : List RatPoly :=
      (List.range G.length).map fun j ↦
        if hj : j < G_rat.length then MvPolynomial.toMonomialList k (h ⟨j, hj⟩) else []
    refine ⟨cs, ?_⟩
    rw [posWitnessP, isPosCoeffTupleP_iff, tupleOfMonomialLists_tupleLinComb]
    have hsum_eq :
        ∑ j : Fin G.length, MvPolynomial.ofMonomialList k (cs.getD j.val []) •
            MvPolynomial.tupleOfMonomialLists k n (G.get j) =
          ∑ j : Fin G_rat.length, h j • G_rat.get j := by
      refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
      have hjG : j.val < G_rat.length := hlen.symm ▸ j.isLt
      have hget : cs.getD j.val [] = MvPolynomial.toMonomialList k (h ⟨j.val, hjG⟩) := by
        simp [cs, List.getD_eq_getElem?_getD, j.isLt, hjG]
      rw [hget, MvPolynomial.ofMonomialList_toMonomialList]
      simp [G_rat]
      rfl
    rw [hsum_eq]
    exact hf_pos

theorem rePred_exists_isPosLaurentTuple :
    REPred fun x : (ℕ × ℕ) × List RatTuple ↦
      ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2,
        AddMonoidAlgebra.IsPosLaurentTuple f := by
  have hre : REPred fun x : (ℕ × ℕ) × List RatTuple ↦
      ∃ cs : List RatPoly, posWitnessP x cs :=
    PaperLib.REPred.exists_primcodable computablePred_posWitnessP.to_re
  exact hre.of_eq fun x ↦ exists_posWitnessP_iff x

end PositiveRE

/-! ### 2. Bottom-Up Refutation Traces and Computability -/

section RefutationTrace

/-- Boxed wrapper for `E0Step` keeping `Primcodable` instance synthesis shallow. -/
@[ext]
structure E0StepBox where
  /-- Underlying `e₀`-direction step certificate. -/
  val : E0Step

/-- Equivalence between `E0StepBox` and its underlying `E0Step` tuple. -/
def e0StepEquiv : E0StepBox ≃ E0Step :=
  ⟨E0StepBox.val, E0StepBox.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Primcodable E0StepBox :=
  Primcodable.ofEquiv E0Step e0StepEquiv

/-- Bottom-up refutation trace entry using `E0StepBox` for shallow `Primcodable` synthesis. -/
abbrev RefuteEntry := ((ℕ × ℕ) × List RatTuple) × Sum (ℚ × ℚ) E0StepBox

/-- Bundled argument type for `computablePred_validE0EntryP`. -/
abbrev E0Arg := (List RefuteEntry × ℕ) × ((ℕ × ℕ) × List RatTuple) × E0StepBox

private theorem computable_e0StepBox_val : Computable E0StepBox.val :=
  Primrec.of_equiv.to_comp

private theorem computable_e0Step_A : Computable fun s : E0StepBox ↦ s.val.1 :=
  Computable.fst.comp computable_e0StepBox_val

private theorem computable_e0Step_Binv : Computable fun s : E0StepBox ↦ s.val.2.1 :=
  Computable.fst.comp (Computable.snd.comp computable_e0StepBox_val)

private theorem computable_e0Step_D : Computable fun s : E0StepBox ↦ s.val.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp computable_e0StepBox_val))

private theorem computable_e0Step_gbSat : Computable fun s : E0StepBox ↦ s.val.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp computable_e0StepBox_val)))

private theorem computable_e0Step_sSat : Computable fun s : E0StepBox ↦ s.val.2.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp computable_e0StepBox_val))))

private theorem computable_e0Step_fan : Computable fun s : E0StepBox ↦ s.val.2.2.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp computable_e0StepBox_val)))))

private theorem computable_e0Step_H : Computable fun s : E0StepBox ↦ s.val.2.2.2.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp computable_e0StepBox_val))))))

private theorem computable_e0Step_choices : Computable fun s : E0StepBox ↦ s.val.2.2.2.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp computable_e0StepBox_val))))))

private theorem computablePred_sumCasesOn {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Sum β γ} {P : α × β → Prop} {Q : α × γ → Prop}
    (hf : Computable f) (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred fun a ↦ Sum.casesOn (f a) (fun b ↦ P (a, b)) (fun c ↦ Q (a, c)) := by
  obtain ⟨decP, hcP⟩ := hP
  obtain ⟨decQ, hcQ⟩ := hQ
  refine ⟨fun a ↦ by
    dsimp only
    cases f a with
    | inl b => exact decP (a, b)
    | inr c => exact decQ (a, c), ?_⟩
  exact (Computable.sumCasesOn hf hcP.to₂ hcQ.to₂).of_eq fun a ↦ by
    cases h : f a <;> simp [h]

/-- Computable verifier for a single `e₀`-direction reduction node at trace position `idx`. -/
def validE0EntryP (tr : List RefuteEntry) (idx k n : ℕ) (G : List RatTuple) (step : E0Step) :
    Prop :=
  0 < k ∧
  let k' := k - 1
  let A := step.1
  let B_inv := step.2.1
  let D := step.2.2.1
  let gb_sat := step.2.2.2.1
  let S_sat := step.2.2.2.2.1
  let fan := step.2.2.2.2.2.1
  let H := step.2.2.2.2.2.2.1
  let choices := step.2.2.2.2.2.2.2
  let G' := shiftGenList k A D G
  isGLPairP k A B_inv ∧
  validShiftP k A D G ∧
  isGBCertP (k' + 1 + n + 1) [] (e0SatElimGensList k' n G') gb_sat ∧
  (∀ p ∈ S_sat, ∃ g ∈ gb_sat.1,
    polyEqP (k' + 1 + n + 1) (polyRenameSucc (k' + 1 + n) p) g) ∧
  (∀ g ∈ gb_sat.1,
    (∀ t ∈ g, evalCoeff (k' + 1 + n + 1) g t.1 ≠ 0 → t.1.getD 0 0 = 0) →
    ∃ p ∈ S_sat, polyEqP (k' + 1 + n + 1) (polyRenameSucc (k' + 1 + n) p) g) ∧
  (∀ cell ∈ fan,
    isGBCertP (k' + 1 + n) cell.1 S_sat cell.2 ∧
    ∀ b ∈ cell.2.1, ∀ t₁ ∈ b, evalCoeff (k' + 1 + n) b t₁.1 ≠ 0 →
      ∀ t₂ ∈ b, evalCoeff (k' + 1 + n) b t₂.1 ≠ 0 →
        expZDeg k' n t₁.1 = expZDeg k' n t₂.1) ∧
  ∀ code < 3 ^ H.length,
    Sum.casesOn (choices.getD code (Sum.inr (0, 0)))
      (fun mw ↦ isAffineMotzkinP n H code mw)
      (fun c ↦
        c.1 < fan.length ∧ c.2 < idx ∧
        let cell := fan.getD c.1 ([], ([], [], [], []))
        let W := cell.1
        let B := cell.2.1
        (∀ b ∈ B, ∀ t ∈ b, evalCoeff (k' + 1 + n) b t.1 ≠ 0 →
          normExp (k' + 1 + n) t.1 ≠ normExp (k' + 1 + n) (polyDegList (k' + 1 + n) W b) →
          ∃ j < H.length,
            hyperplaneEqP n (H.getD j ([], 0))
              (expDiffHyperplane k' n (polyDegList (k' + 1 + n) W b) t.1) ∧
            signCode code j ≠ 2) ∧
        (tr.getD c.2 (((0, 0), []), Sum.inl (0, 0))).1 =
          ((k', n), cellSubGensList k' n H code W B))

/-- Bottom-up refutation trace predicate: every entry `idx < tr.length` is either a rational
positive box where `ExistPosOnBox` fails, or a valid `e₀`-reduction referencing strictly earlier
entries in `tr`. -/
def ValidTrace (tr : List RefuteEntry) : Prop :=
  ∀ idx < tr.length,
    Sum.casesOn (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).2
      (fun pq ↦
        0 < pq.1 ∧ pq.1 ≤ pq.2 ∧
        ¬ AddMonoidAlgebra.ExistPosOnBox
            (AddMonoidAlgebra.laurentSpanRealOfLists
              (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1.1.1
              (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1.1.2
              (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1.2)
            (pq.1 : ℝ) (pq.2 : ℝ))
      (fun step ↦
        validE0EntryP tr idx
          (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1.1.1
          (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1.1.2
          (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1.2 step.val)

private theorem computable_e0Arg_K : Computable fun p : E0Arg ↦ p.2.1.1.1 :=
  Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))

private theorem computable_e0Arg_N : Computable fun p : E0Arg ↦ p.2.1.1.2 :=
  Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))

private theorem computable_e0Arg_Box : Computable fun p : E0Arg ↦ p.2.2 :=
  Computable.snd.comp Computable.snd

private theorem computable_e0Arg_K' : Computable fun p : E0Arg ↦ p.2.1.1.1 - 1 :=
  computable_nat_sub computable_e0Arg_K (Computable.const 1)

private theorem computable_e0Arg_M : Computable fun p : E0Arg ↦ p.2.1.1.1 - 1 + 1 + p.2.1.1.2 :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp computable_e0Arg_K' (Computable.const 1)) computable_e0Arg_N

private theorem computablePred_validE0EntryP_part1 :
    ComputablePred fun p : E0Arg ↦
      0 < p.2.1.1.1 ∧
      isGLPairP p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.1 ∧
      validShiftP p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.2.1 p.2.1.2 ∧
      isGBCertP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1) []
        (e0SatElimGensList (p.2.1.1.1 - 1) p.2.1.1.2
          (shiftGenList p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.2.1 p.2.1.2))
        p.2.2.val.2.2.2.1 ∧
      (∀ q ∈ p.2.2.val.2.2.2.2.1, ∃ g ∈ p.2.2.val.2.2.2.1.1,
        polyEqP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1)
          (polyRenameSucc (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) q) g) ∧
      (∀ g ∈ p.2.2.val.2.2.2.1.1,
        (∀ t ∈ g, evalCoeff (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1) g t.1 ≠ 0 →
          t.1.getD 0 0 = 0) →
        ∃ q ∈ p.2.2.val.2.2.2.2.1,
          polyEqP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1)
            (polyRenameSucc (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) q) g) := by
  have hcK := computable_e0Arg_K
  have hcN := computable_e0Arg_N
  have hcG : Computable fun p : E0Arg ↦ p.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hcBox := computable_e0Arg_Box
  have hcK' := computable_e0Arg_K'
  have hcM := computable_e0Arg_M
  have hcM1 : Computable fun p : E0Arg ↦ p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1 :=
    Primrec.nat_add.to_comp.comp hcM (Computable.const 1)
  have hcA : Computable fun p : E0Arg ↦ p.2.2.val.1 := computable_e0Step_A.comp hcBox
  have hcBinv : Computable fun p : E0Arg ↦ p.2.2.val.2.1 := computable_e0Step_Binv.comp hcBox
  have hcD : Computable fun p : E0Arg ↦ p.2.2.val.2.2.1 := computable_e0Step_D.comp hcBox
  have hcGBsat : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.1 :=
    computable_e0Step_gbSat.comp hcBox
  have hcSsat : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.2.1 :=
    computable_e0Step_sSat.comp hcBox
  have hcG' : Computable fun p : E0Arg ↦
      shiftGenList p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.2.1 p.2.1.2 :=
    computable_comp_of_eq computable_shiftGenList
      (Computable.pair (Computable.pair hcK (Computable.pair hcA hcD)) hcG)
  have h1 : ComputablePred fun p : E0Arg ↦ 0 < p.2.1.1.1 :=
    computablePred_nat_lt (Computable.const 0) hcK
  have h2 : ComputablePred fun p : E0Arg ↦ isGLPairP p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.1 :=
    computablePred_comp_of_eq computablePred_isGLPairP
      (Computable.pair hcK (Computable.pair hcA hcBinv))
  have h3 : ComputablePred fun p : E0Arg ↦
      validShiftP p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.2.1 p.2.1.2 :=
    computablePred_comp_of_eq computablePred_validShiftP
      (Computable.pair (Computable.pair hcK (Computable.pair hcA hcD)) hcG)
  have h4 : ComputablePred fun p : E0Arg ↦
      isGBCertP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1) []
        (e0SatElimGensList (p.2.1.1.1 - 1) p.2.1.1.2
          (shiftGenList p.2.1.1.1 p.2.2.val.1 p.2.2.val.2.2.1 p.2.1.2))
        p.2.2.val.2.2.2.1 :=
    computablePred_comp_of_eq computablePred_isGBCertP
      (Computable.pair
        (Computable.pair (Computable.pair hcM1 (Computable.const []))
          (computable_comp_of_eq computable_e0SatElimGensList
            (Computable.pair (Computable.pair hcK' hcN) hcG')))
        hcGBsat)
  have h5 : ComputablePred fun p : E0Arg ↦
      ∀ q ∈ p.2.2.val.2.2.2.2.1, ∃ g ∈ p.2.2.val.2.2.2.1.1,
        polyEqP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1)
          (polyRenameSucc (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) q) g := by
    have hinner : ComputablePred fun r : (E0Arg × RatPoly) × RatPoly ↦
        polyEqP (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2 + 1)
          (polyRenameSucc (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) r.1.2) r.2 :=
      computablePred_comp_of_eq computablePred_polyEqP
        (Computable.pair (hcM1.comp (Computable.fst.comp Computable.fst))
          (Computable.pair
            (computable_comp_of_eq computable_polyRenameSucc
              (Computable.pair (hcM.comp (Computable.fst.comp Computable.fst))
                (Computable.snd.comp Computable.fst)))
            Computable.snd))
    exact ComputablePred.forall_mem_list hcSsat
      (ComputablePred.exists_mem_list ((Computable.fst.comp hcGBsat).comp Computable.fst) hinner)
  have h6 : ComputablePred fun p : E0Arg ↦
      ∀ g ∈ p.2.2.val.2.2.2.1.1,
        (∀ t ∈ g, evalCoeff (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1) g t.1 ≠ 0 →
          t.1.getD 0 0 = 0) →
        ∃ q ∈ p.2.2.val.2.2.2.2.1,
          polyEqP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2 + 1)
            (polyRenameSucc (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) q) g := by
    have hcond : ComputablePred fun q : E0Arg × RatPoly ↦
        ∀ t ∈ q.2, evalCoeff (q.1.2.1.1.1 - 1 + 1 + q.1.2.1.1.2 + 1) q.2 t.1 ≠ 0 →
          t.1.getD 0 0 = 0 := by
      have hev : Computable fun r : (E0Arg × RatPoly) × (List ℕ × ℚ) ↦
          evalCoeff (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2 + 1) r.1.2 r.2.1 :=
        computable_comp_of_eq computable_evalCoeff
          (Computable.pair (hcM1.comp (Computable.fst.comp Computable.fst))
            (Computable.pair (Computable.snd.comp Computable.fst)
              (Computable.fst.comp Computable.snd)))
      exact ComputablePred.forall_mem_list Computable.snd
        (computablePred_imp
          (Computable.computablePred_eq hev (Computable.const (0 : ℚ))).not
          (Computable.computablePred_eq
            (computable_list_getD (Computable.fst.comp Computable.snd) (Computable.const 0)
              (Computable.const 0))
            (Computable.const 0)))
    have hex : ComputablePred fun q : E0Arg × RatPoly ↦
        ∃ s ∈ q.1.2.2.val.2.2.2.2.1,
          polyEqP (q.1.2.1.1.1 - 1 + 1 + q.1.2.1.1.2 + 1)
            (polyRenameSucc (q.1.2.1.1.1 - 1 + 1 + q.1.2.1.1.2) s) q.2 := by
      have hinner : ComputablePred fun r : (E0Arg × RatPoly) × RatPoly ↦
          polyEqP (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2 + 1)
            (polyRenameSucc (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) r.2) r.1.2 :=
        computablePred_comp_of_eq computablePred_polyEqP
          (Computable.pair (hcM1.comp (Computable.fst.comp Computable.fst))
            (Computable.pair
              (computable_comp_of_eq computable_polyRenameSucc
                (Computable.pair (hcM.comp (Computable.fst.comp Computable.fst)) Computable.snd))
              (Computable.snd.comp Computable.fst)))
      exact ComputablePred.exists_mem_list (hcSsat.comp Computable.fst) hinner
    exact ComputablePred.forall_mem_list (Computable.fst.comp hcGBsat)
      (computablePred_imp hcond hex)
  exact computablePred_and h1 (computablePred_and h2 (computablePred_and h3
    (computablePred_and h4 (computablePred_and h5 h6))))

private theorem computablePred_validE0EntryP_part2 :
    ComputablePred fun p : E0Arg ↦
      ∀ cell ∈ p.2.2.val.2.2.2.2.2.1,
        isGBCertP (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) cell.1 p.2.2.val.2.2.2.2.1 cell.2 ∧
        ∀ b ∈ cell.2.1,
          ∀ t₁ ∈ b, evalCoeff (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) b t₁.1 ≠ 0 →
            ∀ t₂ ∈ b, evalCoeff (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) b t₂.1 ≠ 0 →
              expZDeg (p.2.1.1.1 - 1) p.2.1.1.2 t₁.1 =
                expZDeg (p.2.1.1.1 - 1) p.2.1.1.2 t₂.1 := by
  have hcN := computable_e0Arg_N
  have hcBox := computable_e0Arg_Box
  have hcK' := computable_e0Arg_K'
  have hcM := computable_e0Arg_M
  have hcSsat : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.2.1 :=
    computable_e0Step_sSat.comp hcBox
  have hcFan : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.2.2.1 :=
    computable_e0Step_fan.comp hcBox
  have h7a : ComputablePred fun q : E0Arg × FanCell ↦
      isGBCertP (q.1.2.1.1.1 - 1 + 1 + q.1.2.1.1.2) q.2.1 q.1.2.2.val.2.2.2.2.1 q.2.2 :=
    computablePred_comp_of_eq computablePred_isGBCertP
      (Computable.pair
        (Computable.pair
          (Computable.pair (hcM.comp Computable.fst) (Computable.fst.comp Computable.snd))
          (hcSsat.comp Computable.fst))
        (Computable.snd.comp Computable.snd))
  have h7b : ComputablePred fun q : E0Arg × FanCell ↦
      ∀ b ∈ q.2.2.1,
        ∀ t₁ ∈ b, evalCoeff (q.1.2.1.1.1 - 1 + 1 + q.1.2.1.1.2) b t₁.1 ≠ 0 →
          ∀ t₂ ∈ b, evalCoeff (q.1.2.1.1.1 - 1 + 1 + q.1.2.1.1.2) b t₂.1 ≠ 0 →
            expZDeg (q.1.2.1.1.1 - 1) q.1.2.1.1.2 t₁.1 =
              expZDeg (q.1.2.1.1.1 - 1) q.1.2.1.1.2 t₂.1 := by
    have h7b_inner : ComputablePred
        fun r : ((E0Arg × FanCell) × RatPoly) × (List ℕ × ℚ) ↦
          evalCoeff (r.1.1.1.2.1.1.1 - 1 + 1 + r.1.1.1.2.1.1.2) r.1.2 r.2.1 ≠ 0 →
          ∀ t₂ ∈ r.1.2,
            evalCoeff (r.1.1.1.2.1.1.1 - 1 + 1 + r.1.1.1.2.1.1.2) r.1.2 t₂.1 ≠ 0 →
              expZDeg (r.1.1.1.2.1.1.1 - 1) r.1.1.1.2.1.1.2 r.2.1 =
                expZDeg (r.1.1.1.2.1.1.1 - 1) r.1.1.1.2.1.1.2 t₂.1 := by
      let α := ((E0Arg × FanCell) × RatPoly) × (List ℕ × ℚ)
      have hcA1 : Computable fun r : α ↦ r.1.1.1 :=
        Computable.fst.comp (Computable.fst.comp Computable.fst)
      have hcB : Computable fun r : α ↦ r.1.2 := Computable.snd.comp Computable.fst
      have hev1 : Computable fun r : α ↦
          evalCoeff (r.1.1.1.2.1.1.1 - 1 + 1 + r.1.1.1.2.1.1.2) r.1.2 r.2.1 :=
        computable_comp_of_eq computable_evalCoeff
          (Computable.pair (hcM.comp hcA1)
            (Computable.pair hcB (Computable.fst.comp Computable.snd)))
      have hinner2 : ComputablePred fun s : α × (List ℕ × ℚ) ↦
          evalCoeff (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2) s.1.1.2 s.2.1 ≠ 0 →
            expZDeg (s.1.1.1.1.2.1.1.1 - 1) s.1.1.1.1.2.1.1.2 s.1.2.1 =
              expZDeg (s.1.1.1.1.2.1.1.1 - 1) s.1.1.1.1.2.1.1.2 s.2.1 := by
        have hcS0 : Computable fun s : α × (List ℕ × ℚ) ↦ s.1.1.1.1 :=
          hcA1.comp Computable.fst
        have hev2 : Computable fun s : α × (List ℕ × ℚ) ↦
            evalCoeff (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2) s.1.1.2 s.2.1 :=
          computable_comp_of_eq computable_evalCoeff
            (Computable.pair (hcM.comp hcS0)
              (Computable.pair (hcB.comp Computable.fst) (Computable.fst.comp Computable.snd)))
        have hz1 : Computable fun s : α × (List ℕ × ℚ) ↦
            expZDeg (s.1.1.1.1.2.1.1.1 - 1) s.1.1.1.1.2.1.1.2 s.1.2.1 :=
          computable_comp_of_eq computable_expZDeg
            (Computable.pair (Computable.pair (hcK'.comp hcS0) (hcN.comp hcS0))
              (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        have hz2 : Computable fun s : α × (List ℕ × ℚ) ↦
            expZDeg (s.1.1.1.1.2.1.1.1 - 1) s.1.1.1.1.2.1.1.2 s.2.1 :=
          computable_comp_of_eq computable_expZDeg
            (Computable.pair (Computable.pair (hcK'.comp hcS0) (hcN.comp hcS0))
              (Computable.fst.comp Computable.snd))
        exact computablePred_imp
          (Computable.computablePred_eq hev2 (Computable.const (0 : ℚ))).not
          (Computable.computablePred_eq hz1 hz2)
      exact computablePred_imp
        (Computable.computablePred_eq hev1 (Computable.const (0 : ℚ))).not
        (ComputablePred.forall_mem_list hcB hinner2)
    exact ComputablePred.forall_mem_list
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (ComputablePred.forall_mem_list Computable.snd h7b_inner)
  exact ComputablePred.forall_mem_list hcFan (computablePred_and h7a h7b)

private theorem computablePred_validE0EntryP_part3 :
    ComputablePred fun p : E0Arg ↦
      ∀ code < 3 ^ p.2.2.val.2.2.2.2.2.2.1.length,
        Sum.casesOn (p.2.2.val.2.2.2.2.2.2.2.getD code (Sum.inr (0, 0)))
          (fun mw ↦ isAffineMotzkinP p.2.1.1.2 p.2.2.val.2.2.2.2.2.2.1 code mw)
          (fun c ↦
            c.1 < p.2.2.val.2.2.2.2.2.1.length ∧ c.2 < p.1.2 ∧
            let cell := p.2.2.val.2.2.2.2.2.1.getD c.1 ([], ([], [], [], []))
            let W := cell.1
            let B := cell.2.1
            (∀ b ∈ B, ∀ t ∈ b, evalCoeff (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) b t.1 ≠ 0 →
              normExp (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) t.1 ≠
                normExp (p.2.1.1.1 - 1 + 1 + p.2.1.1.2)
                  (polyDegList (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) W b) →
              ∃ j < p.2.2.val.2.2.2.2.2.2.1.length,
                hyperplaneEqP p.2.1.1.2 (p.2.2.val.2.2.2.2.2.2.1.getD j ([], 0))
                  (expDiffHyperplane (p.2.1.1.1 - 1) p.2.1.1.2
                    (polyDegList (p.2.1.1.1 - 1 + 1 + p.2.1.1.2) W b) t.1) ∧
                signCode code j ≠ 2) ∧
            (p.1.1.getD c.2 (((0, 0), []), Sum.inl (0, 0))).1 =
              ((p.2.1.1.1 - 1, p.2.1.1.2),
                cellSubGensList (p.2.1.1.1 - 1) p.2.1.1.2
                  p.2.2.val.2.2.2.2.2.2.1 code W B)) := by
  have hcTr : Computable fun p : E0Arg ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hcIdx : Computable fun p : E0Arg ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hcN := computable_e0Arg_N
  have hcBox := computable_e0Arg_Box
  have hcK' := computable_e0Arg_K'
  have hcM := computable_e0Arg_M
  have hcFan : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.2.2.1 :=
    computable_e0Step_fan.comp hcBox
  have hcH : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.2.2.2.1 := computable_e0Step_H.comp hcBox
  have hcChoices : Computable fun p : E0Arg ↦ p.2.2.val.2.2.2.2.2.2.2 :=
    computable_e0Step_choices.comp hcBox
  have hpow3 : Computable fun p : E0Arg ↦ 3 ^ p.2.2.val.2.2.2.2.2.2.1.length :=
    computable_pow3.comp (computable_list_length hcH)
  have hchoice : Computable fun q : E0Arg × ℕ ↦
      q.1.2.2.val.2.2.2.2.2.2.2.getD q.2 (Sum.inr (0, 0)) :=
    computable_list_getD (hcChoices.comp Computable.fst) Computable.snd
      (Computable.const (Sum.inr (0, 0)))
  have hLeft : ComputablePred fun r : (E0Arg × ℕ) × MotzkinWitness ↦
      isAffineMotzkinP r.1.1.2.1.1.2 r.1.1.2.2.val.2.2.2.2.2.2.1 r.1.2 r.2 :=
    computablePred_comp_of_eq computablePred_isAffineMotzkinP
      (Computable.pair
        (Computable.pair
          (Computable.pair (hcN.comp (Computable.fst.comp Computable.fst))
            (hcH.comp (Computable.fst.comp Computable.fst)))
          (Computable.snd.comp Computable.fst))
        Computable.snd)
  have hRight : ComputablePred fun r : (E0Arg × ℕ) × (ℕ × ℕ) ↦
      r.2.1 < r.1.1.2.2.val.2.2.2.2.2.1.length ∧ r.2.2 < r.1.1.1.2 ∧
      let cell := r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))
      let W := cell.1
      let B := cell.2.1
      (∀ b ∈ B, ∀ t ∈ b, evalCoeff (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) b t.1 ≠ 0 →
        normExp (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) t.1 ≠
          normExp (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2)
            (polyDegList (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) W b) →
        ∃ j < r.1.1.2.2.val.2.2.2.2.2.2.1.length,
          hyperplaneEqP r.1.1.2.1.1.2 (r.1.1.2.2.val.2.2.2.2.2.2.1.getD j ([], 0))
            (expDiffHyperplane (r.1.1.2.1.1.1 - 1) r.1.1.2.1.1.2
              (polyDegList (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) W b) t.1) ∧
          signCode r.1.2 j ≠ 2) ∧
      (r.1.1.1.1.getD r.2.2 (((0, 0), []), Sum.inl (0, 0))).1 =
        ((r.1.1.2.1.1.1 - 1, r.1.1.2.1.1.2),
          cellSubGensList (r.1.1.2.1.1.1 - 1) r.1.1.2.1.1.2
            r.1.1.2.2.val.2.2.2.2.2.2.1 r.1.2 W B) := by
    let β := (E0Arg × ℕ) × (ℕ × ℕ)
    have hcP : Computable fun r : β ↦ r.1.1 := Computable.fst.comp Computable.fst
    have hcCode : Computable fun r : β ↦ r.1.2 := Computable.snd.comp Computable.fst
    have hcEll : Computable fun r : β ↦ r.2.1 := Computable.fst.comp Computable.snd
    have hcSub : Computable fun r : β ↦ r.2.2 := Computable.snd.comp Computable.snd
    have hcCell : Computable fun r : β ↦
        r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], [])) :=
      computable_list_getD (hcFan.comp hcP) hcEll (Computable.const ([], ([], [], [], [])))
    have hcW : Computable fun r : β ↦
        (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).1 :=
      Computable.fst.comp hcCell
    have hcB : Computable fun r : β ↦
        (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).2.1 :=
      Computable.fst.comp (Computable.snd.comp hcCell)
    have hRa : ComputablePred fun r : β ↦ r.2.1 < r.1.1.2.2.val.2.2.2.2.2.1.length :=
      computablePred_nat_lt hcEll (computable_list_length (hcFan.comp hcP))
    have hRb : ComputablePred fun r : β ↦ r.2.2 < r.1.1.1.2 :=
      computablePred_nat_lt hcSub (hcIdx.comp hcP)
    have hRc : ComputablePred fun r : β ↦
        ∀ b ∈ (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).2.1,
          ∀ t ∈ b, evalCoeff (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) b t.1 ≠ 0 →
            normExp (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2) t.1 ≠
              normExp (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2)
                (polyDegList (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2)
                  (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).1 b) →
            ∃ j < r.1.1.2.2.val.2.2.2.2.2.2.1.length,
              hyperplaneEqP r.1.1.2.1.1.2 (r.1.1.2.2.val.2.2.2.2.2.2.1.getD j ([], 0))
                (expDiffHyperplane (r.1.1.2.1.1.1 - 1) r.1.1.2.1.1.2
                  (polyDegList (r.1.1.2.1.1.1 - 1 + 1 + r.1.1.2.1.1.2)
                    (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).1 b) t.1) ∧
              signCode r.1.2 j ≠ 2 := by
      let γ := (β × RatPoly) × (List ℕ × ℚ)
      have hcG0 : Computable fun s : γ ↦ s.1.1 := Computable.fst.comp Computable.fst
      have hcGb : Computable fun s : γ ↦ s.1.2 := Computable.snd.comp Computable.fst
      have hcGt : Computable fun s : γ ↦ s.2.1 := Computable.fst.comp Computable.snd
      have hcGdeg : Computable fun s : γ ↦
          polyDegList (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2)
            (s.1.1.1.1.2.2.val.2.2.2.2.2.1.getD s.1.1.2.1 ([], ([], [], [], []))).1 s.1.2 :=
        computable_comp_of_eq computable_polyDegList
          (Computable.pair (Computable.pair (hcM.comp (hcP.comp hcG0)) (hcW.comp hcG0)) hcGb)
      have hcGev : Computable fun s : γ ↦
          evalCoeff (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2) s.1.2 s.2.1 :=
        computable_comp_of_eq computable_evalCoeff
          (Computable.pair (hcM.comp (hcP.comp hcG0)) (Computable.pair hcGb hcGt))
      have hcGne : ComputablePred fun s : γ ↦
          normExp (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2) s.2.1 ≠
            normExp (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2)
              (polyDegList (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2)
                (s.1.1.1.1.2.2.val.2.2.2.2.2.1.getD s.1.1.2.1 ([], ([], [], [], []))).1 s.1.2) :=
        (Computable.computablePred_eq
          (computable_comp_of_eq computable_normExp
            (Computable.pair (hcM.comp (hcP.comp hcG0)) hcGt))
          (computable_comp_of_eq computable_normExp
            (Computable.pair (hcM.comp (hcP.comp hcG0)) hcGdeg))).not
      have hcGj : ComputablePred fun u : γ × ℕ ↦
          hyperplaneEqP u.1.1.1.1.1.2.1.1.2
            (u.1.1.1.1.1.2.2.val.2.2.2.2.2.2.1.getD u.2 ([], 0))
            (expDiffHyperplane (u.1.1.1.1.1.2.1.1.1 - 1) u.1.1.1.1.1.2.1.1.2
              (polyDegList (u.1.1.1.1.1.2.1.1.1 - 1 + 1 + u.1.1.1.1.1.2.1.1.2)
                (u.1.1.1.1.1.2.2.val.2.2.2.2.2.1.getD u.1.1.1.2.1 ([], ([], [], [], []))).1
                u.1.1.2) u.1.2.1) ∧
          signCode u.1.1.1.1.2 u.2 ≠ 2 := by
        have hcU0 : Computable fun u : γ × ℕ ↦ u.1.1.1.1.1 :=
          hcP.comp (hcG0.comp Computable.fst)
        have hhyp : ComputablePred fun u : γ × ℕ ↦
            hyperplaneEqP u.1.1.1.1.1.2.1.1.2
              (u.1.1.1.1.1.2.2.val.2.2.2.2.2.2.1.getD u.2 ([], 0))
              (expDiffHyperplane (u.1.1.1.1.1.2.1.1.1 - 1) u.1.1.1.1.1.2.1.1.2
                (polyDegList (u.1.1.1.1.1.2.1.1.1 - 1 + 1 + u.1.1.1.1.1.2.1.1.2)
                  (u.1.1.1.1.1.2.2.val.2.2.2.2.2.1.getD u.1.1.1.2.1 ([], ([], [], [], []))).1
                  u.1.1.2) u.1.2.1) :=
          computablePred_comp_of_eq computablePred_hyperplaneEqP
            (Computable.pair (hcN.comp hcU0)
              (Computable.pair
                (computable_list_getD (hcH.comp hcU0) Computable.snd (Computable.const ([], 0)))
                (computable_comp_of_eq computable_expDiffHyperplane
                  (Computable.pair (Computable.pair (hcK'.comp hcU0) (hcN.comp hcU0))
                    (Computable.pair (hcGdeg.comp Computable.fst)
                      (hcGt.comp Computable.fst))))))
        have hsig : ComputablePred fun u : γ × ℕ ↦ signCode u.1.1.1.1.2 u.2 ≠ 2 :=
          (Computable.computablePred_eq
            (computable_comp_of_eq computable_signCode
              (Computable.pair (hcCode.comp (hcG0.comp Computable.fst)) Computable.snd))
            (Computable.const 2)).not
        exact computablePred_and hhyp hsig
      have hcExJ : ComputablePred fun s : γ ↦
          ∃ j < s.1.1.1.1.2.2.val.2.2.2.2.2.2.1.length,
            hyperplaneEqP s.1.1.1.1.2.1.1.2
              (s.1.1.1.1.2.2.val.2.2.2.2.2.2.1.getD j ([], 0))
              (expDiffHyperplane (s.1.1.1.1.2.1.1.1 - 1) s.1.1.1.1.2.1.1.2
                (polyDegList (s.1.1.1.1.2.1.1.1 - 1 + 1 + s.1.1.1.1.2.1.1.2)
                  (s.1.1.1.1.2.2.val.2.2.2.2.2.1.getD s.1.1.2.1 ([], ([], [], [], []))).1 s.1.2)
                s.2.1) ∧
            signCode s.1.1.1.2 j ≠ 2 :=
        computablePred_exists_lt_nat (computable_list_length (hcH.comp (hcP.comp hcG0))) hcGj
      exact ComputablePred.forall_mem_list hcB
        (ComputablePred.forall_mem_list Computable.snd
          (computablePred_imp
            (Computable.computablePred_eq hcGev (Computable.const (0 : ℚ))).not
            (computablePred_imp hcGne hcExJ)))
    have hRd : ComputablePred fun r : β ↦
        (r.1.1.1.1.getD r.2.2 (((0, 0), []), Sum.inl (0, 0))).1 =
          ((r.1.1.2.1.1.1 - 1, r.1.1.2.1.1.2),
            cellSubGensList (r.1.1.2.1.1.1 - 1) r.1.1.2.1.1.2
              r.1.1.2.2.val.2.2.2.2.2.2.1 r.1.2
              (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).1
              (r.1.1.2.2.val.2.2.2.2.2.1.getD r.2.1 ([], ([], [], [], []))).2.1) :=
      Computable.computablePred_eq
        (Computable.fst.comp
          (computable_list_getD (hcTr.comp hcP) hcSub
            (Computable.const (((0, 0), []), Sum.inl (0, 0)))))
        (Computable.pair (Computable.pair (hcK'.comp hcP) (hcN.comp hcP))
          (computable_comp_of_eq computable_cellSubGensList
            (Computable.pair
              (Computable.pair
                (Computable.pair (Computable.pair (hcK'.comp hcP) (hcN.comp hcP))
                  (Computable.pair (hcH.comp hcP) hcCode))
                hcW)
              hcB)))
    exact (computablePred_and hRa
      (computablePred_and hRb (computablePred_and hRc hRd))).of_eq fun _ ↦ Iff.rfl
  exact computablePred_forall_lt_nat hpow3 (computablePred_sumCasesOn hchoice hLeft hRight)

theorem computablePred_validE0EntryP :
    ComputablePred fun p : E0Arg ↦
      validE0EntryP p.1.1 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2.val :=
  (computablePred_and computablePred_validE0EntryP_part1
    (computablePred_and computablePred_validE0EntryP_part2
      computablePred_validE0EntryP_part3)).of_eq fun p ↦ by
    simp only [validE0EntryP, and_assoc]

theorem computablePred_validTrace
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          AddMonoidAlgebra.ExistPosOnBox
            (AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    ComputablePred ValidTrace := by
  have hcEntry : Computable fun q : List RefuteEntry × ℕ ↦
      q.1.getD q.2 (((0, 0), []), Sum.inl (0, 0)) :=
    computable_list_getD Computable.fst Computable.snd
      (Computable.const (((0, 0), []), Sum.inl (0, 0)))
  have hLeft : ComputablePred fun r : (List RefuteEntry × ℕ) × (ℚ × ℚ) ↦
      0 < r.2.1 ∧ r.2.1 ≤ r.2.2 ∧
      ¬ AddMonoidAlgebra.ExistPosOnBox
          (AddMonoidAlgebra.laurentSpanRealOfLists
            (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.1.1
            (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.1.2
            (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.2)
          (r.2.1 : ℝ) (r.2.2 : ℝ) := by
    have hlt : ComputablePred fun r : (List RefuteEntry × ℕ) × (ℚ × ℚ) ↦ 0 < r.2.1 :=
      computablePred_rat_lt_of (Computable.const (0 : ℚ))
        (Computable.fst.comp Computable.snd)
    have hle :
        ComputablePred fun r : (List RefuteEntry × ℕ) × (ℚ × ℚ) ↦ r.2.1 ≤ r.2.2 :=
      computablePred_rat_le_of (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)
    have hnotBox : ComputablePred fun r : (List RefuteEntry × ℕ) × (ℚ × ℚ) ↦
        ¬ (0 < r.2.1 ∧ r.2.1 ≤ r.2.2 ∧
          AddMonoidAlgebra.ExistPosOnBox
            (AddMonoidAlgebra.laurentSpanRealOfLists
              (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.1.1
              (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.1.2
              (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.2)
            (r.2.1 : ℝ) (r.2.2 : ℝ)) :=
      (computablePred_comp_of_eq hExistPos
        (Computable.pair
          (Computable.fst.comp (Computable.fst.comp (hcEntry.comp Computable.fst)))
          (Computable.pair
            (Computable.snd.comp (Computable.fst.comp (hcEntry.comp Computable.fst)))
            Computable.snd))).not
    exact (computablePred_and hlt (computablePred_and hle hnotBox)).of_eq fun r ↦ by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun hbox ↦ h3 ⟨h1, h2, hbox⟩⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun h ↦ h3 h.2.2⟩
  have hRight : ComputablePred fun r : (List RefuteEntry × ℕ) × E0StepBox ↦
      validE0EntryP r.1.1 r.1.2
        (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.1.1
        (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.1.2
        (r.1.1.getD r.1.2 (((0, 0), []), Sum.inl (0, 0))).1.2 r.2.val :=
    computablePred_comp_of_eq computablePred_validE0EntryP
      (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp (hcEntry.comp Computable.fst)) Computable.snd))
  exact (computablePred_forall_lt_nat (computable_list_length Computable.id)
    (computablePred_sumCasesOn (Computable.snd.comp hcEntry) hLeft hRight)).of_eq fun _ ↦ Iff.rfl

end RefutationTrace

/-! ### 3. Soundness and Completeness of `ValidTrace` -/

section SoundnessCompleteness

private lemma laurentSpanRealOfLists_eq_map (m n : ℕ) (L : List RatTuple) :
    AddMonoidAlgebra.laurentSpanRealOfLists m n L =
      AddMonoidAlgebra.laurentSpanOfList
        ((L.map (MvPolynomial.tupleOfMonomialLists m n)).map fun g i ↦
          MvPolynomial.map (algebraMap ℚ ℝ) (g i)) := by
  rw [AddMonoidAlgebra.laurentSpanRealOfLists_def, List.map_map]; rfl

private lemma exists_mem_of_mem_support_ofMonomialList {m : ℕ} (p : RatPoly)
    {β : Fin m →₀ ℕ} (hβ : β ∈ (MvPolynomial.ofMonomialList m p).support) :
    ∃ t ∈ p, ofExpList m t.1 = β := by
  induction p with
  | nil => simp [MvPolynomial.ofMonomialList_nil] at hβ
  | cons t ps ih =>
    rw [ofMonomialList_cons_ofExpList, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add,
      add_apply, MvPolynomial.coeff_monomial] at hβ
    by_cases hEq : β = ofExpList m t.1
    · exact ⟨t, List.mem_cons_self .., hEq.symm⟩
    · simp only [hEq, ↓reduceIte, zero_add] at hβ
      obtain ⟨s, hs, hsEq⟩ := ih (MvPolynomial.mem_support_iff.mpr hβ)
      exact ⟨s, List.mem_cons_of_mem t hs, hsEq⟩

/-- Soundness of `ValidTrace`: every entry in a valid trace has no positive Laurent tuple. -/
theorem validTrace_sound {tr : List RefuteEntry} (htr : ValidTrace tr) :
    ∀ idx < tr.length,
      let x := (tr.getD idx (((0, 0), []), Sum.inl (0, 0))).1
      ¬ ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2,
        AddMonoidAlgebra.IsPosLaurentTuple f := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro hidx
    have hentry := htr idx hidx
    generalize hE : tr.getD idx (((0, 0), []), Sum.inl (0, 0)) = entry at hentry ⊢
    rcases entry with ⟨⟨⟨k, n⟩, G⟩, body⟩
    dsimp only at hentry ⊢
    cases body with
    | inl pq =>
      rcases hentry with ⟨hp_pos, _, hnotBox⟩
      intro hex
      exact hnotBox (AddMonoidAlgebra.existPosOnBox_of_exists_isPosLaurentTuple hex
        (Rat.cast_pos.mpr hp_pos))
    | inr stepBox =>
      rcases stepBox with ⟨step⟩
      rcases hentry with ⟨hk, hGL, hShift, hGB_sat, hS_sub, hS_cov, hFan, hChoices⟩
      obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hGB_sat hS_sub hS_cov hFan hChoices
      let A := step.1
      let B_inv := step.2.1
      let D := step.2.2.1
      let gb_sat := step.2.2.2.1
      let S_sat := step.2.2.2.2.1
      let fan := step.2.2.2.2.2.1
      let H := step.2.2.2.2.2.2.1
      let choices := step.2.2.2.2.2.2.2
      let G' := shiftGenList (k' + 1) A D G
      obtain ⟨hAB, hBA⟩ := (isGLPairP_iff (k' + 1) A B_inv).mp hGL
      let G'_rat : List (Fin n → MvPolynomial (Fin (k' + 1)) ℚ) :=
        G'.map (MvPolynomial.tupleOfMonomialLists (k' + 1) n)
      -- Assemble `IsE0BadCert` for `G'_rat`.
      have hcert : IsE0BadCert k' n G'_rat fun G_sub ↦
          ¬ ∃ h ∈ AddMonoidAlgebra.laurentSpanOfList
              (G_sub.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)),
            AddMonoidAlgebra.IsPosLaurentTuple h := by
        rw [isE0BadCert_def]
        refine ⟨gb_sat.1.map (MvPolynomial.ofMonomialList (k' + 1 + n + 1)),
          S_sat.map (MvPolynomial.ofMonomialList (k' + 1 + n)),
          fan.map fun c ↦ (ofWeightList (k' + 1 + n) c.1,
            c.2.1.map (MvPolynomial.ofMonomialList (k' + 1 + n))),
          H.map (ofHyperplane n), ?_, ?_, ?_, ?_, ?_⟩
        · have hGB0 := isGBCert_of_isGBCertP hGB_sat
          rw [isGBCert_weightRefinement_nil_iff, map_ofMonomialList_e0SatElimGensList] at hGB0
          exact hGB0
        · intro p hp
          obtain ⟨pL, hpL, rfl⟩ := List.mem_map.mp hp
          obtain ⟨gL, hgL, heq⟩ := hS_sub pL hpL
          rw [polyEqP_iff, ofMonomialList_polyRenameSucc] at heq
          rw [heq]
          exact List.mem_map.mpr ⟨gL, hgL, rfl⟩
        · intro g hg hα0
          obtain ⟨gL, hgL, rfl⟩ := List.mem_map.mp hg
          have hcond : ∀ t ∈ gL,
              evalCoeff (k' + 1 + n + 1) gL t.1 ≠ 0 → t.1.getD 0 0 = 0 := by
            intro t _ htne
            rw [evalCoeff_eq_coeff] at htne
            have h0 := hα0 (ofExpList (k' + 1 + n + 1) t.1) (MvPolynomial.mem_support_iff.mpr htne)
            simpa [ofExpList_apply] using h0
          obtain ⟨pL, hpL, heq⟩ := hS_cov gL hgL hcond
          rw [polyEqP_iff, ofMonomialList_polyRenameSucc] at heq
          exact ⟨MvPolynomial.ofMonomialList (k' + 1 + n) pL,
            List.mem_map.mpr ⟨pL, hpL, rfl⟩, heq⟩
        · intro cell hcell
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcell
          obtain ⟨hGBc, hZhom⟩ := hFan c hc
          refine ⟨isGBCert_of_isGBCertP hGBc, ?_⟩
          intro b hb
          obtain ⟨bL, hbL, rfl⟩ := List.mem_map.mp hb
          by_cases hne : (MvPolynomial.ofMonomialList (k' + 1 + n) bL).support.Nonempty
          · obtain ⟨β₀, hβ₀⟩ := hne
            obtain ⟨t₀, ht₀, ht₀eq⟩ := exists_mem_of_mem_support_ofMonomialList bL hβ₀
            refine ⟨zDegFin k' n β₀, fun β hβ ↦ ?_⟩
            obtain ⟨t, ht, hteq⟩ := exists_mem_of_mem_support_ofMonomialList bL hβ
            have ht0_ne : evalCoeff (k' + 1 + n) bL t₀.1 ≠ 0 := by
              rw [evalCoeff_eq_coeff, ht₀eq]; exact MvPolynomial.mem_support_iff.mp hβ₀
            have ht_ne : evalCoeff (k' + 1 + n) bL t.1 ≠ 0 := by
              rw [evalCoeff_eq_coeff, hteq]; exact MvPolynomial.mem_support_iff.mp hβ
            have heq := hZhom bL hbL t ht ht_ne t₀ ht₀ ht0_ne
            rw [expZDeg_eq_zDegFin, expZDeg_eq_zDegFin, hteq, ht₀eq] at heq
            exact heq
          · refine ⟨0, fun β hβ ↦ (hne ⟨β, hβ⟩).elim⟩
        · intro code hcode
          rw [List.length_map] at hcode
          have hch := hChoices code hcode
          generalize hget : choices.getD code (Sum.inr (0, 0)) = ch at hch
          cases ch with
          | inl mw =>
            exact Or.inl ⟨mw.1, mw.2.1, mw.2.2, (isAffineMotzkinP_iff n H code mw).mp hch⟩
          | inr c =>
            obtain ⟨hℓ_lt, hsub_lt, hcone, htr_eq⟩ := hch
            right
            have hℓ_lt' : c.1 < fan.length := hℓ_lt
            let ℓ : Fin (fan.map fun c ↦ (ofWeightList (k' + 1 + n) c.1,
                c.2.1.map (MvPolynomial.ofMonomialList (k' + 1 + n)))).length :=
              ⟨c.1, by rw [List.length_map]; exact hℓ_lt'⟩
            have hcell_get :
                (fan.map fun c ↦ (ofWeightList (k' + 1 + n) c.1,
                  c.2.1.map (MvPolynomial.ofMonomialList (k' + 1 + n)))).get ℓ =
                (ofWeightList (k' + 1 + n) (fan.getD c.1 ([], ([], [], [], []))).1,
                  (fan.getD c.1 ([], ([], [], [], []))).2.1.map
                    (MvPolynomial.ofMonomialList (k' + 1 + n))) := by
              simp [ℓ, List.getD_eq_getElem?_getD, hℓ_lt']
            refine ⟨ℓ, ?_, ?_⟩
            · rw [hcell_get]
              intro b hb β hβ hne_deg
              obtain ⟨bL, hbL, rfl⟩ := List.mem_map.mp hb
              obtain ⟨t, ht, hteq⟩ := exists_mem_of_mem_support_ofMonomialList bL hβ
              have ht_ne : evalCoeff (k' + 1 + n) bL t.1 ≠ 0 := by
                rw [evalCoeff_eq_coeff, hteq]; exact MvPolynomial.mem_support_iff.mp hβ
              have hne_norm : normExp (k' + 1 + n) t.1 ≠
                  normExp (k' + 1 + n)
                    (polyDegList (k' + 1 + n) (fan.getD c.1 ([], ([], [], [], []))).1 bL) := by
                intro heq_n
                apply hne_deg
                have := (normExp_eq_iff (k' + 1 + n) _ _).mp heq_n
                rw [hteq, ofExpList_polyDegList] at this
                exact this
              obtain ⟨j, hj_lt, hhyp, hsig⟩ := hcone bL hbL t ht ht_ne hne_norm
              refine ⟨⟨j, by rw [List.length_map]; exact hj_lt⟩, ?_, hsig⟩
              rw [hyperplaneEqP_iff] at hhyp
              rw [ofHyperplane_expDiffHyperplane, ofExpList_polyDegList, hteq] at hhyp
              simpa [List.getD_eq_getElem?_getD, hj_lt] using hhyp
            · rw [hcell_get, ← map_tupleOfMonomialLists_cellSubGensList]
              have hsub_bad := ih c.2 hsub_lt (lt_trans hsub_lt hidx)
              dsimp only at hsub_bad
              rw [htr_eq, laurentSpanRealOfLists_eq_map] at hsub_bad
              exact hsub_bad
      -- Apply `e0_bad_of_isE0BadCert`, `exists_real_dir_bad_of_gl_e0_bad`, and `Patching`.
      have he0_bad := e0_bad_of_isE0BadCert G'_rat hcert
      have hG'_span :
          AddMonoidAlgebra.laurentSpanOfList
            (G'_rat.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)) =
          laurentMatrixSubmodule (ofIntMat (k' + 1) A)
            (AddMonoidAlgebra.laurentSpanRealOfLists (k' + 1) n G) := by
        rw [← laurentSpanRealOfLists_shiftGenList hAB hShift, laurentSpanRealOfLists_eq_map]
      rw [hG'_span] at he0_bad
      obtain ⟨v, hv_ne, hv_bad⟩ :=
        exists_real_dir_bad_of_gl_e0_bad _ (ofIntMat (k' + 1) A) (ofIntMat (k' + 1) B_inv)
          hAB hBA he0_bad
      rw [exists_isPosLaurentTuple_iff_box_and_dir (Nat.succ_pos k')]
      exact fun h ↦ hv_bad (h.2 v hv_ne)

private def shiftChoice (offset : ℕ) : CellChoice → CellChoice
  | Sum.inl mw => Sum.inl mw
  | Sum.inr c => Sum.inr (c.1, c.2 + offset)

private def shiftStep (offset : ℕ) (step : E0Step) : E0Step :=
  (step.1, step.2.1, step.2.2.1, step.2.2.2.1, step.2.2.2.2.1, step.2.2.2.2.2.1,
    step.2.2.2.2.2.2.1, step.2.2.2.2.2.2.2.map (shiftChoice offset))

private def shiftEntry (offset : ℕ) (e : RefuteEntry) : RefuteEntry :=
  (e.1, Sum.casesOn e.2 Sum.inl (fun s ↦ Sum.inr ⟨shiftStep offset s.val⟩))

private lemma validE0EntryP_append_right {tr tr_ext : List RefuteEntry} {idx k n : ℕ}
    {G : List RatTuple} {step : E0Step} (hidx : idx ≤ tr.length)
    (h : validE0EntryP tr idx k n G step) :
    validE0EntryP (tr ++ tr_ext) idx k n G step := by
  rcases h with ⟨hk, hGL, hShift, hGB_sat, hS_sub, hS_cov, hFan, hChoices⟩
  refine ⟨hk, hGL, hShift, hGB_sat, hS_sub, hS_cov, hFan, fun code hcode ↦ ?_⟩
  have hch := hChoices code hcode
  generalize hget : step.2.2.2.2.2.2.2.getD code (Sum.inr (0, 0)) = ch at hch ⊢
  cases ch with
  | inl mw => exact hch
  | inr c =>
    obtain ⟨hℓ, hsub, hcone, htr⟩ := hch
    refine ⟨hℓ, hsub, hcone, ?_⟩
    have hlt : c.2 < tr.length := lt_of_lt_of_le hsub hidx
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using htr

private def FullChoices (tr : List RefuteEntry) : Prop :=
  ∀ e ∈ tr, Sum.casesOn e.2 (fun _ ↦ True)
    (fun s ↦ 3 ^ s.val.2.2.2.2.2.2.1.length ≤ s.val.2.2.2.2.2.2.2.length)

private lemma fullChoices_append_shift {tr₁ tr₂ : List RefuteEntry}
    (h₁ : FullChoices tr₁) (h₂ : FullChoices tr₂) :
    FullChoices (tr₁ ++ tr₂.map (shiftEntry tr₁.length)) := by
  intro e he
  rcases List.mem_append.mp he with he₁ | he₂
  · exact h₁ e he₁
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he₂
    have h := h₂ e₀ he₀
    cases hbody : e₀.2 with
    | inl _ => simp [shiftEntry, hbody]
    | inr s =>
      rw [hbody] at h
      simpa [shiftEntry, shiftStep, hbody] using h

private lemma validTrace_append_shift {tr₁ tr₂ : List RefuteEntry}
    (h₁ : ValidTrace tr₁) (h₂ : ValidTrace tr₂) (hf₂ : FullChoices tr₂) :
    ValidTrace (tr₁ ++ tr₂.map (shiftEntry tr₁.length)) := by
  intro idx hidx
  rw [List.length_append, List.length_map] at hidx
  by_cases hlt : idx < tr₁.length
  · have hget : (tr₁ ++ tr₂.map (shiftEntry tr₁.length)).getD idx
        (((0, 0), []), Sum.inl (0, 0)) =
        tr₁.getD idx (((0, 0), []), Sum.inl (0, 0)) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hget]
    have he := h₁ idx hlt
    generalize hE1 : tr₁.getD idx (((0, 0), []), Sum.inl (0, 0)) = e1 at he ⊢
    rcases e1 with ⟨⟨⟨k, n⟩, G⟩, body⟩
    cases body with
    | inl pq => exact he
    | inr s => exact validE0EntryP_append_right hlt.le he
  · let j := idx - tr₁.length
    have hj_lt : j < tr₂.length := by omega
    have hget : (tr₁ ++ tr₂.map (shiftEntry tr₁.length)).getD idx
        (((0, 0), []), Sum.inl (0, 0)) =
        shiftEntry tr₁.length (tr₂.getD j (((0, 0), []), Sum.inl (0, 0))) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : tr₁.length ≤ idx), j, hj_lt]
    rw [hget]
    have he := h₂ j hj_lt
    have hmem2 : tr₂.getD j (((0, 0), []), Sum.inl (0, 0)) ∈ tr₂ := by
      simp [List.getD_eq_getElem?_getD, hj_lt]
    have hfull := hf₂ _ hmem2
    generalize hE2 : tr₂.getD j (((0, 0), []), Sum.inl (0, 0)) = e2 at he hfull ⊢
    rcases e2 with ⟨⟨⟨k, n⟩, G⟩, body⟩
    cases body with
    | inl pq => simpa [shiftEntry] using he
    | inr stepBox =>
      rcases stepBox with ⟨step⟩
      dsimp only [shiftEntry, shiftStep] at he hfull ⊢
      rcases he with ⟨hk, hGL, hShift, hGB_sat, hS_sub, hS_cov, hFan, hChoices⟩
      refine ⟨hk, hGL, hShift, hGB_sat, hS_sub, hS_cov, hFan, fun code hcode ↦ ?_⟩
      have hch := hChoices code hcode
      have hclt : code < step.2.2.2.2.2.2.2.length := lt_of_lt_of_le hcode hfull
      have hget_sh : (step.2.2.2.2.2.2.2.map (shiftChoice tr₁.length)).getD code
          (Sum.inr (0, 0)) =
          shiftChoice tr₁.length (step.2.2.2.2.2.2.2.getD code (Sum.inr (0, 0))) := by
        simp [List.getD_eq_getElem?_getD, hclt]
      rw [hget_sh]
      generalize hgc : step.2.2.2.2.2.2.2.getD code (Sum.inr (0, 0)) = ch at hch ⊢
      cases ch with
      | inl mw => exact hch
      | inr c =>
        dsimp only [shiftChoice] at hch ⊢
        obtain ⟨hℓ, hsub, hcone, htr⟩ := hch
        refine ⟨hℓ, by omega, hcone, ?_⟩
        have hsub_lt2 : c.2 < tr₂.length := lt_trans hsub hj_lt
        have hget_sub : (tr₁ ++ tr₂.map (shiftEntry tr₁.length)).getD (c.2 + tr₁.length)
            (((0, 0), []), Sum.inl (0, 0)) =
            shiftEntry tr₁.length (tr₂.getD c.2 (((0, 0), []), Sum.inl (0, 0))) := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : tr₁.length ≤ c.2 + tr₁.length), hsub_lt2]
        rw [hget_sub]
        simpa [shiftEntry] using htr

private lemma evalLaurent_fin_zero (f : AddMonoidAlgebra ℝ (Fin 0 →₀ ℤ)) :
    AddMonoidAlgebra.evalLaurent Fin.elim0 f = f.coeff 0 := by
  have hsub : ∀ m : Fin 0 →₀ ℤ, m = 0 := fun m ↦ by ext j; exact Fin.elim0 j
  rw [AddMonoidAlgebra.evalLaurent_def, Finsupp.sum]
  by_cases h0 : f.coeff 0 = 0
  · have hsupp : f.coeff.support = ∅ := by
      ext m; simp [Finsupp.mem_support_iff, hsub m, h0]
    rw [hsupp, Finset.sum_empty, h0]
  · have hsupp : f.coeff.support = {0} := by
      ext m; simp [Finsupp.mem_support_iff, hsub m, h0]
    simp [hsupp]

private theorem exists_validTrace_aux (k : ℕ) :
    ∀ (n : ℕ) (G : List RatTuple),
      (¬ ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists k n G,
          AddMonoidAlgebra.IsPosLaurentTuple f) →
      ∃ tr : List RefuteEntry,
        0 < tr.length ∧ ValidTrace tr ∧ FullChoices tr ∧
        (tr.getD (tr.length - 1) (((0, 0), []), Sum.inl (0, 0))).1 = ((k, n), G) := by
  induction k with
  | zero =>
    intro n G hbad
    have hnotBox : ¬ AddMonoidAlgebra.ExistPosOnBox
        (AddMonoidAlgebra.laurentSpanRealOfLists 0 n G) ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by
      intro hbox
      obtain ⟨f, hfM, hfpos⟩ := hbox Fin.elim0 (fun j ↦ Fin.elim0 j)
      apply hbad
      refine ⟨f, hfM, fun i ↦ ?_⟩
      have hcoeff : 0 < (f i).coeff 0 := by simpa [evalLaurent_fin_zero] using hfpos i
      refine ⟨fun m ↦ ?_, fun hzero ↦ ?_⟩
      · have hm : m = 0 := by ext j; exact Fin.elim0 j
        rw [hm]; exact le_of_lt hcoeff
      · rw [hzero, AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
        exact lt_irrefl 0 hcoeff
    refine ⟨[(((0, n), G), Sum.inl ((1 : ℚ), (1 : ℚ)))], by simp, ?_, ?_, by simp⟩
    · intro idx hidx
      have h0 : idx = 0 := by simpa using hidx
      subst h0
      exact ⟨zero_lt_one, le_rfl, hnotBox⟩
    · intro e he
      have h0 : e = (((0, n), G), Sum.inl ((1 : ℚ), (1 : ℚ))) := by simpa using he
      subst h0; trivial
  | succ k' ih =>
    intro n G hbad
    rw [exists_isPosLaurentTuple_iff_box_and_dir (Nat.succ_pos k')] at hbad
    by_cases hboxAll : ∀ N : ℕ, 0 < N →
        AddMonoidAlgebra.ExistPosOnBox
          (AddMonoidAlgebra.laurentSpanRealOfLists (k' + 1) n G) (1 / (N : ℝ)) (N : ℝ)
    · -- Box positivity holds on every `[1/N, N]`, so there must be a bad direction!
      have hdir_bad : ∃ v : Fin (k' + 1) → ℝ, v ≠ 0 ∧
          ¬ ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists (k' + 1) n G,
            ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (f i)) := by
        by_contra hno
        push Not at hno
        exact hbad ⟨hboxAll, hno⟩
      obtain ⟨A_mat, B_mat, hAB, hBA, he0_bad⟩ :=
        exists_gl_e0_bad_of_exists_real_dir_bad _ hdir_bad
      let A := toIntMat (k' + 1) A_mat
      let B_inv := toIntMat (k' + 1) B_mat
      have hAB' : ofIntMat (k' + 1) A * ofIntMat (k' + 1) B_inv = 1 := by
        simpa [A, B_inv, ofIntMat_toIntMat] using hAB
      have hBA' : ofIntMat (k' + 1) B_inv * ofIntMat (k' + 1) A = 1 := by
        simpa [A, B_inv, ofIntMat_toIntMat] using hBA
      have hGL : isGLPairP (k' + 1) A B_inv :=
        (isGLPairP_iff (k' + 1) A B_inv).mpr ⟨hAB', hBA'⟩
      obtain ⟨D, hShift⟩ := exists_validShift (k' + 1) A G
      let G' := shiftGenList (k' + 1) A D G
      let G'_rat := G'.map (MvPolynomial.tupleOfMonomialLists (k' + 1) n)
      have hG'_span :
          AddMonoidAlgebra.laurentSpanOfList
            (G'_rat.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)) =
          laurentMatrixSubmodule A_mat
            (AddMonoidAlgebra.laurentSpanRealOfLists (k' + 1) n G) := by
        have h := laurentSpanRealOfLists_shiftGenList (n := n) hAB' hShift
        rw [ofIntMat_toIntMat] at h
        rw [← h, laurentSpanRealOfLists_eq_map]
      have he0_bad' : ∀ s : Fin n → ℝ,
          ¬ ∃ h ∈ evalX0OneSubmodule
              (shiftedInitialSubmodule (dirE0 k') s
                (AddMonoidAlgebra.laurentSpanOfList
                  (G'_rat.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)))),
            AddMonoidAlgebra.IsPosLaurentTuple h := by
        simpa [hG'_span] using he0_bad
      have hcert := isE0BadCert_of_e0_bad G'_rat he0_bad'
      rw [isE0BadCert_def] at hcert
      obtain ⟨G_sat_poly, S_sat_poly, fan_poly, H_poly,
        hG_sat_cert, hS_sub_poly, hS_cov_poly, hfan_poly, hcells_poly⟩ := hcert
      -- Encode `G_sat`, `S_sat`, `fan`, `H` into list representations.
      have hG_sat_cert' : IsGBCert (MonomialOrder.lex.weightRefinement
            (ofWeightList (k' + 1 + n + 1) []))
          ((e0SatElimGensList k' n G').map (MvPolynomial.ofMonomialList (k' + 1 + n + 1)))
          G_sat_poly := by
        rw [isGBCert_weightRefinement_nil_iff, map_ofMonomialList_e0SatElimGensList]
        exact hG_sat_cert
      obtain ⟨gb_sat, hgb_sat_1, hGB_sat_P⟩ := exists_gbWitness_of_isGBCert hG_sat_cert'
      let S_sat : List RatPoly := S_sat_poly.map (MvPolynomial.toMonomialList (k' + 1 + n))
      have hS_sat_map : S_sat.map (MvPolynomial.ofMonomialList (k' + 1 + n)) = S_sat_poly := by
        simp only [S_sat, List.map_map]
        exact List.map_id'' (fun p ↦ MvPolynomial.ofMonomialList_toMonomialList _ p) S_sat_poly
      have hS_sub_P : ∀ p ∈ S_sat, ∃ g ∈ gb_sat.1,
          polyEqP (k' + 1 + n + 1) (polyRenameSucc (k' + 1 + n) p) g := by
        intro p hp
        obtain ⟨pP, hpP, rfl⟩ := List.mem_map.mp hp
        have hmem := hS_sub_poly pP hpP
        refine ⟨MvPolynomial.toMonomialList (k' + 1 + n + 1) (MvPolynomial.rename Fin.succ pP),
          hgb_sat_1.symm ▸ List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
        rw [polyEqP_iff, ofMonomialList_polyRenameSucc, MvPolynomial.ofMonomialList_toMonomialList,
          MvPolynomial.ofMonomialList_toMonomialList]
      have hS_cov_P : ∀ g ∈ gb_sat.1,
          (∀ t ∈ g, evalCoeff (k' + 1 + n + 1) g t.1 ≠ 0 → t.1.getD 0 0 = 0) →
          ∃ p ∈ S_sat, polyEqP (k' + 1 + n + 1) (polyRenameSucc (k' + 1 + n) p) g := by
        intro g hg hcond
        rw [hgb_sat_1] at hg
        obtain ⟨gP, hgP, rfl⟩ := List.mem_map.mp hg
        have hα0 : ∀ α ∈ gP.support, α 0 = 0 := by
          intro α hα
          have hα' : α ∈ (MvPolynomial.ofMonomialList (k' + 1 + n + 1)
              (MvPolynomial.toMonomialList (k' + 1 + n + 1) gP)).support := by
            rwa [MvPolynomial.ofMonomialList_toMonomialList]
          obtain ⟨t, ht, hteq⟩ := exists_mem_of_mem_support_ofMonomialList _ hα'
          have htne : evalCoeff (k' + 1 + n + 1)
              (MvPolynomial.toMonomialList (k' + 1 + n + 1) gP) t.1 ≠ 0 := by
            rw [evalCoeff_eq_coeff, MvPolynomial.ofMonomialList_toMonomialList, hteq]
            exact MvPolynomial.mem_support_iff.mp hα
          have h0 := hcond t ht htne
          rw [← hteq, ofExpList_apply]; exact h0
        obtain ⟨pP, hpP, hren⟩ := hS_cov_poly gP hgP hα0
        refine ⟨MvPolynomial.toMonomialList (k' + 1 + n) pP,
          List.mem_map.mpr ⟨pP, hpP, rfl⟩, ?_⟩
        rw [polyEqP_iff, ofMonomialList_polyRenameSucc, MvPolynomial.ofMonomialList_toMonomialList,
          MvPolynomial.ofMonomialList_toMonomialList, hren]
      -- Encode each fan cell.
      have hfan_ex : ∀ ℓ : Fin fan_poly.length,
          ∃ cell : FanCell,
            cell.1 = toWeightList (k' + 1 + n) (fan_poly.get ℓ).1 ∧
            cell.2.1 = (fan_poly.get ℓ).2.map (MvPolynomial.toMonomialList (k' + 1 + n)) ∧
            isGBCertP (k' + 1 + n) cell.1 S_sat cell.2 ∧
            ∀ b ∈ cell.2.1, ∀ t₁ ∈ b, evalCoeff (k' + 1 + n) b t₁.1 ≠ 0 →
              ∀ t₂ ∈ b, evalCoeff (k' + 1 + n) b t₂.1 ≠ 0 →
                expZDeg k' n t₁.1 = expZDeg k' n t₂.1 := by
        intro ℓ
        obtain ⟨hGBc, hZhom⟩ := hfan_poly (fan_poly.get ℓ) (List.get_mem _ _)
        let W_L := toWeightList (k' + 1 + n) (fan_poly.get ℓ).1
        have hGBc' : IsGBCert (MonomialOrder.lex.weightRefinement (ofWeightList (k' + 1 + n) W_L))
            (S_sat.map (MvPolynomial.ofMonomialList (k' + 1 + n))) (fan_poly.get ℓ).2 := by
          rwa [ofWeightList_toWeightList, hS_sat_map]
        obtain ⟨gb_c, hgb_c1, hGB_cP⟩ := exists_gbWitness_of_isGBCert hGBc'
        refine ⟨(W_L, gb_c), rfl, hgb_c1, hGB_cP, ?_⟩
        intro b hb t₁ _ ht₁ t₂ _ ht₂
        rw [hgb_c1] at hb
        obtain ⟨bP, hbP, rfl⟩ := List.mem_map.mp hb
        obtain ⟨e, he⟩ := hZhom bP hbP
        rw [evalCoeff_eq_coeff, MvPolynomial.ofMonomialList_toMonomialList] at ht₁ ht₂
        rw [expZDeg_eq_zDegFin, expZDeg_eq_zDegFin,
          he _ (MvPolynomial.mem_support_iff.mpr ht₁),
          he _ (MvPolynomial.mem_support_iff.mpr ht₂)]
      let fan : List FanCell := (List.finRange fan_poly.length).map fun ℓ ↦
        Classical.choose (hfan_ex ℓ)
      have hfan_len : fan.length = fan_poly.length := by simp [fan]
      have hfan_spec : ∀ ℓ : Fin fan_poly.length,
          let cell := fan.getD ℓ.val ([], ([], [], [], []))
          cell.1 = toWeightList (k' + 1 + n) (fan_poly.get ℓ).1 ∧
          cell.2.1 = (fan_poly.get ℓ).2.map (MvPolynomial.toMonomialList (k' + 1 + n)) ∧
          isGBCertP (k' + 1 + n) cell.1 S_sat cell.2 ∧
          ∀ b ∈ cell.2.1, ∀ t₁ ∈ b, evalCoeff (k' + 1 + n) b t₁.1 ≠ 0 →
            ∀ t₂ ∈ b, evalCoeff (k' + 1 + n) b t₂.1 ≠ 0 →
              expZDeg k' n t₁.1 = expZDeg k' n t₂.1 := by
        intro ℓ
        have hget : fan.getD ℓ.val ([], ([], [], [], [])) = Classical.choose (hfan_ex ℓ) := by
          simp [fan, List.getD_eq_getElem?_getD, ℓ.isLt]
        rw [hget]
        exact Classical.choose_spec (hfan_ex ℓ)
      have hFan_P : ∀ cell ∈ fan,
          isGBCertP (k' + 1 + n) cell.1 S_sat cell.2 ∧
          ∀ b ∈ cell.2.1, ∀ t₁ ∈ b, evalCoeff (k' + 1 + n) b t₁.1 ≠ 0 →
            ∀ t₂ ∈ b, evalCoeff (k' + 1 + n) b t₂.1 ≠ 0 →
              expZDeg k' n t₁.1 = expZDeg k' n t₂.1 := by
        intro cell hcell
        obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hcell
        exact ⟨(Classical.choose_spec (hfan_ex ℓ)).2.2.1,
          (Classical.choose_spec (hfan_ex ℓ)).2.2.2⟩
      let H : List IntHyperplane := H_poly.map (toHyperplane n)
      have hH_len : H.length = H_poly.length := List.length_map _
      have hH_map : H.map (ofHyperplane n) = H_poly := by
        simp only [H, List.map_map]
        exact List.map_id'' (fun h ↦ ofHyperplane_toHyperplane n h) H_poly
      -- Build accumulated sub-traces and `choices` for `code < m ≤ 3 ^ H.length`.
      have hbuild : ∀ m : ℕ, m ≤ 3 ^ H.length →
          ∃ (tr_acc : List RefuteEntry) (choices : List CellChoice),
            ValidTrace tr_acc ∧ FullChoices tr_acc ∧ choices.length = m ∧
            ∀ code < m,
              Sum.casesOn (choices.getD code (Sum.inr (0, 0)))
                (fun mw ↦ isAffineMotzkinP n H code mw)
                (fun c ↦
                  c.1 < fan.length ∧ c.2 < tr_acc.length ∧
                  let cell := fan.getD c.1 ([], ([], [], [], []))
                  let W := cell.1
                  let B := cell.2.1
                  (∀ b ∈ B, ∀ t ∈ b, evalCoeff (k' + 1 + n) b t.1 ≠ 0 →
                    normExp (k' + 1 + n) t.1 ≠
                      normExp (k' + 1 + n) (polyDegList (k' + 1 + n) W b) →
                    ∃ j < H.length,
                      hyperplaneEqP n (H.getD j ([], 0))
                        (expDiffHyperplane k' n (polyDegList (k' + 1 + n) W b) t.1) ∧
                      signCode code j ≠ 2) ∧
                  (tr_acc.getD c.2 (((0, 0), []), Sum.inl (0, 0))).1 =
                    ((k', n), cellSubGensList k' n H code W B)) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨[], [], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, rfl,
            fun _ h ↦ by omega⟩
        | succ m' ihm =>
          intro hm_le
          obtain ⟨tr_acc, choices, htr_v, htr_f, hch_len, hch_ok⟩ :=
            ihm (Nat.le_of_succ_le hm_le)
          have hm_lt : m' < 3 ^ H_poly.length := by rw [← hH_len]; omega
          rcases hcells_poly m' hm_lt with ⟨u, y, y0, hmw⟩ | ⟨ℓ, hcone_poly, hsub_bad⟩
          · -- Motzkin infeasibility witness for `code = m'`.
            let mw : MotzkinWitness := (u, y, y0)
            have hmw_P : isAffineMotzkinP n H m' mw := by
              rw [isAffineMotzkinP_iff, hH_map]; exact hmw
            refine ⟨tr_acc, choices ++ [Sum.inl mw], htr_v, htr_f, by simp [hch_len], ?_⟩
            intro code hcode
            by_cases hlt : code < m'
            · have hget : (choices ++ [Sum.inl mw]).getD code (Sum.inr (0, 0)) =
                  choices.getD code (Sum.inr (0, 0)) := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : code < choices.length)]
              rw [hget]; exact hch_ok code hlt
            · have hcm : code = m' := by omega
              subst hcm
              have hget : (choices ++ [Sum.inl mw]).getD code (Sum.inr (0, 0)) = Sum.inl mw := by
                simp [List.getD_eq_getElem?_getD, hch_len]
              rw [hget]; exact hmw_P
          · -- Fan cell `ℓ`: recursively build sub-trace in `k'` variables via `ih`.
            let cell := fan.getD ℓ.val ([], ([], [], [], []))
            let W := cell.1
            let B := cell.2.1
            have hspec := hfan_spec ℓ
            have hW_eq : ofWeightList (k' + 1 + n) W = (fan_poly.get ℓ).1 := by
              change ofWeightList (k' + 1 + n) cell.1 = _; rw [hspec.1, ofWeightList_toWeightList]
            have hB_map :
                B.map (MvPolynomial.ofMonomialList (k' + 1 + n)) = (fan_poly.get ℓ).2 := by
              change cell.2.1.map _ = _; rw [hspec.2.1, List.map_map]
              exact List.map_id'' (fun p ↦ MvPolynomial.ofMonomialList_toMonomialList _ p) _
            have hsub_bad' : ¬ ∃ h ∈ AddMonoidAlgebra.laurentSpanRealOfLists k' n
                (cellSubGensList k' n H m' W B), AddMonoidAlgebra.IsPosLaurentTuple h := by
              rw [laurentSpanRealOfLists_eq_map]
              have hmap := map_tupleOfMonomialLists_cellSubGensList k' n H m' W B
              rw [hH_map, hW_eq, hB_map] at hmap
              rw [hmap]
              exact hsub_bad
            obtain ⟨tr_sub, hsub_pos, hsub_v, hsub_f, hsub_last⟩ :=
              ih n (cellSubGensList k' n H m' W B) hsub_bad'
            let tr_new := tr_acc ++ tr_sub.map (shiftEntry tr_acc.length)
            let subIdx := tr_acc.length + (tr_sub.length - 1)
            refine ⟨tr_new, choices ++ [Sum.inr (ℓ.val, subIdx)],
              validTrace_append_shift htr_v hsub_v hsub_f,
              fullChoices_append_shift htr_f hsub_f,
              by simp [hch_len], ?_⟩
            intro code hcode
            by_cases hlt : code < m'
            · have hget : (choices ++ [Sum.inr (ℓ.val, subIdx)]).getD code (Sum.inr (0, 0)) =
                  choices.getD code (Sum.inr (0, 0)) := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : code < choices.length)]
              rw [hget]
              have hprev := hch_ok code hlt
              generalize hgc : choices.getD code (Sum.inr (0, 0)) = ch at hprev ⊢
              cases ch with
              | inl mw => exact hprev
              | inr c =>
                obtain ⟨hc1, hc2, hcone_prev, htr_prev⟩ := hprev
                refine ⟨hc1, by simp [tr_new]; omega, hcone_prev, ?_⟩
                have htr_get : tr_new.getD c.2 (((0, 0), []), Sum.inl (0, 0)) =
                    tr_acc.getD c.2 (((0, 0), []), Sum.inl (0, 0)) := by
                  simp [tr_new, List.getD_eq_getElem?_getD, List.getElem?_append_left hc2]
                rw [htr_get, htr_prev]
            · have hcm : code = m' := by omega
              subst hcm
              have hget : (choices ++ [Sum.inr (ℓ.val, subIdx)]).getD code (Sum.inr (0, 0)) =
                  Sum.inr (ℓ.val, subIdx) := by
                simp [List.getD_eq_getElem?_getD, hch_len]
              rw [hget]
              refine ⟨by rw [hfan_len]; exact ℓ.isLt, by simp [tr_new, subIdx]; omega, ?_, ?_⟩
              · intro b hb t _ htne hne_norm
                have hb' : MvPolynomial.ofMonomialList (k' + 1 + n) b ∈ (fan_poly.get ℓ).2 := by
                  rw [← hB_map]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
                have hβ_supp : ofExpList (k' + 1 + n) t.1 ∈
                    (MvPolynomial.ofMonomialList (k' + 1 + n) b).support := by
                  rw [MvPolynomial.mem_support_iff, ← evalCoeff_eq_coeff]; exact htne
                have hβ_ne : ofExpList (k' + 1 + n) t.1 ≠
                    (MonomialOrder.lex.weightRefinement (fan_poly.get ℓ).1).degree
                      (MvPolynomial.ofMonomialList (k' + 1 + n) b) := by
                  intro heq
                  apply hne_norm
                  rw [normExp_eq_iff, ofExpList_polyDegList, hW_eq, heq]
                obtain ⟨j, hjH, hjsig⟩ := hcone_poly _ hb' _ hβ_supp hβ_ne
                refine ⟨j.val, by rw [hH_len]; exact j.isLt, ?_, hjsig⟩
                rw [hyperplaneEqP_iff, ofHyperplane_expDiffHyperplane, ofExpList_polyDegList, hW_eq]
                have hHj : ofHyperplane n (H.getD j.val ([], 0)) = H_poly.get j := by
                  have h1 : H.getD j.val ([], 0) = toHyperplane n (H_poly.get j) := by
                    simp [H, List.getD_eq_getElem?_getD, j.isLt]
                  rw [h1, ofHyperplane_toHyperplane]
                rw [hHj, hjH]
              · have hget_sub : tr_new.getD subIdx (((0, 0), []), Sum.inl (0, 0)) =
                    shiftEntry tr_acc.length
                      (tr_sub.getD (tr_sub.length - 1) (((0, 0), []), Sum.inl (0, 0))) := by
                  simp [tr_new, subIdx, List.getD_eq_getElem?_getD,
                    show tr_sub.length - 1 < tr_sub.length by omega]
                rw [hget_sub]
                change (tr_sub.getD (tr_sub.length - 1) (((0, 0), []), Sum.inl (0, 0))).1 =
                  ((k', n), cellSubGensList k' n H code W B)
                exact hsub_last
      obtain ⟨tr_acc, choices, htr_v, htr_f, hch_len, hch_ok⟩ := hbuild (3 ^ H.length) le_rfl
      let step : E0Step := (A, B_inv, D, gb_sat, S_sat, fan, H, choices)
      let root : RefuteEntry := (((k' + 1, n), G), Sum.inr ⟨step⟩)
      let tr := tr_acc ++ [root]
      have hroot_valid : validE0EntryP tr tr_acc.length (k' + 1) n G step := by
        refine ⟨Nat.succ_pos k', hGL, hShift, hGB_sat_P, hS_sub_P, hS_cov_P, hFan_P, ?_⟩
        intro code hcode
        have hch := hch_ok code hcode
        generalize hgc : choices.getD code (Sum.inr (0, 0)) = ch at hch ⊢
        cases ch with
        | inl mw => exact hch
        | inr c =>
          obtain ⟨hc1, hc2, hcone, htr_eq⟩ := hch
          refine ⟨hc1, hc2, hcone, ?_⟩
          have hget_tr : tr.getD c.2 (((0, 0), []), Sum.inl (0, 0)) =
              tr_acc.getD c.2 (((0, 0), []), Sum.inl (0, 0)) := by
            simp [tr, List.getD_eq_getElem?_getD, List.getElem?_append_left hc2]
          rw [hget_tr, htr_eq, Nat.add_sub_cancel]
      refine ⟨tr, by simp [tr], ?_, ?_, ?_⟩
      · intro idx hidx
        rw [List.length_append, List.length_singleton] at hidx
        by_cases hlt : idx < tr_acc.length
        · have hget : tr.getD idx (((0, 0), []), Sum.inl (0, 0)) =
              tr_acc.getD idx (((0, 0), []), Sum.inl (0, 0)) := by
            simp [tr, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget]
          have he := htr_v idx hlt
          generalize hE_acc : tr_acc.getD idx (((0, 0), []), Sum.inl (0, 0)) = e_acc at he ⊢
          rcases e_acc with ⟨⟨⟨k0, n0⟩, G0⟩, body0⟩
          cases body0 with
          | inl pq => exact he
          | inr s => exact validE0EntryP_append_right hlt.le he
        · have heq : idx = tr_acc.length := by omega
          subst heq
          have hget : tr.getD tr_acc.length (((0, 0), []), Sum.inl (0, 0)) = root := by
            simp [tr, List.getD_eq_getElem?_getD]
          rw [hget]
          exact hroot_valid
      · intro e he
        rcases List.mem_append.mp he with he₁ | he₂
        · exact htr_f e he₁
        · have hre : e = root := by simpa using he₂
          subst hre
          simp [root, step, hch_len]
      · simp [tr, root, List.getD_eq_getElem?_getD]
    · -- Some positive integer box `[1/N, N]` fails `ExistPosOnBox`!
      push Not at hboxAll
      obtain ⟨N, hN_pos, hnotBox⟩ := hboxAll
      let p : ℚ := 1 / (N : ℚ)
      let q : ℚ := (N : ℚ)
      have hp_pos : (0 : ℚ) < p := by
        dsimp only [p]; positivity
      have hp_le_q : p ≤ q := by
        have h1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN_pos
        have hpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
        dsimp only [p, q]
        rw [div_le_iff₀ hpos]
        nlinarith
      have hnotBox' : ¬ AddMonoidAlgebra.ExistPosOnBox
          (AddMonoidAlgebra.laurentSpanRealOfLists (k' + 1) n G) (p : ℝ) (q : ℝ) := by
        simpa [p, q] using hnotBox
      refine ⟨[(((k' + 1, n), G), Sum.inl (p, q))], by simp, ?_, ?_, by simp⟩
      · intro idx hidx
        have h0 : idx = 0 := by simpa using hidx
        subst h0
        exact ⟨hp_pos, hp_le_q, hnotBox'⟩
      · intro e he
        have h0 : e = (((k' + 1, n), G), Sum.inl (p, q)) := by simpa using he
        subst h0; trivial

/-- Completeness of `ValidTrace`: whenever `laurentSpanRealOfLists k n G` contains no positive
Laurent tuple, there exists a nonempty valid bottom-up refutation trace ending at `((k, n), G)`. -/
theorem exists_validTrace_of_not_exists_isPosLaurentTuple (k n : ℕ) (G : List RatTuple)
    (hbad : ¬ ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists k n G,
      AddMonoidAlgebra.IsPosLaurentTuple f) :
    ∃ tr : List RefuteEntry,
      0 < tr.length ∧ ValidTrace tr ∧
      (tr.getD (tr.length - 1) (((0, 0), []), Sum.inl (0, 0))).1 = ((k, n), G) := by
  obtain ⟨tr, hpos, htr, _, hlast⟩ := exists_validTrace_aux k n G hbad
  exact ⟨tr, hpos, htr, hlast⟩

end SoundnessCompleteness

/-! ### 4. Negative Semi-Decidability and Main Decidability Theorem -/

section MainDecidability

theorem rePred_not_exists_isPosLaurentTuple
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          AddMonoidAlgebra.ExistPosOnBox
            (AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    REPred fun x : (ℕ × ℕ) × List RatTuple ↦
      ¬ ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2,
        AddMonoidAlgebra.IsPosLaurentTuple f := by
  have hvalid : ComputablePred fun p : ((ℕ × ℕ) × List RatTuple) × List RefuteEntry ↦
      ValidTrace p.2 ∧ 0 < p.2.length ∧
      (p.2.getD (p.2.length - 1) (((0, 0), []), Sum.inl (0, 0))).1 = p.1 := by
    have h1 : ComputablePred fun p : ((ℕ × ℕ) × List RatTuple) × List RefuteEntry ↦
        ValidTrace p.2 :=
      computablePred_comp_of_eq (computablePred_validTrace hExistPos) Computable.snd
    have h2 : ComputablePred fun p : ((ℕ × ℕ) × List RatTuple) × List RefuteEntry ↦
        0 < p.2.length :=
      computablePred_nat_lt (Computable.const 0) (computable_list_length Computable.snd)
    have h3 : ComputablePred fun p : ((ℕ × ℕ) × List RatTuple) × List RefuteEntry ↦
        (p.2.getD (p.2.length - 1) (((0, 0), []), Sum.inl (0, 0))).1 = p.1 :=
      Computable.computablePred_eq
        (Computable.fst.comp
          (computable_list_getD Computable.snd
            (computable_nat_sub (computable_list_length Computable.snd) (Computable.const 1))
            (Computable.const (((0, 0), []), Sum.inl (0, 0)))))
        Computable.fst
    exact computablePred_and h1 (computablePred_and h2 h3)
  have hre : REPred fun x : (ℕ × ℕ) × List RatTuple ↦
      ∃ tr : List RefuteEntry, ValidTrace tr ∧ 0 < tr.length ∧
        (tr.getD (tr.length - 1) (((0, 0), []), Sum.inl (0, 0))).1 = x :=
    PaperLib.REPred.exists_primcodable hvalid.to_re
  refine hre.of_eq fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨tr, htr, hpos, hlast⟩
    have hsound := validTrace_sound htr (tr.length - 1) (by omega)
    rw [hlast] at hsound
    exact hsound
  · intro hbad
    obtain ⟨tr, hpos, htr, hlast⟩ :=
      exists_validTrace_of_not_exists_isPosLaurentTuple x.1.1 x.1.2 x.2 hbad
    exact ⟨tr, htr, hpos, hlast⟩

/-- **Einsiedler–Mouat–Tuncel decidability theorem for positive Laurent polynomials**
(proved unconditionally under standard Lean axioms): given an oracle `hExistPos` deciding rational
positive box positivity `ExistPosOnBox`, the existence of a positive Laurent polynomial tuple in
`laurentSpanRealOfLists k n G` is computable on `(k, n, G)`. -/
theorem computablePred_exists_isPosLaurentTuple
    (hExistPos : ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) × ℚ × ℚ ↦
        0 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          AddMonoidAlgebra.ExistPosOnBox
            (AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2.1)
            (x.2.2.1 : ℝ) (x.2.2.2 : ℝ)) :
    ComputablePred
      fun x : (ℕ × ℕ) × List (List (List (List ℕ × ℚ))) ↦
        ∃ f ∈ AddMonoidAlgebra.laurentSpanRealOfLists x.1.1 x.1.2 x.2,
          AddMonoidAlgebra.IsPosLaurentTuple f :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨rePred_exists_isPosLaurentTuple, rePred_not_exists_isPosLaurentTuple hExistPos⟩

end MainDecidability

end PaperLib
