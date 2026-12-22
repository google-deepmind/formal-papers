module

public import PaperLib.Computability.CountingComplexity.OracleClasses
public import PaperLib.Computability.Complexity.PolynomialHierarchy

import PaperLib.Computability.CountingComplexity.OracleTranscript
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.CountingComplexity.Basic
import all PaperLib.Computability.CountingComplexity.Oracle
import all PaperLib.Computability.CountingComplexity.OracleTranscript
import all PaperLib.Computability.CountingComplexity.OracleClasses

/-!
# Stockmeyer's Theorem and the Alternating Quantifier Polynomial Hierarchy

Formalizes the alternating bounded-quantifier characterization of the polynomial hierarchy
(`Computability.InSigmaPAlt`, `Computability.InPiPAlt`), proves its closure and structural
properties (downward Karp closure, monotonicity, Boolean closure, bounded-length witness
equivalence, existential witness absorption, bounded universal Skolemization via fixed-width
bit-slices, and alphabet-to-binary pushforward via step-clocked `FinTM2` simulation), and
establishes Stockmeyer's equivalence theorem between the recursive oracle hierarchy (`InSigmaP`,
`InPiP`) and the alternating quantifier hierarchy (`InSigmaPAlt`, `InPiPAlt`), together with
second-level bridges to `InSigma2P` and $\mathrm{NP}^{\mathrm{coNP}}$.

## Main declarations

- **Alternating polynomial hierarchy**: `Computability.InSigmaPAlt`,
  `Computability.inSigmaPAlt_zero`, `Computability.inSigmaPAlt_succ`, `Computability.InPiPAlt`,
  `Computability.inPiPAlt_def`, `Computability.inPiPAlt_iff`.
- **Closure & structural theorems**: `Computability.InSigmaPAlt.of_manyOneReducible`,
  `Computability.InSigmaPAlt.of_inP`, `Computability.InSigmaPAlt.mono`,
  `Computability.InSigmaPAlt.and`, `Computability.InSigmaPAlt.or`,
  `Computability.inSigmaPAlt_iff_le`, `Computability.InSigmaPAlt.exists_bits`,
  `Computability.InSigmaPAlt.forall_lt`, `Computability.InP.exists_bool_pushforward`,
  `Computability.InSigmaPAlt.exists_bool_pushforward`.
- **Stockmeyer's theorem, bridges & witness**: `Computability.inSigmaP_iff_inSigmaPAlt`,
  `Computability.inPiP_iff_inPiPAlt`, `Computability.inSigmaP_two_iff_inSigma2P`,
  `Computability.inNPOracleClass_coNP_iff_inSigmaP_two`,
  `Computability.exists_inSigmaPAlt_witness`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section

/-! ### Section 1: Step-Clocked `FinTM2` Simulation and Finite-Alphabet Binary Retracts -/

namespace Turing
open Computability StateTransition

private def runClockedCfg (tm : FinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) : ℕ → tm.Cfg → Bool
  | _, ⟨none, _, S⟩ => match S tm.k₁ with | [c] => outA c | _ => false
  | 0, ⟨some _, _, _⟩ => false
  | s + 1, ⟨some l, v, S⟩ => runClockedCfg tm outA s (TM2.stepAux (tm.m l) v S)

private lemma runClockedCfg_of_iterate (tm : FinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) :
    ∀ (s N : ℕ) {c : tm.Cfg} {v' : tm.σ} {S' : ∀ k, List (tm.Γ k)},
      s ≤ N → (flip bind (TM2.step tm.m))^[s] (some c) = some ⟨none, v', S'⟩ →
      runClockedCfg tm outA N c = match S' tm.k₁ with | [x] => outA x | _ => false
  | 0, N, c, v', S', _, h => by
    obtain rfl : c = ⟨none, v', S'⟩ := Option.some.inj h; cases N <;> rfl
  | s + 1, 0, _, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero s)
  | s + 1, N + 1, ⟨none, _, _⟩, _, _, _, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind (TM2.step tm.m))^[s] none = _ at h
    rw [iterate_bind_none] at h; cases h
  | s + 1, N + 1, ⟨some l, v, S⟩, v', S', hle, h => by
    rw [iterate_bind_some_step (TM2.step tm.m) s rfl] at h
    exact runClockedCfg_of_iterate tm outA s N (Nat.le_of_succ_le_succ hle) h

private abbrev ClkK (K : Type) : Type := K ⊕ Fin 4

private abbrev clkΓ (tm : FinTM2) : ClkK tm.K → Type
  | .inl k => tm.Γ k | .inr 0 => tm.Γ tm.k₀ ⊕ Unit | .inr 1 => tm.Γ tm.k₀
  | .inr 2 => Unit | .inr 3 => Bool

private abbrev Clkσ (tm : FinTM2) : Type :=
  tm.σ × Bool × Option (tm.Γ tm.k₀ ⊕ Unit) × Option (tm.Γ tm.k₁)

private abbrev ClkΛ (Λ : Type) (cK : ℕ) : Type := Λ ⊕ Fin 4 ⊕ Fin cK

private def clkStk (tm : FinTM2) (SA : ∀ k, List (tm.Γ k)) (s0 : List (tm.Γ tm.k₀ ⊕ Unit))
    (s1 : List (tm.Γ tm.k₀)) (s2 : List Unit) (s3 : List Bool) :
    ∀ k' : ClkK tm.K, List (clkΓ tm k')
  | .inl k => SA k | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3

private def clkSum (tm : FinTM2) (SA : ∀ k, List (tm.Γ k)) : ℕ :=
  let _ := tm.kFin; ∑ k : tm.K, (SA k).length

private def clkProg (tm : FinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) (cK : ℕ) (hcK : 0 < cK)
    (eK : Fin cK ≃ ClkK tm.K) (gOpt : Option (tm.Γ tm.k₀)) :
    ClkΛ tm.Λ cK → TM2.Stmt (clkΓ tm) (ClkΛ tm.Λ cK) (Clkσ tm) :=
  let v₀ : Clkσ tm := (tm.initialState, false, none, none)
  let mkDrain (r : Bool) : Clkσ tm := (tm.initialState, r, none, none)
  let drain0 : ClkΛ tm.Λ cK := .inr (.inr ⟨0, hcK⟩)
  fun
  | .inr (.inl 0) => .pop (.inr 0) (fun _ o ↦ (tm.initialState, false, o, none))
      (.branch (fun s ↦ s.2.2.1.isSome)
        (.branch (fun s ↦ match s.2.2.1 with | some (.inl _) => true | _ => false)
          (match gOpt with
          | none => .load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0))
          | some d => .push (.inr 1) (fun s ↦ match s.2.2.1 with | some (.inl a) => a | _ => d)
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0))))
          (.push (.inr 2) (fun _ ↦ ()) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 0)))))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr (.inl 1))))
  | .inr (.inl 1) => transferStmt (.inr 1) (.inl tm.k₀) id
      (fun s ↦ match s.2.2.1 with | some (.inl a) => some a | _ => none)
      (fun o ↦ (tm.initialState, false, o.map Sum.inl, none)) v₀ (.inr (.inl 1))
      (some (.inl tm.main)) gOpt
  | .inl l => .pop (.inr 2) (fun s o ↦ (s.1, false, o.map Sum.inr, none))
      (.branch (fun s ↦ s.2.2.1.isSome)
        (.load (fun s ↦ (s.1, false, none, none))
          (liftStmt Sum.inl Sum.inl (some (.inr (.inl 2))) (fun s ↦ s.1) (fun s v ↦ (v, s.2))
            (tm.m l)))
        (.load (fun _ ↦ mkDrain false) (.goto fun _ ↦ drain0)))
  | .inr (.inl 2) => .pop (.inl tm.k₁) (fun s o ↦ (s.1, false, none, o))
      (.peek (.inl tm.k₁) (fun s o₂ ↦ mkDrain (match s.2.2.2, o₂ with
        | some c, none => outA c | _, _ => false)) (.goto fun _ ↦ drain0))
  | .inr (.inl 3) => .push (.inr 3) (fun s ↦ s.2.1) (.load (fun _ ↦ v₀) .halt)
  | .inr (.inr i) => .pop (eK i) (fun s o ↦ (tm.initialState, s.2.1, o.map fun _ ↦ .inr (), none))
      (.branch (fun s ↦ s.2.2.1.isSome)
        (.load (fun s ↦ mkDrain s.2.1) (.goto fun _ ↦ .inr (.inr i)))
        (.load (fun s ↦ mkDrain s.2.1) (.goto fun _ ↦
          if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 3))))

private lemma clkStk_updA (tm : FinTM2) (SA : ∀ k, List (tm.Γ k))
    (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀)) (s2 : List Unit) (s3 : List Bool)
    (k : tm.K) (u : List (tm.Γ k)) :
    let _ := tm.kDecidableEq
    Function.update (clkStk tm SA s0 s1 s2 s3) (.inl k) u =
      clkStk tm (Function.update SA k u) s0 s1 s2 s3 := by
  let _ := tm.kDecidableEq; exact funext fun
    | .inl k' => by by_cases hk : k' = k <;> [subst hk; skip] <;> simp [clkStk, *]
    | .inr j => by fin_cases j <;> rfl

private lemma clkStk_upd0 (tm : FinTM2) (SA s0 s1 s2 s3 u) :
    let _ := tm.kDecidableEq
    Function.update (clkStk tm SA s0 s1 s2 s3) (.inr 0) u = clkStk tm SA u s1 s2 s3 := by
  let _ := tm.kDecidableEq; exact funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl

private lemma clkStk_upd1 (tm : FinTM2) (SA s0 s1 s2 s3 u) :
    let _ := tm.kDecidableEq
    Function.update (clkStk tm SA s0 s1 s2 s3) (.inr 1) u = clkStk tm SA s0 u s2 s3 := by
  let _ := tm.kDecidableEq; exact funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl

private lemma clkStk_upd2 (tm : FinTM2) (SA s0 s1 s2 s3 u) :
    let _ := tm.kDecidableEq
    Function.update (clkStk tm SA s0 s1 s2 s3) (.inr 2) u = clkStk tm SA s0 s1 u s3 := by
  let _ := tm.kDecidableEq; exact funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl

private lemma clkStk_upd3 (tm : FinTM2) (SA s0 s1 s2 s3 u) :
    let _ := tm.kDecidableEq
    Function.update (clkStk tm SA s0 s1 s2 s3) (.inr 3) u = clkStk tm SA s0 s1 s2 u := by
  let _ := tm.kDecidableEq; exact funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl

private lemma clkStep_drain (tm : FinTM2) (outA : tm.Γ tm.k₁ ≃ Bool)
    (gOpt : Option (tm.Γ tm.k₀)) (res : Bool) (SA : ∀ k, List (tm.Γ k))
    (s0 : List (tm.Γ tm.k₀ ⊕ Unit)) (s1 : List (tm.Γ tm.k₀)) (s2 : List Unit) (s3 : List Bool) :
    let _ := tm.kDecidableEq; let _ := tm.kFin
    let cK := Fintype.card (ClkK tm.K); let hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr 0⟩
    let eK : Fin cK ≃ ClkK tm.K := (Fintype.equivFin (ClkK tm.K)).symm
    let p := clkProg tm outA cK hcK eK gOpt
    ∃ s ≤ clkSum tm SA + s0.length + s1.length + s2.length + s3.length + cK + 1,
      (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inr ⟨0, hcK⟩)),
        (tm.initialState, res, none, none), clkStk tm SA s0 s1 s2 s3⟩) =
        some ⟨none, (tm.initialState, false, none, none),
          clkStk tm (fun _ ↦ []) [] [] [] [res]⟩ := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; set cK := Fintype.card (ClkK tm.K)
  have hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr 0⟩
  set eK : Fin cK ≃ ClkK tm.K := (Fintype.equivFin (ClkK tm.K)).symm
  set p := clkProg tm outA cK hcK eK gOpt
  let mkD (r : Bool) : Clkσ tm := (tm.initialState, r, none, none)
  have hone : ∀ (i : Fin cK) (S : ∀ k', List (clkΓ tm k')),
      ∃ s ≤ (S (eK i)).length + 1, (flip bind (TM2.step p))^[s]
        (some ⟨some (.inr (.inr i)), mkD res, S⟩) =
        some ⟨some (if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 3)),
          mkD res, Function.update S (eK i) []⟩ := fun i S ↦ by
    have hloop : ∀ (u : List (clkΓ tm (eK i))), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inr i)), mkD res,
          Function.update S (eK i) u⟩) =
        some ⟨some (if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 3)),
          mkD res, Function.update S (eK i) []⟩ := fun u ↦ by
      induction u with
      | nil => exact exists_iterate_step (congrArg some <| by
          simp [p, clkProg, TM2.stepAux, mkD, Function.update_idem]) ⟨0, Nat.zero_le _, rfl⟩
      | cons _ xs ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact exists_iterate_step (congrArg some <| by
          simp [p, clkProg, TM2.stepAux, mkD, Function.update_idem]) ih
    simpa [Function.update_eq_self] using hloop (S (eK i))
  have hall : ∀ (d k : ℕ), cK - k = d → k ≤ cK → ∀ (S : ∀ k', List (clkΓ tm k')),
      (∀ j : Fin cK, j.val < k → S (eK j) = []) →
      ∃ s ≤ (∑ j : Fin cK, if k ≤ j.val then (S (eK j)).length else 0) + d,
        (flip bind (TM2.step p))^[s] (some ⟨some (if h : k < cK then .inr (.inr ⟨k, h⟩)
          else .inr (.inl 3)), mkD res, S⟩) =
        some ⟨some (.inr (.inl 3)), mkD res, clkStk tm (fun _ ↦ []) [] [] [] []⟩ := by
    intro d; induction d with
    | zero =>
      intro k hrem hk S hzero; have hkeq : k = cK := by omega
      have hSe : S = clkStk tm (fun _ ↦ []) [] [] [] [] := funext fun a ↦ by
        have ha' : S a = [] := Eq.mp (congrArg (fun x ↦ S x = []) (eK.apply_symm_apply a))
          (hzero (eK.symm a) (by rw [hkeq]; exact (eK.symm a).isLt))
        rcases a with _ | j; · simpa [clkStk] using ha'
        · fin_cases j <;> simpa [clkStk] using ha'
      exact ⟨0, Nat.zero_le _, by simp [hkeq, hSe]⟩
    | succ d ih =>
      intro k hrem hk S hzero; have hklt : k < cK := by omega
      let i : Fin cK := ⟨k, hklt⟩
      have hih := ih (k + 1) (by omega) (by omega) (Function.update S (eK i) []) fun j hj ↦ by
        by_cases hji : j = i; · subst hji; simp
        · rw [Function.update_of_ne (fun h ↦ hji (eK.injective h))]
          exact hzero j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h ↦ hji (Fin.ext h)))
      have hsum : (S (eK i)).length + (∑ j : Fin cK,
          if k + 1 ≤ j.val then (Function.update S (eK i) [] (eK j)).length else 0) =
          ∑ j : Fin cK, if k ≤ j.val then (S (eK j)).length else 0 := by
        have hterm : ∀ j : Fin cK, (if k ≤ j.val then (S (eK j)).length else 0) =
            (if j = i then (S (eK i)).length else 0) +
              (if k + 1 ≤ j.val then (Function.update S (eK i) [] (eK j)).length else 0) :=
          fun j ↦ by
            by_cases hji : j = i; · subst hji; simp [i]
            · have hne : j.val ≠ k := fun h ↦ hji (Fin.ext h)
              simp only [hji, ↓reduceIte, zero_add,
                Function.update_of_ne (fun h ↦ hji (eK.injective h))]
              by_cases hle : k ≤ j.val <;> simp [hle, show k + 1 ≤ j.val ↔ k ≤ j.val by omega]
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rcases hone i S with ⟨s₁, hs₁, hev₁⟩; rcases hih with ⟨s₂, hs₂, hev₂⟩
      rcases exists_iterate_trans (by simpa [i, hklt] using ⟨s₁, hs₁, hev₁⟩) ⟨s₂, hs₂, hev₂⟩
        with ⟨s, hs, hev⟩
      exact ⟨s, by omega, by simpa [hklt, i] using hev⟩
  have hA := hall cK 0 (Nat.sub_zero cK) (Nat.zero_le _) (clkStk tm SA s0 s1 s2 s3)
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
  simp only [Nat.zero_le, ↓reduceIte, hcK, dite_eq_left] at hA; rcases hA with ⟨sA, hsA, hevA⟩
  have htot : (∑ j : Fin cK, (clkStk tm SA s0 s1 s2 s3 (eK j)).length) =
      clkSum tm SA + s0.length + s1.length + s2.length + s3.length := by
    rw [eK.sum_comp fun k' ↦ (clkStk tm SA s0 s1 s2 s3 k').length, Fintype.sum_sum_type,
      Fin.sum_univ_four]; simp only [clkStk, clkSum]; omega
  refine ⟨sA + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']; change flip bind (TM2.step p) ((flip bind (TM2.step p))^[sA] _)
    = _; rw [hevA]
  exact congrArg some <| by simp [p, clkProg, TM2.stepAux, mkD, clkStk, clkStk_upd3]

private noncomputable def clockedSimTM2 (tm : FinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) :
    TM2ComputableInPolyTime (encodeProdList (id : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₀)) unaryUnit)
      encodeBool (fun p : List (tm.Γ tm.k₀) × ℕ ↦ runClockedCfg tm outA p.2 (initList tm p.1)) := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let _ : Fintype (tm.Γ tm.k₁) := Fintype.ofEquiv Bool outA.symm
  let cK := Fintype.card (ClkK tm.K); have hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr 0⟩
  let eK : Fin cK ≃ ClkK tm.K := (Fintype.equivFin (ClkK tm.K)).symm
  let gOpt := sampleOpt (tm.Γ tm.k₀)
  let p := clkProg tm outA cK hcK eK gOpt
  let v₀ : Clkσ tm := (tm.initialState, false, none, none)
  let stepB : ℕ := Fintype.card tm.K * tm.stepPushBound
  let tm' : FinTM2 :=
    { K := ClkK tm.K, k₀ := .inr 0, k₁ := .inr 3, Γ := clkΓ tm, Λ := ClkΛ tm.Λ cK,
      main := .inr (.inl 0), σ := Clkσ tm, initialState := v₀,
      Γk₀Fin := inferInstanceAs (Fintype (tm.Γ tm.k₀ ⊕ Unit)), m := p }
  let pTime : Polynomial ℕ := Polynomial.C (3 + stepB) * Polynomial.X + Polynomial.C (cK + 6)
  refine
    { tm := tm', inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _, time := pTime,
      outputsFun := fun ⟨u, N⟩ ↦ ?_ }
  let inList := encodeProdList (id : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₀)) unaryUnit (u, N)
  let res := runClockedCfg tm outA N (initList tm u)
  have hsum_step : ∀ (l : tm.Λ) (v : tm.σ) (SA : ∀ k, List (tm.Γ k)),
      clkSum tm (TM2.stepAux (tm.m l) v SA).stk ≤ clkSum tm SA + stepB := fun l v SA ↦ by
    calc clkSum tm (TM2.stepAux (tm.m l) v SA).stk
        ≤ ∑ k : tm.K, ((SA k).length + tm.stepPushBound) :=
          Finset.sum_le_sum fun k _ ↦ (TM2.Stmt.length_stepAux_stk_le (tm.m l) v SA k).trans
            (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)
      _ = clkSum tm SA + stepB := by simp [clkSum, stepB, Finset.sum_add_distrib]
  have hsim : ∀ (n : ℕ) (l : tm.Λ) (v : tm.σ) (SA : ∀ k, List (tm.Γ k)),
      ∃ s ≤ n + 2, ∃ SA' s2', clkSum tm SA' + s2'.length ≤ clkSum tm SA + n * stepB + n ∧
        (flip bind (TM2.step p))^[s] (some ⟨some (.inl l), (v, false, none, none),
          clkStk tm SA [] [] (List.replicate n ()) []⟩) =
        some ⟨some (.inr (.inr ⟨0, hcK⟩)), (tm.initialState,
          runClockedCfg tm outA n ⟨some l, v, SA⟩, none, none), clkStk tm SA' [] [] s2' []⟩ := by
    intro n; induction n with
    | zero =>
      intro l v SA
      exact ⟨1, by simp, SA, [], by simp, congrArg some <| by
        simp [p, clkProg, TM2.stepAux, clkStk, clkStk_upd2, runClockedCfg]⟩
    | succ n ih =>
      intro l v SA
      have hst : TM2.step p ⟨some (.inl l), (v, false, none, none),
          clkStk tm SA [] [] (List.replicate (n + 1) ()) []⟩ =
          some (liftCfg Sum.inl Sum.inl (some (Sum.inr (Sum.inl 2)))
            (fun v' ↦ (v', false, none, none))
            (fun S ↦ clkStk tm S [] [] (List.replicate n ()) []) (TM2.stepAux (tm.m l) v SA)) := by
        change some (TM2.stepAux (p (.inl l)) _ _) = _
        have hstepL := stepAux_liftStmt (Γ' := clkΓ tm) Sum.inl Sum.inl
          (some (Sum.inr (Sum.inl 2)) : Option (ClkΛ tm.Λ cK))
          (fun s : Clkσ tm ↦ s.1) (fun s w ↦ (w, s.2)) (fun w ↦ (w, false, none, none))
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun S ↦ clkStk tm S [] [] (List.replicate n ()) [])
          (fun _ _ ↦ rfl) (fun S k u' ↦ clkStk_updA tm S [] [] (List.replicate n ()) [] k u')
          (tm.m l) v SA
        simpa [p, clkProg, TM2.stepAux, List.replicate_succ, clkStk, clkStk_upd2] using
          congrArg some hstepL
      have hsum1 := hsum_step l v SA
      rcases hnext : TM2.stepAux (tm.m l) v SA with ⟨_ | l', v', SA'⟩
      · rw [hnext] at hst hsum1
        simp only [liftCfg] at hst
        have hsum1' : clkSum tm SA' ≤ clkSum tm SA + stepB := hsum1
        have hchk : TM2.step p ⟨some (.inr (.inl 2)), (v', false, none, none),
            clkStk tm SA' [] [] (List.replicate n ()) []⟩ =
            some ⟨some (.inr (.inr ⟨0, hcK⟩)), (tm.initialState,
              match SA' tm.k₁ with | [c] => outA c | _ => false, none, none),
              clkStk tm (Function.update SA' tm.k₁ (SA' tm.k₁).tail) [] []
                (List.replicate n ()) []⟩ := congrArg some <| by
          simp only [p, clkProg, TM2.stepAux, clkStk, clkStk_updA, Function.update_self]
          rcases SA' tm.k₁ with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> rfl
        have hpop : clkSum tm (Function.update SA' tm.k₁ (SA' tm.k₁).tail) ≤ clkSum tm SA' :=
          Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : j = tm.k₁ <;> [subst hj; skip] <;> simp [*]
        refine ⟨2, by omega, Function.update SA' tm.k₁ (SA' tm.k₁).tail, List.replicate n (),
          by simp only [List.length_replicate, Nat.succ_mul]; omega, ?_⟩
        rw [iterate_bind_some_step _ 1 hst, iterate_bind_some_step _ 0 hchk]
        simp [runClockedCfg, hnext]
      · rw [hnext] at hst hsum1
        simp only [liftCfg] at hst
        have hsum1' : clkSum tm SA' ≤ clkSum tm SA + stepB := hsum1
        rcases ih l' v' SA' with ⟨s, hs, SA'', s2'', hsum'', hev⟩
        refine ⟨s + 1, by omega, SA'', s2'', by rw [Nat.succ_mul]; omega, ?_⟩
        rw [iterate_bind_some_step _ s hst]; simpa [runClockedCfg, hnext] using hev
  have hsplit : ∀ (w : List (tm.Γ tm.k₀ ⊕ Unit)) (r1 : List (tm.Γ tm.k₀)) (r2 : List Unit),
      ∃ s ≤ w.length + 1, (flip bind (TM2.step p))^[s]
        (some ⟨some (.inr (.inl 0)), v₀, clkStk tm (fun _ ↦ []) w r1 r2 []⟩) =
        some ⟨some (.inr (.inl 1)), v₀, clkStk tm (fun _ ↦ []) []
          ((w.filterMap Sum.getLeft?).reverse ++ r1)
          ((w.filterMap Sum.getRight?).reverse ++ r2) []⟩ := by
    intro w; induction w with
    | nil => intro r1 r2; exact exists_iterate_step (congrArg some <| by
        simp [p, clkProg, TM2.stepAux, clkStk, clkStk_upd0, v₀]) ⟨0, Nat.zero_le _, rfl⟩
    | cons x xs ih =>
      intro r1 r2; rw [List.length_cons, Nat.add_right_comm]; rcases x with a | ⟨⟩
      · rcases hg : gOpt with _ | d
        · have hs := sampleOpt_isSome a; rw [show sampleOpt (tm.Γ tm.k₀) = none from hg] at hs
          cases hs
        · simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.reverse_cons,
            List.append_assoc, List.singleton_append]
          exact exists_iterate_step (congrArg some <| by
            simp [p, clkProg, hg, TM2.stepAux, clkStk, clkStk_upd0, clkStk_upd1, v₀])
            (ih (a :: r1) r2)
      · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact exists_iterate_step (congrArg some <| by
          simp [p, clkProg, TM2.stepAux, clkStk, clkStk_upd0, clkStk_upd2, v₀]) (ih r1 (() :: r2))
  have hp0 := hsplit inList [] []
  have hfl : inList.filterMap Sum.getLeft? = u := by
    simp [inList, encodeProdList_def, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hfr : inList.filterMap Sum.getRight? = unaryUnit N := by
    simp [inList, encodeProdList_def, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hrevU : (unaryUnit N).reverse = List.replicate N () := by
    rw [unaryUnit_def, List.reverse_replicate]
  rw [hfl, hfr, List.append_nil, List.append_nil, hrevU] at hp0
  have hp1 := exists_iterate_transferStmt p (.inr 1) (.inl tm.k₀) (by intro h; cases h) id
    (fun s ↦ match s.2.2.1 with | some (.inl a) => some a | _ => none)
    (fun o ↦ (tm.initialState, false, o.map Sum.inl, none)) v₀ (fun _ ↦ rfl) rfl
    (.inr (.inl 1)) (some (.inl tm.main)) gOpt (fun y ↦ sampleOpt_isSome y) rfl
    (clkStk tm (fun _ ↦ []) [] [] (List.replicate N ()) []) u.reverse []
  rw [clkStk_upd1, clkStk_updA, clkStk_upd1, clkStk_updA, Function.update_eq_self,
    List.length_reverse, List.reverse_reverse, List.map_id, List.append_nil] at hp1
  let SA₀ := Function.update (fun k : tm.K ↦ ([] : List (tm.Γ k))) tm.k₀ u
  have hSA₀ : SA₀ = (initList tm u).stk := funext fun k ↦ by
    simp only [SA₀, initList]; by_cases hk : k = tm.k₀ <;> [(subst hk; simp); simp [hk]]
  have hsum₀ : clkSum tm SA₀ = u.length := by
    have hsp : ∀ k : tm.K, (SA₀ k).length = if k = tm.k₀ then u.length else 0 := fun k ↦ by
      by_cases hk : k = tm.k₀
      · subst hk; simp [SA₀]
      · simp [SA₀, hk]
    simp [clkSum, hsp]
  have hinit : initList tm' (inList.map (Equiv.refl _).invFun) =
      ⟨some (.inr (.inl 0)), v₀, clkStk tm (fun _ ↦ []) inList [] [] []⟩ :=
    cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> simp [tm', initList, clkStk]
  have hhalt : haltList tm' ((encodeBool res).map (Equiv.refl _).invFun) =
      ⟨none, v₀, clkStk tm (fun _ ↦ []) [] [] [] [res]⟩ :=
    cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [tm', haltList, clkStk, encodeBool]
  have hres : runClockedCfg tm outA N ⟨some tm.main, tm.initialState, SA₀⟩ = res := by
    simp [res, hSA₀, initList]
  have hlen_in : inList.length = u.length + N := by
    simp [inList, length_unaryUnit]
  have hex : ∃ s ≤ Polynomial.eval inList.length pTime,
      (flip bind (TM2.step p))^[s] (some (initList tm' (inList.map (Equiv.refl _).invFun))) =
        some (haltList tm' ((encodeBool res).map (Equiv.refl _).invFun)) := by
    rcases hp0 with ⟨s₀, hs₀, hev₀⟩; rcases hp1 with ⟨s₁, hs₁, hev₁⟩
    rcases hsim N tm.main tm.initialState SA₀ with ⟨s₂, hs₂, SA', s2', hsum', hev₂⟩
    rcases clkStep_drain tm outA gOpt (runClockedCfg tm outA N ⟨some tm.main, tm.initialState, SA₀⟩)
      SA' [] [] s2' [] with ⟨s₃, hs₃, hev₃⟩
    rcases exists_iterate_trans ⟨s₀, hs₀, hev₀⟩ (exists_iterate_trans ⟨s₁, hs₁, hev₁⟩
      (exists_iterate_trans ⟨s₂, hs₂, hev₂⟩ ⟨s₃, hs₃, hev₃⟩)) with ⟨s, hs, hev⟩
    refine ⟨s, ?_, ?_⟩
    · simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, List.length_nil] at *
      rw [hsum₀] at hsum'; change s₃ ≤ clkSum tm SA' + 0 + 0 + s2'.length + 0 + cK + 1 at hs₃
      have hdist : (3 + stepB) * inList.length = 3 * inList.length + inList.length * stepB := by
        rw [Nat.add_mul, Nat.mul_comm stepB]
      have hmul : N * stepB ≤ inList.length * stepB := Nat.mul_le_mul_right stepB (by omega)
      omega
    · rw [hinit, hhalt, ← hres]; exact hev
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, (Classical.choose_spec hex).1⟩

/-! #### Unary-Delimited Finite-Alphabet Binary Encoder and Decoder -/

private def encodeUnary {n : ℕ} {αΓ : Type} (e : αΓ ≃ Fin n) (u : List αΓ) : List Bool :=
  u.flatMap fun a ↦ List.replicate (e a).val false ++ [true]

private def decodeUnaryAux {n : ℕ} {αΓ : Type} (e : αΓ ≃ Fin n) (a₀ : αΓ) :
    List Bool → ℕ → List αΓ
  | [], _ => []
  | false :: bs, c => decodeUnaryAux e a₀ bs (min (c + 1) n)
  | true :: bs, c => (if h : c < n then e.symm ⟨c, h⟩ else a₀) :: decodeUnaryAux e a₀ bs 0

private lemma decodeUnaryAux_rep {n : ℕ} {αΓ : Type} (e : αΓ ≃ Fin n) (a₀ : αΓ)
    (rest : List Bool) : ∀ (k c : ℕ), c + k ≤ n →
      decodeUnaryAux e a₀ (List.replicate k false ++ rest) c = decodeUnaryAux e a₀ rest (c + k)
  | 0, _, _ => by simp
  | k + 1, c, h => by
    simp only [List.replicate_succ, List.cons_append, decodeUnaryAux,
      Nat.min_eq_left (show c + 1 ≤ n by omega)]
    rw [decodeUnaryAux_rep e a₀ rest k (c + 1) (by omega), show c + 1 + k = c + (k + 1) by omega]

private lemma decodeUnary_encodeUnary {n : ℕ} {αΓ : Type} (e : αΓ ≃ Fin n) (a₀ : αΓ)
    (u : List αΓ) : decodeUnaryAux e a₀ (encodeUnary e u) 0 = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    have hcons : encodeUnary e (a :: as) =
        List.replicate (e a).val false ++ true :: encodeUnary e as := by
      simp [encodeUnary]
    rw [hcons, decodeUnaryAux_rep e a₀ _ (e a).val 0 (by omega), Nat.zero_add]
    simp [decodeUnaryAux, (e a).isLt, ih]

private lemma length_decodeUnaryAux_le {n : ℕ} {αΓ : Type} (e : αΓ ≃ Fin n) (a₀ : αΓ) :
    ∀ (w : List Bool) (c : ℕ), (decodeUnaryAux e a₀ w c).length ≤ w.length
  | [], _ => Nat.zero_le _
  | false :: bs, _ => (length_decodeUnaryAux_le e a₀ bs _).trans (Nat.le_succ _)
  | true :: bs, _ => Nat.succ_le_succ (length_decodeUnaryAux_le e a₀ bs 0)

private def dispatchFin {K : Type} {Γ : K → Type} {Λ σ : Type}
    (key : σ → ℕ) (body : ℕ → TM2.Stmt Γ Λ σ) (fallback : TM2.Stmt Γ Λ σ) :
    ℕ → TM2.Stmt Γ Λ σ
  | 0 => fallback
  | k + 1 => .branch (fun s ↦ decide (key s = k)) (body k) (dispatchFin key body fallback k)

private lemma stepAux_dispatchFin {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (key : σ → ℕ) (body : ℕ → TM2.Stmt Γ Λ σ) (fallback : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) :
    ∀ m, key v < m →
      TM2.stepAux (dispatchFin key body fallback m) v S = TM2.stepAux (body (key v)) v S
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    simp only [dispatchFin, TM2.stepAux]
    by_cases hk : key v = m
    · simp [hk]
    · simp only [hk, decide_false, Bool.cond_false]
      exact stepAux_dispatchFin key body fallback v S m (by omega)

private abbrev encΓ (αΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => Bool

private noncomputable def encodeUnaryTM2 {n : ℕ} {αΓ : Type} [Fintype αΓ] (e : αΓ ≃ Fin n) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List Bool → List Bool)
      (encodeUnary e) := by
  let σ := Option αΓ × Option Bool; let v₀ : σ := (none, none)
  let prog : Bool → TM2.Stmt (encΓ αΓ) Bool σ := fun
    | false => .pop 0 (fun _ o ↦ (o, none))
        (.branch (fun s ↦ s.1.isSome)
          (dispatchFin (fun s ↦ match s.1 with | some a => (e a).val | none => n)
            (fun k ↦ pushRevListStmt 1 (List.replicate k false ++ [true])
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ false)) n)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ true)))
    | true => transferStmt 1 2 id (fun s ↦ s.2) (fun o ↦ (none, o)) v₀ true none (some false)
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := encΓ αΓ, Λ := Bool, main := false, σ := σ,
      initialState := v₀, m := prog }
  refine
    { tm := tm, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
      time := Polynomial.C (n + 1) * Polynomial.X + Polynomial.C 2, outputsFun := fun u ↦ ?_ }
  let mkS (s0 : List αΓ) (s1 s2 : List Bool) : ∀ k : Fin 3, List (encΓ αΓ k)
    | 0 => s0 | 1 => s1 | 2 => s2
  have hupd0 : ∀ s0 s1 s2 w, Function.update (mkS s0 s1 s2) 0 w = mkS w s1 s2 :=
    fun _ _ _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hupd1 : ∀ s0 s1 s2 w, Function.update (mkS s0 s1 s2) 1 w = mkS s0 w s2 :=
    fun _ _ _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hupd2 : ∀ s0 s1 s2 w, Function.update (mkS s0 s1 s2) 2 w = mkS s0 s1 w :=
    fun _ _ _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hloop : ∀ (w : List αΓ) (acc : List Bool), ∃ s ≤ w.length + 1,
      (flip bind (TM2.step prog))^[s] (some ⟨some false, v₀, mkS w acc []⟩) =
        some ⟨some true, v₀, mkS [] ((encodeUnary e w).reverse ++ acc) []⟩ := by
    intro w; induction w with
    | nil => intro acc; exact ⟨1, by simp, congrArg some <| by
        simp [prog, TM2.stepAux, mkS, v₀, encodeUnary]⟩
    | cons a as ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm]
      have hst : TM2.step prog ⟨some false, v₀, mkS (a :: as) acc []⟩ =
          some ⟨some false, v₀, mkS as ((List.replicate (e a).val false ++ [true]).reverse ++ acc)
            []⟩ := congrArg some <| by
        simp only [prog, TM2.stepAux, mkS, List.head?_cons, Option.isSome_some, Bool.cond_true,
          List.tail_cons, hupd0]
        rw [stepAux_dispatchFin (fun s : σ ↦ match s.1 with | some a => (e a).val | none => n)
          _ _ (some a, none) _ n (e a).isLt, stepAux_pushRevListStmt, hupd1]; rfl
      refine exists_iterate_step hst ?_
      simpa [encodeUnary, List.flatMap_cons, List.reverse_append, List.append_assoc] using ih _
  have hrev := exists_iterate_transferStmt prog 1 2 (by decide) id (fun s ↦ s.2)
    (fun o ↦ (none, o)) v₀ (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl
    (mkS [] [] []) (encodeUnary e u).reverse []
  rw [hupd1, hupd2, hupd1, hupd2, List.length_reverse, List.reverse_reverse, List.map_id,
    List.append_nil] at hrev
  have hlen : (encodeUnary e u).length ≤ n * u.length := by
    clear hrev
    induction u with
    | nil => simp [encodeUnary]
    | cons a as ih =>
      have hcons : encodeUnary e (a :: as) =
          (List.replicate (e a).val false ++ [true]) ++ encodeUnary e as := by
        simp [encodeUnary]
      rw [hcons, List.length_append, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, List.length_cons, Nat.mul_succ]
      have := (e a).isLt; omega
  have hp0 := hloop u []; rw [List.append_nil] at hp0
  have hinit : initList tm (u.map (Equiv.refl _).invFun) = ⟨some false, v₀, mkS u [] []⟩ :=
    cfg_ext rfl rfl fun j ↦ by fin_cases j <;> simp [tm, initList, mkS]
  have hhalt : haltList tm ((encodeUnary e u).map (Equiv.refl _).invFun) =
      ⟨none, v₀, mkS [] [] (encodeUnary e u)⟩ :=
    cfg_ext rfl rfl fun j ↦ by fin_cases j <;> simp [tm, haltList, mkS]
  have hex : ∃ s ≤ Polynomial.eval (id u).length (Polynomial.C (n + 1) * Polynomial.X +
      Polynomial.C 2),
      (flip bind (TM2.step prog))^[s] (some (initList tm (u.map (Equiv.refl _).invFun))) =
        some (haltList tm ((encodeUnary e u).map (Equiv.refl _).invFun)) := by
    rcases exists_iterate_trans hp0 hrev with ⟨s, hs, hev⟩
    refine ⟨s, ?_, ?_⟩
    · simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hs ⊢; nlinarith
    · rw [hinit, hhalt]; exact hev
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, (Classical.choose_spec hex).1⟩

private abbrev decΓ (αΓ : Type) : Fin 3 → Type | 0 => Bool | 1 | 2 => αΓ

private noncomputable def decodeUnaryTM2 {n : ℕ} {αΓ : Type} [Fintype αΓ]
    (e : αΓ ≃ Fin n) (a₀ : αΓ) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List αΓ → List αΓ)
      (fun w ↦ decodeUnaryAux e a₀ w 0) := by
  let σ := Fin (n + 1) × Option Bool × Option αΓ
  let v₀ : σ := (⟨0, Nat.zero_lt_succ n⟩, none, none)
  let prog : Bool → TM2.Stmt (decΓ αΓ) Bool σ := fun
    | false => .pop 0 (fun s o ↦ (s.1, o, none))
        (.branch (fun s ↦ s.2.1.isSome)
          (.branch (fun s ↦ s.2.1.getD false)
            (.push 1 (fun s ↦ if h : s.1.val < n then e.symm ⟨s.1.val, h⟩ else a₀)
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ false)))
            (.load (fun s ↦ (⟨min (s.1.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              none, none)) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ true)))
    | true => transferStmt 1 2 id (fun s ↦ s.2.2) (fun o ↦ (⟨0, Nat.zero_lt_succ n⟩, none, o))
        v₀ true none (some a₀)
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := decΓ αΓ, Λ := Bool, main := false, σ := σ,
      initialState := v₀, m := prog }
  refine
    { tm := tm, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2, outputsFun := fun w ↦ ?_ }
  let mkS (s0 : List Bool) (s1 s2 : List αΓ) : ∀ k : Fin 3, List (decΓ αΓ k)
    | 0 => s0 | 1 => s1 | 2 => s2
  have hupd0 : ∀ s0 s1 s2 u, Function.update (mkS s0 s1 s2) 0 u = mkS u s1 s2 :=
    fun _ _ _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hupd1 : ∀ s0 s1 s2 u, Function.update (mkS s0 s1 s2) 1 u = mkS s0 u s2 :=
    fun _ _ _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hupd2 : ∀ s0 s1 s2 u, Function.update (mkS s0 s1 s2) 2 u = mkS s0 s1 u :=
    fun _ _ _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hloop : ∀ (u : List Bool) (c : Fin (n + 1)) (acc : List αΓ),
      ∃ s ≤ u.length + 1, (flip bind (TM2.step prog))^[s]
        (some ⟨some false, (c, none, none), mkS u acc []⟩) =
        some ⟨some true, v₀, mkS [] ((decodeUnaryAux e a₀ u c.val).reverse ++ acc) []⟩ := by
    intro u; induction u with
    | nil => intro c acc; exact ⟨1, by simp, congrArg some <| by
        simp [prog, TM2.stepAux, mkS, v₀, decodeUnaryAux]⟩
    | cons b bs ih =>
      intro c acc; rw [List.length_cons, Nat.add_right_comm]; cases b
      · have hst : TM2.step prog ⟨some false, (c, none, none), mkS (false :: bs) acc []⟩ =
            some ⟨some false, (⟨min (c.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              none, none), mkS bs acc []⟩ :=
          congrArg some <| by simp [prog, TM2.stepAux, mkS, hupd0]
        exact exists_iterate_step hst (ih _ acc)
      · let x := if h : c.val < n then e.symm ⟨c.val, h⟩ else a₀
        have hst : TM2.step prog ⟨some false, (c, none, none), mkS (true :: bs) acc []⟩ =
            some ⟨some false, v₀, mkS bs (x :: acc) []⟩ :=
          congrArg some <| by simp [prog, TM2.stepAux, mkS, hupd0, hupd1, x]
        refine exists_iterate_step hst ?_
        simpa [decodeUnaryAux, x, v₀, List.reverse_cons, List.append_assoc] using
          ih ⟨0, Nat.zero_lt_succ n⟩ (x :: acc)
  have hrev := exists_iterate_transferStmt prog 1 2 (by decide) id (fun s ↦ s.2.2)
    (fun o ↦ (⟨0, Nat.zero_lt_succ n⟩, none, o)) v₀ (fun _ ↦ rfl) rfl true none (some a₀)
    (fun _ ↦ rfl) rfl (mkS [] [] []) (decodeUnaryAux e a₀ w 0).reverse []
  rw [hupd1, hupd2, hupd1, hupd2, List.length_reverse, List.reverse_reverse, List.map_id,
    List.append_nil] at hrev
  have hp0 := hloop w ⟨0, Nat.zero_lt_succ n⟩ []; rw [List.append_nil] at hp0
  have hinit : initList tm (w.map (Equiv.refl _).invFun) = ⟨some false, v₀, mkS w [] []⟩ :=
    cfg_ext rfl rfl fun j ↦ by fin_cases j <;> simp [tm, initList, mkS]
  have hhalt : haltList tm ((decodeUnaryAux e a₀ w 0).map (Equiv.refl _).invFun) =
      ⟨none, v₀, mkS [] [] (decodeUnaryAux e a₀ w 0)⟩ :=
    cfg_ext rfl rfl fun j ↦ by fin_cases j <;> simp [tm, haltList, mkS]
  have hlen := length_decodeUnaryAux_le e a₀ w 0
  have hex : ∃ s ≤ Polynomial.eval (id w).length (Polynomial.C 2 * Polynomial.X + Polynomial.C 2),
      (flip bind (TM2.step prog))^[s] (some (initList tm (w.map (Equiv.refl _).invFun))) =
        some (haltList tm ((decodeUnaryAux e a₀ w 0).map (Equiv.refl _).invFun)) := by
    rcases exists_iterate_trans hp0 hrev with ⟨s, hs, hev⟩
    refine ⟨s, ?_, ?_⟩
    · simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hs hlen ⊢; omega
    · rw [hinit, hhalt]; exact hev
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, (Classical.choose_spec hex).1⟩

end Turing

/-! ### Section 2: Alternating Bounded-Quantifier Polynomial Hierarchy -/

namespace Computability
open Turing

/-- Alternating bounded-quantifier characterization of $\Sigma_k^{\mathrm{p}}$:
`InSigmaPAlt ea 0 L` is `InP ea L`, and `InSigmaPAlt ea (k + 1) L` holds iff there exist a
polynomial `q` and a set `S : Set (α × List Bool)` whose complement belongs to
`InSigmaPAlt (encodeProdList ea id) k` such that
`x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ (x, w) ∈ S`. -/
def InSigmaPAlt : ∀ {α αΓ : Type}, (α → List αΓ) → ℕ → Set α → Prop
  | _, _, ea, 0, L => InP ea L
  | α, _, ea, k + 1, L =>
    ∃ (q : Polynomial ℕ) (S : Set (α × List Bool)),
      InSigmaPAlt (encodeProdList ea id) k Sᶜ ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ (x, w) ∈ S

section AltDefs
variable {α αΓ : Type}

/-- Zero-level unfolding of `InSigmaPAlt`: $\Sigma_0^{\mathrm{p}} = \mathrm{P}$. -/
@[simp, grind =] lemma inSigmaPAlt_zero {ea : α → List αΓ} {L : Set α} :
    InSigmaPAlt ea 0 L ↔ InP ea L := Iff.rfl

/-- Successor-level unfolding of `InSigmaPAlt`. -/
@[simp, grind =] lemma inSigmaPAlt_succ {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InSigmaPAlt ea (k + 1) L ↔
      ∃ (q : Polynomial ℕ) (S : Set (α × List Bool)),
        InSigmaPAlt (encodeProdList ea id) k Sᶜ ∧
        ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ (x, w) ∈ S := Iff.rfl

/-- Universal level $\Pi_k^{\mathrm{p}}$ of the alternating polynomial hierarchy. -/
def InPiPAlt (ea : α → List αΓ) (k : ℕ) (L : Set α) : Prop := InSigmaPAlt ea k Lᶜ

lemma inPiPAlt_def (ea : α → List αΓ) (k : ℕ) (L : Set α) :
    InPiPAlt ea k L = InSigmaPAlt ea k Lᶜ := by rfl

@[simp, grind =] lemma inPiPAlt_iff {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InPiPAlt ea k L ↔ InSigmaPAlt ea k Lᶜ := Iff.rfl

private lemma finite_of_inP {ea : α → List αΓ} {L : Set α} (h : InP ea L) : Finite αΓ :=
  let ⟨_, _, hd⟩ := inP_iff.mp h; finite_of_polyTime hd

private lemma finite_left_of_sum {A B : Type} (h : Finite (A ⊕ B)) : Finite A :=
  Finite.of_injective (Sum.inl : A → A ⊕ B) Sum.inl_injective

private lemma finite_of_inSigmaPAlt {ea : α → List αΓ} {k : ℕ} {L : Set α}
    (h : InSigmaPAlt ea k L) : Finite αΓ := by
  induction k generalizing α αΓ with
  | zero => exact finite_of_inP h
  | succ k ih => rcases h with ⟨_, _, hS, _⟩; exact finite_left_of_sum (ih hS)

private lemma mOne {β βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {S : Set β}
    (hf : ComputableInPolyTime ea eb f) : PolyTimeManyOneReducible ea eb (f ⁻¹' S) S :=
  polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun _ ↦ Iff.rfl⟩

end AltDefs

/-! ### Section 3: Closure Properties and Quantifier Absorption for `InSigmaPAlt` -/

section AltClosure
variable {α β αΓ βΓ : Type}

/-- Downward closure of `InSigmaPAlt _ k` under polynomial-time many-one reductions. -/
theorem InSigmaPAlt.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ} {k : ℕ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    InSigmaPAlt eb k L₂ → InSigmaPAlt ea k L₁ := by
  induction k generalizing α β αΓ βΓ with
  | zero => exact fun h₂ ↦ h₂.of_manyOneReducible hred
  | succ k ih =>
    rintro ⟨q, S, hSc, hL₂⟩
    rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hfP, hfL⟩
    have _ : Finite αΓ := finite_of_polyTime hfP
    have _ : Finite βΓ := finite_left_of_sum (finite_of_inSigmaPAlt hSc)
    rcases hfP.exists_output_length_poly with ⟨B, hB⟩
    let g : α × List Bool → β × List Bool :=
      fun p ↦ (f p.1, p.2.take (q.eval (eb (f p.1)).length))
    have hgP : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
        (encodeProdList eb (id : List Bool → List Bool)) g :=
      (pfst.comp hfP).prodMk
        ((pslice psnd (pconst 0)
          ((pfst.comp hfP).comp (computableInPolyTime_evalPoly_unary eb q))).of_eq fun _ ↦ by simp)
    refine ⟨q.comp B, g ⁻¹' S, by rw [← Set.preimage_compl]; exact ih (mOne hgP) hSc, fun x ↦ ?_⟩
    have hqle : q.eval (eb (f x)).length ≤ q.eval (B.eval (ea x).length) :=
      q.monotone_eval_nat (hB x)
    rw [hfL x, hL₂ (f x)]; constructor
    · rintro ⟨u, hu, huS⟩
      refine ⟨u ++ List.replicate ((q.comp B).eval (ea x).length - u.length) false,
        by simp [hu]; omega, ?_⟩
      change (f x, (u ++ List.replicate _ false).take (q.eval (eb (f x)).length)) ∈ S
      rwa [List.take_append, hu, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le hu.le]
    · rintro ⟨w, hw, hwS⟩
      exact ⟨w.take (q.eval (eb (f x)).length), by simp [hw, hqle], hwS⟩

/-- Every language in `InP ea` belongs to `InSigmaPAlt ea k` for every `k : ℕ`. -/
theorem InSigmaPAlt.of_inP {ea : α → List αΓ} (k : ℕ) {L : Set α} (hL : InP ea L) :
    InSigmaPAlt ea k L := by
  induction k generalizing α αΓ with
  | zero => exact hL
  | succ k ih =>
    have _ : Finite αΓ := finite_of_inP hL
    have h1 : InP (encodeProdList ea (id : List Bool → List Bool)) (Prod.fst ⁻¹' L)ᶜ := by
      rw [← Set.preimage_compl]; exact hL.compl.of_manyOneReducible (mOne pfst)
    exact ⟨0, Prod.fst ⁻¹' L, ih h1,
      fun x ↦ ⟨fun hx ↦ ⟨[], by simp, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩⟩

/-- Monotonicity of `InSigmaPAlt` in the quantifier alternation level `k`. -/
theorem InSigmaPAlt.mono {ea : α → List αΓ} {k₁ k₂ : ℕ} {L : Set α} (hk : k₁ ≤ k₂) :
    InSigmaPAlt ea k₁ L → InSigmaPAlt ea k₂ L := by
  have hstep : ∀ (k : ℕ) {γ γΓ : Type} {eg : γ → List γΓ} {S : Set γ},
      InSigmaPAlt eg k S → InSigmaPAlt eg (k + 1) S := by
    intro k; induction k with
    | zero => intro _ _ _ _ h; exact InSigmaPAlt.of_inP 1 h
    | succ k ih => intro _ _ _ _ ⟨q, T, hTc, hS⟩; exact ⟨q, T, ih hTc, hS⟩
  intro hL; induction hk with | refl => exact hL | step _ ih => exact hstep _ ih

private lemma inSigmaPAlt_and_or : ∀ (k : ℕ) {γ γΓ : Type} {eg : γ → List γΓ} {L₁ L₂ : Set γ},
    InSigmaPAlt eg k L₁ → InSigmaPAlt eg k L₂ →
      InSigmaPAlt eg k (L₁ ∩ L₂) ∧ InSigmaPAlt eg k (L₁ ∪ L₂) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ h₁ h₂; exact ⟨h₁.inter h₂, h₁.union h₂⟩
  | succ k ih =>
    intro γ γΓ eg L₁ L₂ ⟨q₁, S₁, hS₁, hL₁⟩ ⟨q₂, S₂, hS₂, hL₂⟩
    have _ : Finite γΓ := finite_left_of_sum (finite_of_inSigmaPAlt hS₁)
    let enc := encodeProdList eg (id : List Bool → List Bool)
    have hq1P : ComputableInPolyTime enc unaryUnit
        (fun p : γ × List Bool ↦ q₁.eval (eg p.1).length) :=
      pfst.comp (computableInPolyTime_evalPoly_unary eg q₁)
    have hq2P : ComputableInPolyTime enc unaryUnit
        (fun p : γ × List Bool ↦ q₂.eval (eg p.1).length) :=
      pfst.comp (computableInPolyTime_evalPoly_unary eg q₂)
    constructor
    · let g₁ : γ × List Bool → γ × List Bool :=
        fun p ↦ (p.1, (p.2.drop 0).take (q₁.eval (eg p.1).length))
      let g₂ : γ × List Bool → γ × List Bool :=
        fun p ↦ (p.1, (p.2.drop (q₁.eval (eg p.1).length)).take (q₂.eval (eg p.1).length))
      have hSc : InSigmaPAlt enc k (g₁ ⁻¹' S₁ ∩ g₂ ⁻¹' S₂)ᶜ := by
        rw [Set.compl_inter]
        exact (ih (hS₁.of_manyOneReducible (mOne (pfst.prodMk (pslice psnd (pconst 0) hq1P))))
          (hS₂.of_manyOneReducible (mOne (pfst.prodMk (pslice psnd hq1P hq2P))))).2
      refine ⟨q₁ + q₂, g₁ ⁻¹' S₁ ∩ g₂ ⁻¹' S₂, hSc, fun x ↦ ?_⟩
      simp only [Set.mem_inter_iff, hL₁ x, hL₂ x, Polynomial.eval_add]; constructor
      · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
        refine ⟨w₁ ++ w₂, by simp [hw₁, hw₂], ?_, ?_⟩
        · change (x, ((w₁ ++ w₂).drop 0).take (q₁.eval (eg x).length)) ∈ S₁; simpa [hw₁] using h1
        · change (x, ((w₁ ++ w₂).drop (q₁.eval (eg x).length)).take (q₂.eval (eg x).length)) ∈ S₂
          simpa [hw₁, ← hw₂] using h2
      · rintro ⟨w, hw, h1, h2⟩
        exact ⟨⟨(w.drop 0).take (q₁.eval (eg x).length), by simp [hw], h1⟩,
          ⟨(w.drop (q₁.eval (eg x).length)).take (q₂.eval (eg x).length), by simp [hw], h2⟩⟩
    · let P : Set (γ × List Bool) := {p | p.2.headD false = true}
      have hP : InP enc P :=
        InP.of_bool_computableInPolyTime _ (psnd.comp computableInPolyTime_list_headD)
      let g₁ : γ × List Bool → γ × List Bool :=
        fun p ↦ (p.1, (p.2.drop 1).take (q₁.eval (eg p.1).length))
      let g₂ : γ × List Bool → γ × List Bool :=
        fun p ↦ (p.1, (p.2.drop 1).take (q₂.eval (eg p.1).length))
      have hSc : InSigmaPAlt enc k ((P ∩ g₁ ⁻¹' S₁) ∪ (Pᶜ ∩ g₂ ⁻¹' S₂))ᶜ := by
        rw [Set.compl_union, Set.compl_inter, Set.compl_inter, compl_compl]
        exact (ih ((ih (InSigmaPAlt.of_inP k hP.compl)
          (hS₁.of_manyOneReducible (mOne (pfst.prodMk (pslice psnd (pconst 1) hq1P))))).2)
          ((ih (InSigmaPAlt.of_inP k hP)
            (hS₂.of_manyOneReducible (mOne (pfst.prodMk (pslice psnd (pconst 1) hq2P))))).2)).1
      refine ⟨Polynomial.C 1 + q₁ + q₂, (P ∩ g₁ ⁻¹' S₁) ∪ (Pᶜ ∩ g₂ ⁻¹' S₂), hSc, fun x ↦ ?_⟩
      simp only [Set.mem_union, hL₁ x, hL₂ x, Polynomial.eval_add, Polynomial.eval_C]; constructor
      · rintro (⟨w₁, hw₁, h1⟩ | ⟨w₂, hw₂, h2⟩)
        · refine ⟨true :: (w₁ ++ List.replicate (q₂.eval (eg x).length) false),
            by simp [hw₁]; omega, Or.inl ⟨rfl, ?_⟩⟩
          change (x, ((true :: (w₁ ++ List.replicate _ false)).drop 1).take
            (q₁.eval (eg x).length)) ∈ S₁; simpa [hw₁] using h1
        · refine ⟨false :: (w₂ ++ List.replicate (q₁.eval (eg x).length) false),
            by simp [hw₂]; omega, Or.inr ⟨by simp [P], ?_⟩⟩
          change (x, ((false :: (w₂ ++ List.replicate _ false)).drop 1).take
            (q₂.eval (eg x).length)) ∈ S₂; simpa [hw₂] using h2
      · rintro ⟨w, hw, ⟨_, h1⟩ | ⟨_, h2⟩⟩
        · exact Or.inl ⟨(w.drop 1).take (q₁.eval (eg x).length), by simp [hw]; omega, h1⟩
        · exact Or.inr ⟨(w.drop 1).take (q₂.eval (eg x).length), by simp [hw]; omega, h2⟩

/-- Closure of `InSigmaPAlt _ k` under binary intersection. -/
theorem InSigmaPAlt.and {ea : α → List αΓ} {k : ℕ} {L₁ L₂ : Set α}
    (h₁ : InSigmaPAlt ea k L₁) (h₂ : InSigmaPAlt ea k L₂) : InSigmaPAlt ea k (L₁ ∩ L₂) :=
  (inSigmaPAlt_and_or k h₁ h₂).1

/-- Closure of `InSigmaPAlt _ k` under binary union. -/
theorem InSigmaPAlt.or {ea : α → List αΓ} {k : ℕ} {L₁ L₂ : Set α}
    (h₁ : InSigmaPAlt ea k L₁) (h₂ : InSigmaPAlt ea k L₂) : InSigmaPAlt ea k (L₁ ∪ L₂) :=
  (inSigmaPAlt_and_or k h₁ h₂).2

/-- Bounded-length witness characterization of `InSigmaPAlt _ (k + 1)`. -/
theorem inSigmaPAlt_iff_le {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InSigmaPAlt ea (k + 1) L ↔
      ∃ (q : Polynomial ℕ) (S : Set (α × List Bool)),
        InSigmaPAlt (encodeProdList ea id) k Sᶜ ∧
        ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ (x, w) ∈ S := by
  let enc := encodeProdList ea (id : List Bool → List Bool)
  constructor
  · rintro ⟨q, S, hSc, hL⟩
    have _ : Finite αΓ := finite_left_of_sum (finite_of_inSigmaPAlt hSc)
    let EqLen : Set (α × List Bool) := {p | p.2.length = q.eval (ea p.1).length}
    have hEqP : InP enc EqLen := inP_iff.mpr
      ⟨fun p ↦ decide (p.2.length = q.eval (ea p.1).length), fun _ ↦ by simp [EqLen],
        peq (psnd.comp (computableInPolyTime_length _))
          (pfst.comp (computableInPolyTime_evalPoly_unary ea q))⟩
    have hS'c : InSigmaPAlt enc k (EqLen ∩ S)ᶜ := by
      rw [Set.compl_inter]; exact (InSigmaPAlt.of_inP k hEqP.compl).or hSc
    refine ⟨q, EqLen ∩ S, hS'c, fun x ↦ (hL x).trans ?_⟩
    exact ⟨fun ⟨w, hw, hS⟩ ↦ ⟨w, hw.le, hw, hS⟩, fun ⟨w, _, hw, hS⟩ ↦ ⟨w, hw, hS⟩⟩
  · rintro ⟨q, S, hSc, hL⟩
    have _ : Finite αΓ := finite_left_of_sum (finite_of_inSigmaPAlt hSc)
    have hk : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ firstTrueIdx p.2) :=
      psnd.comp pfirstTrueIdx
    have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
      psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
    let g : α × List Bool → α × List Bool :=
      fun p ↦ (p.1, (p.2.drop (firstTrueIdx p.2 + 1)).take p.2.length)
    let Valid : Set (α × List Bool) := {p | firstTrueIdx p.2 < p.2.length}
    have hValidP : InP enc Valid := inP_iff.mpr
      ⟨fun p ↦ decide (firstTrueIdx p.2 < p.2.length), fun _ ↦ by simp [Valid], plt hk hlenW⟩
    have hgP : ComputableInPolyTime enc enc g :=
      (pfst.prodMk (pslice psnd (hk.comp computableInPolyTime_succ_unary) hlenW)).of_eq
        fun _ ↦ rfl
    have hS'c : InSigmaPAlt enc k (Valid ∩ g ⁻¹' S)ᶜ := by
      rw [Set.compl_inter, ← Set.preimage_compl]
      exact (InSigmaPAlt.of_inP k hValidP.compl).or (hSc.of_manyOneReducible (mOne hgP))
    refine ⟨q + Polynomial.C 1, Valid ∩ g ⁻¹' S, hS'c, fun x ↦ (hL x).trans ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    set B := q.eval (ea x).length; constructor
    · rintro ⟨u, hu, huS⟩; let j := B - u.length
      refine ⟨List.replicate j false ++ true :: u, by simp [j]; omega,
        by simp [Valid, firstTrueIdx_replicate_false_cons_true, j], ?_⟩
      change (x, ((List.replicate j false ++ true :: u).drop
        (firstTrueIdx (List.replicate j false ++ true :: u) + 1)).take
          (List.replicate j false ++ true :: u).length) ∈ S
      rw [firstTrueIdx_replicate_false_cons_true]
      have hd : (List.replicate j false ++ true :: u).drop (j + 1) = u := by
        rw [List.drop_append, List.length_replicate, show j + 1 - j = 1 by omega,
          List.drop_eq_nil_of_le (by simp)]; rfl
      rw [hd, List.take_of_length_le (by simp; omega)]; exact huS
    · rintro ⟨w, hw, _, hwS⟩
      exact ⟨(w.drop (firstTrueIdx w + 1)).take w.length, by simp [hw], hwS⟩

/-- Existential witness absorption: prepending an existential fixed-length binary quantifier to a
`InSigmaPAlt _ (k + 1)` predicate remains in `InSigmaPAlt _ (k + 1)`. -/
theorem InSigmaPAlt.exists_bits {ea : α → List αΓ} {k : ℕ} {q : Polynomial ℕ}
    {S : Set (α × List Bool)} {L : Set α}
    (hS : InSigmaPAlt (encodeProdList ea id) (k + 1) S)
    (hL : ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ (x, w) ∈ S) :
    InSigmaPAlt ea (k + 1) L := by
  rcases hS with ⟨q₂, T, hTc, hST⟩
  have _ : Finite αΓ := finite_left_of_sum (finite_left_of_sum (finite_of_inSigmaPAlt hTc))
  let qU : Polynomial ℕ := q₂.comp (Polynomial.X + q)
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let unpack : α × List Bool → (α × List Bool) × List Bool := fun p ↦
    ((p.1, (p.2.drop 0).take (q.eval (ea p.1).length)),
      (p.2.drop (q.eval (ea p.1).length)).take (qU.eval (ea p.1).length))
  have hqP : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ q.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea q)
  have hqUP : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ qU.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea qU)
  have hunpackP : ComputableInPolyTime enc (encodeProdList enc id) unpack :=
    (pfst.prodMk (pslice psnd (pconst 0) hqP)).prodMk (pslice psnd hqP hqUP)
  refine ⟨q + qU, unpack ⁻¹' T,
    by rw [← Set.preimage_compl]; exact hTc.of_manyOneReducible (mOne hunpackP),
    fun x ↦ (hL x).trans ?_⟩
  simp only [Polynomial.eval_add]; constructor
  · rintro ⟨w, hw, hwS⟩; rcases (hST (x, w)).mp hwS with ⟨u, hu, huT⟩
    have hu' : u.length = qU.eval (ea x).length := by
      simpa [qU, length_encodeProdList, hw, Polynomial.eval_comp] using hu
    refine ⟨w ++ u, by simp [hw, hu'], ?_⟩
    change ((x, ((w ++ u).drop 0).take (q.eval (ea x).length)),
      ((w ++ u).drop (q.eval (ea x).length)).take (qU.eval (ea x).length)) ∈ T
    simpa [hw, ← hu'] using huT
  · rintro ⟨z, hz, hzT⟩
    let w := (z.drop 0).take (q.eval (ea x).length)
    let u := (z.drop (q.eval (ea x).length)).take (qU.eval (ea x).length)
    have hw : w.length = q.eval (ea x).length := by simp [w, hz]
    have hu : u.length = q₂.eval (encodeProdList ea id (x, w)).length := by
      simp [u, qU, hz, hw, Polynomial.eval_comp]
    exact ⟨w, hw, (hST (x, w)).mpr ⟨u, hu, hzT⟩⟩

private lemma InSigmaPAlt.exists_lt {ea : α → List αΓ} {k : ℕ} {B : Polynomial ℕ}
    {S : Set (α × ℕ)} {L : Set α}
    (hS : InSigmaPAlt (encodeProdList ea unaryUnit) k S)
    (hL : ∀ x, x ∈ L ↔ ∃ j < B.eval (ea x).length, (x, j) ∈ S) : InSigmaPAlt ea k L := by
  cases k with
  | zero =>
    rcases inP_iff.mp hS with ⟨d, hdS, hdP⟩
    have _ : Finite αΓ := finite_left_of_sum (finite_of_polyTime hdP)
    refine inP_iff.mpr ⟨fun x ↦ (List.range (B.eval (ea x).length)).any (fun j ↦ d (x, j)),
      fun x ↦ by rw [hL x]; simp [hdS], (computableInPolyTime_evalPoly_unary ea B).exists_lt hdP⟩
  | succ m =>
    have _ : Finite αΓ := finite_left_of_sum (finite_of_inSigmaPAlt hS)
    let enc := encodeProdList ea (id : List Bool → List Bool)
    let g : α × List Bool → α × ℕ := fun p ↦ (p.1, firstTrueIdx p.2)
    let LtB : Set (α × List Bool) := {p | firstTrueIdx p.2 < B.eval (ea p.1).length}
    have hLtP : InP enc LtB := inP_iff.mpr
      ⟨fun p ↦ decide (firstTrueIdx p.2 < B.eval (ea p.1).length),
        fun _ ↦ by simp [LtB], plt (psnd.comp pfirstTrueIdx)
          (pfst.comp (computableInPolyTime_evalPoly_unary ea B))⟩
    have hR : InSigmaPAlt enc (m + 1) (LtB ∩ g ⁻¹' S) :=
      (InSigmaPAlt.of_inP (m + 1) hLtP).and
        (hS.of_manyOneReducible (mOne (pfst.prodMk (psnd.comp pfirstTrueIdx))))
    refine InSigmaPAlt.exists_bits (q := B) hR fun x ↦ (hL x).trans ?_
    constructor
    · rintro ⟨j, hj, hjS⟩
      refine ⟨List.replicate j false ++ true :: List.replicate (B.eval (ea x).length - 1 - j) false,
        by simp; omega, by simp [LtB, firstTrueIdx_replicate_false_cons_true, hj], ?_⟩
      simpa [g, firstTrueIdx_replicate_false_cons_true] using hjS
    · rintro ⟨w, _, hlt, hwS⟩; exact ⟨firstTrueIdx w, hlt, hwS⟩

/-- Bounded universal Skolemization inside `InSigmaPAlt _ (k + 1)`: a polynomially bounded
universal quantifier `∀ j < B.eval (ea x).length` over a `InSigmaPAlt _ (k + 1)` predicate is
absorbed into `InSigmaPAlt _ (k + 1)` by packing `B` fixed-width witness slices. -/
theorem InSigmaPAlt.forall_lt {ea : α → List αΓ} {k : ℕ} {B : Polynomial ℕ}
    {S : Set (α × ℕ)} {L : Set α}
    (hS : InSigmaPAlt (encodeProdList ea unaryUnit) (k + 1) S)
    (hL : ∀ x, x ∈ L ↔ ∀ j < B.eval (ea x).length, (x, j) ∈ S) :
    InSigmaPAlt ea (k + 1) L := by
  rcases hS with ⟨q, T, hTc, hST⟩
  have _ : Finite αΓ := finite_left_of_sum (finite_left_of_sum (finite_of_inSigmaPAlt hTc))
  let W : Polynomial ℕ := q.comp (Polynomial.X + B)
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let slice (x : α) (U : List Bool) (j : ℕ) : List Bool :=
    (U.drop (j * W.eval (ea x).length)).take (q.eval ((ea x).length + j))
  let g : (α × List Bool) × ℕ → (α × ℕ) × List Bool := fun p ↦ ((p.1.1, p.2), slice p.1.1 p.1.2 p.2)
  have hgP : ComputableInPolyTime encU (encodeProdList (encodeProdList ea unaryUnit) id) g := by
    have hp1 : ComputableInPolyTime encU ea (fun p : (α × List Bool) × ℕ ↦ p.1.1) :=
      pfst.comp pfst
    have hxlen : ComputableInPolyTime encU unaryUnit
        (fun p : (α × List Bool) × ℕ ↦ (ea p.1.1).length) :=
      hp1.comp (computableInPolyTime_length ea)
    have hstart := pmul psnd (hp1.comp (computableInPolyTime_evalPoly_unary ea W))
    have hlen := (padd hxlen psnd).comp (pevalPoly_unary q)
    exact (hp1.prodMk psnd).prodMk (pslice (pfst.comp psnd) hstart hlen)
  let S' : Set (α × List Bool) :=
    {p | ∀ j < B.eval (ea p.1).length, ((p.1, j), slice p.1 p.2 j) ∈ T}
  have hS'c : InSigmaPAlt enc k S'ᶜ := by
    let LtB : Set ((α × List Bool) × ℕ) := {p | p.2 < B.eval (ea p.1.1).length}
    have hLtP : InP encU LtB := inP_iff.mpr
      ⟨fun p ↦ decide (p.2 < B.eval (ea p.1.1).length), fun _ ↦ by simp [LtB],
        plt psnd ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea B))⟩
    have hBad : InSigmaPAlt encU k (LtB ∩ g ⁻¹' Tᶜ) :=
      (InSigmaPAlt.of_inP k hLtP).and (hTc.of_manyOneReducible (mOne hgP))
    refine InSigmaPAlt.exists_lt (B := B) hBad fun ⟨x, U⟩ ↦ ?_
    have hBmono : B.eval (ea x).length ≤ B.eval (enc (x, U)).length :=
      B.monotone_eval_nat (by simp [enc])
    simp only [Set.mem_compl_iff, S', Set.mem_ofPred_eq, not_forall, exists_prop, Set.mem_inter_iff,
      LtB, Set.mem_preimage, g]
    exact ⟨fun ⟨j, hj, hT⟩ ↦ ⟨j, lt_of_lt_of_le hj hBmono, hj, hT⟩,
      fun ⟨j, _, hj, hT⟩ ↦ ⟨j, hj, hT⟩⟩
  refine ⟨B * W, S', hS'c, fun x ↦ (hL x).trans ?_⟩
  set Bv := B.eval (ea x).length; set Wv := W.eval (ea x).length
  have hqle : ∀ j < Bv, q.eval ((ea x).length + j) ≤ Wv := fun j hj ↦ by
    simp only [Wv, W, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    exact q.monotone_eval_nat (by omega)
  simp only [Polynomial.eval_mul]; constructor
  · intro hall
    have hex : ∀ j, j < Bv → ∃ w : List Bool, w.length = q.eval ((ea x).length + j) ∧
        ((x, j), w) ∈ T := fun j hj ↦ by
      simpa [length_encodeProdList, length_unaryUnit] using (hST (x, j)).mp (hall j hj)
    classical
    let slot : ℕ → List Bool := fun j ↦
      if hj : j < Bv then
        let w := Classical.choose (hex j hj)
        w ++ List.replicate (Wv - w.length) false
      else List.replicate Wv false
    have hslot_len : ∀ j < Bv, (slot j).length = Wv := fun j hj ↦ by
      have hw := (Classical.choose_spec (hex j hj)).1; have hle := hqle j hj
      simp only [slot, dite_eq_left hj, List.length_append, List.length_replicate]; omega
    let U := (List.range Bv).flatMap slot
    refine ⟨U, flatMap_range_fixedWidth_length Bv Wv slot hslot_len, fun j hj ↦ ?_⟩
    have hj' : j < Bv := hj
    have hdt := flatMap_range_fixedWidth_drop_take Bv Wv slot hslot_len hj'
    have htake : slice x U j = (slot j).take (q.eval ((ea x).length + j)) := by
      simp only [slice, U, ← hdt, Wv, List.take_take, Nat.min_eq_left (hqle j hj')]
    have hw := (Classical.choose_spec (hex j hj')).1
    have hslotj : slot j = Classical.choose (hex j hj') ++
        List.replicate (Wv - (Classical.choose (hex j hj')).length) false := by
      simp [slot, hj']
    have hsw : (slot j).take (q.eval ((ea x).length + j)) = Classical.choose (hex j hj') := by
      rw [hslotj, List.take_append, hw, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le hw.le]
    rw [htake, hsw]; exact (Classical.choose_spec (hex j hj')).2
  · rintro ⟨U, hU, hUT⟩ j hj
    have hj' : j < Bv := hj
    have hlen_s : (slice x U j).length = q.eval (encodeProdList ea unaryUnit (x, j)).length := by
      have hmul : (j + 1) * Wv ≤ Bv * Wv := Nat.mul_le_mul_right Wv (by omega)
      have hle := hqle j hj'
      simp only [slice, length_encodeProdList, length_unaryUnit, List.length_take, List.length_drop,
        hU]
      change min (q.eval ((ea x).length + j)) (Bv * Wv - j * Wv) = q.eval ((ea x).length + j)
      rw [Nat.add_one_mul] at hmul; omega
    exact (hST (x, j)).mpr ⟨slice x U j, hlen_s, hUT j hj⟩

end AltClosure

/-! ### Section 4: Alphabet-to-Binary Pushforward -/

section BoolPushforward
variable {α αΓ : Type}

private lemma exists_bool_retract (αΓ : Type) [Finite αΓ] :
    ∃ (enc : List αΓ → List Bool) (dec : List Bool → List αΓ),
      ComputableInPolyTime (id : List αΓ → List αΓ) (id : List Bool → List Bool) enc ∧
      ComputableInPolyTime (id : List Bool → List Bool) (id : List αΓ → List αΓ) dec ∧
      ∀ u : List αΓ, dec (enc u) = u := by
  by_cases hne : Nonempty αΓ
  · have _ : Fintype αΓ := Fintype.ofFinite αΓ
    let e : αΓ ≃ Fin (Fintype.card αΓ) := Fintype.equivFin αΓ
    let a₀ : αΓ := Classical.choice hne
    exact ⟨encodeUnary e, fun w ↦ decodeUnaryAux e a₀ w 0,
      computableInPolyTime_iff.mpr ⟨encodeUnaryTM2 e⟩,
      computableInPolyTime_iff.mpr ⟨decodeUnaryTM2 e a₀⟩,
      decodeUnary_encodeUnary e a₀⟩
  · have hEmpty : IsEmpty αΓ := not_nonempty_iff.mp hne
    refine ⟨fun _ ↦ [], fun _ ↦ [], pconst [], pconst [], fun u ↦ ?_⟩
    cases u with | nil => rfl | cons a _ => exact hEmpty.elim a

private lemma InP.exists_list_decider {ea : α → List αΓ} {L : Set α} (hL : InP ea L) :
    ∃ B : Set (List αΓ), InP (id : List αΓ → List αΓ) B ∧ ∀ x, x ∈ L ↔ ea x ∈ B := by
  rcases inP_iff.mp hL with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨M⟩
  let _ := M.tm.Γk₀Fin; have _ : Finite αΓ := Finite.of_equiv _ M.inputAlphabet
  let dList : List αΓ → Bool := fun u ↦
    runClockedCfg M.tm M.outputAlphabet (M.time.eval u.length)
      (initList M.tm (u.map M.inputAlphabet.invFun))
  have hdListP : ComputableInPolyTime (id : List αΓ → List αΓ) encodeBool dList :=
    ((computableInPolyTime_map M.inputAlphabet.invFun).prodMk
      (computableInPolyTime_evalPoly_unary (id : List αΓ → List αΓ) M.time)).comp
        (computableInPolyTime_iff.mpr ⟨clockedSimTM2 M.tm M.outputAlphabet⟩)
  refine ⟨{u | dList u = true}, InP.of_bool_computableInPolyTime dList hdListP, fun x ↦ ?_⟩
  have hout := M.outputsFun x
  have hrun := runClockedCfg_of_iterate M.tm M.outputAlphabet hout.steps
    (M.time.eval (ea x).length) hout.steps_le_m hout.evals_in_steps
  have hdx : dList (ea x) = d x := by
    simpa [dList, haltList, encodeBool, Equiv.invFun_as_coe] using hrun
  simp [hdL x, hdx]

private lemma InSigmaPAlt.exists_list_pullback {ea : α → List αΓ} {k : ℕ} {L : Set α}
    (hL : InSigmaPAlt ea k L) :
    ∃ B : Set (List αΓ), InSigmaPAlt (id : List αΓ → List αΓ) k B ∧ ∀ x, x ∈ L ↔ ea x ∈ B := by
  induction k generalizing α αΓ with
  | zero => exact InP.exists_list_decider hL
  | succ k ih =>
    rcases hL with ⟨q, S, hSc, hL⟩; rcases ih hSc with ⟨B', hB', hSB'⟩
    have _ : Finite αΓ := finite_left_of_sum (finite_of_inSigmaPAlt hB')
    let pairEnc : List αΓ × List Bool → List (αΓ ⊕ Bool) :=
      encodeProdList (id : List αΓ → List αΓ) (id : List Bool → List Bool)
    have hpairP : ComputableInPolyTime (encodeProdList (id : List αΓ → List αΓ) id)
        (id : List (αΓ ⊕ Bool) → List (αΓ ⊕ Bool)) pairEnc :=
      (computableInPolyTime_id (id : List (αΓ ⊕ Bool) → List (αΓ ⊕ Bool))).reencode fun _ ↦ rfl
    let SB : Set (List αΓ × List Bool) := pairEnc ⁻¹' B'ᶜ
    have hSBc : InSigmaPAlt (encodeProdList (id : List αΓ → List αΓ) id) k SBᶜ := by
      rw [show SBᶜ = pairEnc ⁻¹' B' by simp [SB]]
      exact hB'.of_manyOneReducible (mOne hpairP)
    refine ⟨{u | ∃ w : List Bool, w.length = q.eval u.length ∧ (u, w) ∈ SB},
      ⟨q, SB, hSBc, fun _ ↦ Iff.rfl⟩, fun x ↦ (hL x).trans ?_⟩
    exact exists_congr fun w ↦ and_congr_right fun _ ↦ by
      have h := hSB' (x, w)
      simp only [Set.mem_compl_iff, encodeProdList_def, id_eq] at h
      simp [SB, pairEnc, encodeProdList_def, ← h]

/-- Alphabet-to-binary pushforward for `InP`: every language in `InP ea` reduces in polynomial time
to a binary language in `InP id`. -/
theorem InP.exists_bool_pushforward {ea : α → List αΓ} {L : Set α} (hL : InP ea L) :
    ∃ (enc : α → List Bool) (B : Set (List Bool)),
      ComputableInPolyTime ea (id : List Bool → List Bool) enc ∧
      InP (id : List Bool → List Bool) B ∧ ∀ x, x ∈ L ↔ enc x ∈ B := by
  have _ : Finite αΓ := finite_of_inP hL
  rcases hL.exists_list_decider with ⟨BL, hBL, hLBL⟩
  rcases exists_bool_retract αΓ with ⟨encΓ, decΓ, hencΓ, hdecΓ, hinv⟩
  exact ⟨encΓ ∘ ea, decΓ ⁻¹' BL, hencΓ.reencode fun _ ↦ rfl,
    hBL.of_manyOneReducible (mOne hdecΓ), fun x ↦ by simp [hLBL x, hinv (ea x)]⟩

/-- Alphabet-to-binary pushforward for `InSigmaPAlt`: every language in `InSigmaPAlt ea k` reduces
in polynomial time to a binary language in `InSigmaPAlt id k`. -/
theorem InSigmaPAlt.exists_bool_pushforward {ea : α → List αΓ} {k : ℕ} {L : Set α}
    (hL : InSigmaPAlt ea k L) :
    ∃ (enc : α → List Bool) (B : Set (List Bool)),
      ComputableInPolyTime ea (id : List Bool → List Bool) enc ∧
      InSigmaPAlt (id : List Bool → List Bool) k B ∧ ∀ x, x ∈ L ↔ enc x ∈ B := by
  have _ : Finite αΓ := finite_of_inSigmaPAlt hL
  rcases hL.exists_list_pullback with ⟨BL, hBL, hLBL⟩
  rcases exists_bool_retract αΓ with ⟨encΓ, decΓ, hencΓ, hdecΓ, hinv⟩
  exact ⟨encΓ ∘ ea, decΓ ⁻¹' BL, hencΓ.reencode fun _ ↦ rfl,
    hBL.of_manyOneReducible (mOne hdecΓ), fun x ↦ by simp [hLBL x, hinv (ea x)]⟩

end BoolPushforward

/-! ### Section 5: Stockmeyer's Equivalence Theorem and Polynomial Hierarchy Bridges -/

section StockmeyerMain
variable {α αΓ : Type}

private lemma InSigmaPAlt.of_inPiPAlt {ea : α → List αΓ} {k : ℕ} {L : Set α}
    (hL : InPiPAlt ea k L) : InSigmaPAlt ea (k + 1) L := by
  have _ : Finite αΓ := finite_of_inSigmaPAlt hL
  exact ⟨0, Prod.fst ⁻¹' L, by rw [← Set.preimage_compl]; exact hL.of_manyOneReducible (mOne pfst),
    fun x ↦ ⟨fun hx ↦ ⟨[], by simp, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩⟩

/-- Stockmeyer's theorem: the recursive oracle polynomial hierarchy `InSigmaP` coincides at every
level `k : ℕ` with the alternating bounded-quantifier hierarchy `InSigmaPAlt`. -/
theorem inSigmaP_iff_inSigmaPAlt {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InSigmaP ea k L ↔ InSigmaPAlt ea k L := by
  induction k generalizing α αΓ with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · rintro ⟨A, hA_sig, qW, V, hVO, hVL⟩
      have hA_alt : InSigmaPAlt (id : List Bool → List Bool) k A := ih.mp hA_sig
      rcases exists_bool_transcript_verifier hVO with ⟨qT, qQ, qL, Vtr, hVtr, _, htr⟩
      have _ : Finite αΓ := finite_left_of_sum (finite_left_of_sum (finite_of_polyTime hVtr))
      let enc1 := encodeProdList ea (id : List Bool → List Bool)
      let enc2 := encodeProdList enc1 (id : List Bool → List Bool)
      let enc2U := encodeProdList enc2 unaryUnit
      have hLver : InSigmaPAlt enc2 (k + 1) {p | Vtr p = true} :=
        InSigmaPAlt.of_inP (k + 1) (InP.of_bool_computableInPolyTime Vtr hVtr)
      have hansP := computableInPolyTime_extractTranscriptAns enc1 qL
      have hqryP := computableInPolyTime_extractTranscriptQuery enc1 qL
      have hltQ := plt (ea := enc2U) psnd
        ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary enc1 qQ))
      let Lpos : Set ((α × List Bool) × List Bool) :=
        {p | ∀ j < qQ.eval (enc1 p.1).length,
          extractTranscriptAns (qL.eval (enc1 p.1).length) p.2 j = true →
          extractTranscriptQuery (qL.eval (enc1 p.1).length) p.2 j ∈ A}
      have hLpos : InSigmaPAlt enc2 (k + 1) Lpos := by
        let G : Set (((α × List Bool) × List Bool) × ℕ) :=
          {q | !(decide (q.2 < qQ.eval (enc1 q.1.1).length) &&
            extractTranscriptAns (qL.eval (enc1 q.1.1).length) q.1.2 q.2) = true}
        have hSpos : InSigmaPAlt enc2U (k + 1)
            (G ∪ {q | extractTranscriptQuery (qL.eval (enc1 q.1.1).length) q.1.2 q.2 ∈ A}) :=
          (InSigmaPAlt.of_inP (k + 1) (InP.of_bool_computableInPolyTime _ (hltQ.and hansP).not)).or
            ((hA_alt.mono (Nat.le_succ k)).of_manyOneReducible (mOne hqryP))
        refine InSigmaPAlt.forall_lt (B := qQ) hSpos fun p ↦ ?_
        have hQmono : qQ.eval (enc1 p.1).length ≤ qQ.eval (enc2 p).length :=
          qQ.monotone_eval_nat (by simp [enc2, length_encodeProdList])
        simp only [Lpos, Set.mem_ofPred_eq, Set.mem_union, G, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_true]
        refine ⟨fun h j _ ↦ ?_, fun h j hj ha ↦ ?_⟩
        · by_cases hj' : j < qQ.eval (enc1 p.1).length
          · cases ha : extractTranscriptAns (qL.eval (enc1 p.1).length) p.2 j
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (h j hj' ha)
          · exact Or.inl (Or.inl hj')
        · rcases h j (lt_of_lt_of_le hj hQmono) with (hnj | hfa) | hmem
          · exact (hnj hj).elim
          · rw [ha] at hfa; cases hfa
          · exact hmem
      let Lneg : Set ((α × List Bool) × List Bool) :=
        {p | ∀ j < qQ.eval (enc1 p.1).length,
          extractTranscriptAns (qL.eval (enc1 p.1).length) p.2 j = false →
          extractTranscriptQuery (qL.eval (enc1 p.1).length) p.2 j ∉ A}
      have hLneg : InSigmaPAlt enc2 (k + 1) Lneg := by
        apply InSigmaPAlt.of_inPiPAlt
        let Bcond : Set (((α × List Bool) × List Bool) × ℕ) :=
          {q | (decide (q.2 < qQ.eval (enc1 q.1.1).length) &&
            !(extractTranscriptAns (qL.eval (enc1 q.1.1).length) q.1.2 q.2)) = true}
        have hSneg : InSigmaPAlt enc2U k
            (Bcond ∩ {q | extractTranscriptQuery (qL.eval (enc1 q.1.1).length) q.1.2 q.2 ∈ A}) :=
          (InSigmaPAlt.of_inP k (InP.of_bool_computableInPolyTime _ (hltQ.and hansP.not))).and
            (hA_alt.of_manyOneReducible (mOne hqryP))
        refine InSigmaPAlt.exists_lt (B := qQ) hSneg fun p ↦ ?_
        have hQmono : qQ.eval (enc1 p.1).length ≤ qQ.eval (enc2 p).length :=
          qQ.monotone_eval_nat (by simp [enc2, length_encodeProdList])
        simp only [Set.mem_compl_iff, Lneg, Set.mem_ofPred_eq, not_forall, not_not, exists_prop,
          Set.mem_inter_iff, Bcond, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨fun ⟨j, hj, hf, hA⟩ ↦ ⟨j, lt_of_lt_of_le hj hQmono, ⟨hj, hf⟩, hA⟩,
          fun ⟨j, _, ⟨hj, hf⟩, hA⟩ ↦ ⟨j, hj, hf, hA⟩⟩
      have hLw : InSigmaPAlt enc1 (k + 1) {p : α × List Bool | V p = true} := by
        refine InSigmaPAlt.exists_bits (q := qT) ((hLver.and hLpos).and hLneg) fun p ↦
          (htr p).trans (exists_congr fun t ↦ and_congr_right fun _ ↦ ?_)
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Lpos, Lneg]
        refine ⟨fun ⟨hV, hO⟩ ↦ ⟨⟨hV, fun j hj ha ↦ setOracle_eq_true_iff.mp ((hO j hj).trans ha)⟩,
          fun j hj hf ↦ setOracle_eq_false_iff.mp ((hO j hj).trans hf)⟩,
          fun ⟨⟨hV, hpos⟩, hneg⟩ ↦ ⟨hV, fun j hj ↦ ?_⟩⟩
        cases ha : extractTranscriptAns (qL.eval (enc1 p).length) t j
        · exact setOracle_eq_false_iff.mpr (hneg j hj ha)
        · exact setOracle_eq_true_iff.mpr (hpos j hj ha)
      exact InSigmaPAlt.exists_bits (q := qW) hLw hVL
    · rintro ⟨q, S, hSc, hL⟩
      rcases hSc.exists_bool_pushforward with ⟨enc, B, henc, hBalt, hBS⟩
      refine ⟨B, ih.mpr hBalt, q, fun p ↦ !(setOracle B (enc p)),
        ((henc.toOracle (setOracle B)).comp (OracleComputableInPolyTime.singleQuery _)).not,
        fun x ↦ (hL x).trans (exists_congr fun w ↦ and_congr_right fun _ ↦ ?_)⟩
      have h := hBS (x, w); simp only [Set.mem_compl_iff] at h; simp [← h]

/-- Stockmeyer's theorem for universal levels: `InPiP ea k L ↔ InPiPAlt ea k L`. -/
theorem inPiP_iff_inPiPAlt {ea : α → List αΓ} {k : ℕ} {L : Set α} :
    InPiP ea k L ↔ InPiPAlt ea k L :=
  inSigmaP_iff_inSigmaPAlt

/-- Exact coincidence of the second level `InSigmaP ea 2` with `PolynomialHierarchy.InSigma2P`. -/
theorem inSigmaP_two_iff_inSigma2P {ea : α → List αΓ} {L : Set α} :
    InSigmaP ea 2 L ↔ InSigma2P ea L := by
  rw [inSigmaP_iff_inSigmaPAlt, inSigmaPAlt_iff_le, inSigma2P_iff]
  let enc1 := encodeProdList ea (id : List Bool → List Bool)
  let enc2 := encodeProdList enc1 (id : List Bool → List Bool)
  constructor
  · rintro ⟨q₁, S, hSc, hL⟩
    rcases inSigmaPAlt_iff_le.mp hSc with ⟨q₂, T, hTcP, hST⟩
    rcases inP_iff.mp hTcP with ⟨d, hdT, hdP⟩
    have _ : Finite αΓ := finite_left_of_sum (finite_left_of_sum (finite_of_polyTime hdP))
    have hle := ple (ea := enc2) (psnd.comp (computableInPolyTime_length _))
      (pfst.comp (computableInPolyTime_evalPoly_unary enc1 q₂))
    let q₂' : Polynomial ℕ := q₂.comp (Polynomial.X + q₁)
    refine ⟨q₁, q₂', fun p ↦ !(decide (p.2.length ≤ q₂.eval (enc1 p.1).length)) || d p,
      hle.not.or hdP, fun x ↦ (hL x).trans (exists_congr fun u ↦ and_congr_right fun hu ↦ ?_)⟩
    have hq2le : q₂.eval (enc1 (x, u)).length ≤ q₂'.eval (ea x).length := by
      simp only [q₂', enc1, length_encodeProdList, id_eq, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X]; exact q₂.monotone_eval_nat (by omega)
    have hSu : (x, u) ∈ S ↔ ∀ v : List Bool, v.length ≤ q₂.eval (enc1 (x, u)).length →
        d ((x, u), v) = true := by
      have h := hST (x, u); simp only [Set.mem_compl_iff] at h
      rw [show ((x, u) ∈ S) ↔ ¬ ((x, u) ∉ S) from not_not.symm, h]; push Not
      exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ hdT ((x, u), v)
    rw [hSu]; constructor
    · intro hall v _; by_cases hv : v.length ≤ q₂.eval (enc1 (x, u)).length <;> simp [hv, hall]
    · intro hall v hv; simpa [hv] using hall v (hv.trans hq2le)
  · rintro ⟨q₁, q₂, V, hVP, hVL⟩
    have _ : Finite αΓ := finite_left_of_sum (finite_left_of_sum (finite_of_polyTime hVP))
    let S : Set (α × List Bool) :=
      {p | ∀ v : List Bool, v.length ≤ q₂.eval (ea p.1).length → V (p, v) = true}
    let T : Set ((α × List Bool) × List Bool) :=
      {p | p.2.length ≤ q₂.eval (ea p.1.1).length ∧ V p = false}
    have hle := ple (ea := enc2) (psnd.comp (computableInPolyTime_length _))
      ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea q₂))
    have hTcP : InP enc2 Tᶜ := inP_iff.mpr
      ⟨fun p ↦ !(decide (p.2.length ≤ q₂.eval (ea p.1.1).length)) || V p, fun p ↦ by
        simp only [Set.mem_compl_iff, T, Set.mem_ofPred_eq, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, not_and, Bool.eq_false_iff, not_not, or_iff_not_imp_left],
        hle.not.or hVP⟩
    have hSc : InSigmaPAlt enc1 1 Sᶜ := by
      refine inSigmaPAlt_iff_le.mpr ⟨q₂, T, hTcP, fun ⟨x, u⟩ ↦ ?_⟩
      have hq2le : q₂.eval (ea x).length ≤ q₂.eval (enc1 (x, u)).length :=
        q₂.monotone_eval_nat (by simp [enc1])
      simp only [Set.mem_compl_iff, S, Set.mem_ofPred_eq, not_forall, exists_prop, T,
        Bool.not_eq_true]
      exact ⟨fun ⟨v, hv, hV⟩ ↦ ⟨v, hv.trans hq2le, hv, hV⟩, fun ⟨v, _, hv, hV⟩ ↦ ⟨v, hv, hV⟩⟩
    exact ⟨q₁, S, hSc, hVL⟩

/-- Relativized characterization $\mathrm{NP}^{\mathrm{coNP}} = \Sigma_2^{\mathrm{p}}$. -/
theorem inNPOracleClass_coNP_iff_inSigmaP_two {ea : α → List αΓ} {L : Set α} :
    InNPOracleClass ea {A : Set (List Bool) | InCoNP (id : List Bool → List Bool) A} L ↔
      InSigmaP ea 2 L := by
  constructor
  · rintro ⟨A, hA, hL⟩
    exact ⟨Aᶜ, inSigmaP_one_iff_inNP.mpr (inCoNP_iff_compl_inNP.mp hA), hL.compl_oracle⟩
  · rintro ⟨A, hA, hL⟩
    refine ⟨Aᶜ, inCoNP_iff_compl_inNP.mpr ?_, hL.compl_oracle⟩
    rw [compl_compl]; exact inSigmaP_one_iff_inNP.mp hA

/-- Non-vacuity witness: at every level `k : ℕ`, there exists a nontrivial binary language in
`InSigmaPAlt id k` separating `[true]` from `[]`. -/
theorem exists_inSigmaPAlt_witness (k : ℕ) :
    ∃ L : Set (List Bool),
      InSigmaPAlt (id : List Bool → List Bool) k L ∧ [true] ∈ L ∧ [] ∉ L := by
  have hP : InP (id : List Bool → List Bool) {w : List Bool | w.length = 1} := inP_iff.mpr
    ⟨fun w ↦ decide (w.length = 1), fun _ ↦ by simp,
      peq (computableInPolyTime_length (id : List Bool → List Bool)) (pconst 1)⟩
  exact ⟨{w : List Bool | w.length = 1}, InSigmaPAlt.of_inP k hP, rfl, by simp⟩

end StockmeyerMain
end Computability
