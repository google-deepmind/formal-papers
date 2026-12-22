module

public import PaperLib.Computability.Complexity.ApproximateCounting.Composition
public import PaperLib.Computability.Complexity.RPCollapse

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.Computability.Complexity.CookLevin.ParsimoniousPolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Downward Closure of `FPRAS` under `AP`-Reductions and Complexity Collapses

Establishes downward closure of `PromiseFPRAS` and `FPRAS` under approximation-preserving (`AP`)
reductions, `#P`-AP-hardness transfer from `#3SAT` (`sharpThreeSAT`), and the complexity collapses
`RP = NP` (randomized) and `P = NP` (deterministic) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Closure of `PromiseFPRAS` (`PromiseAPReducible.mem_PromiseFPRAS`)**: deduced by composing
   `(PA, f) ≤_AP (PB, g)` with the zero-query `AP`-reduction from any `PromiseFPRAS` problem to the
   constant-zero counting problem on `Unit`.
2. **Cook–Levin `#P`-AP Hardness (`sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible`)**:
   `sharpThreeSAT ≤_AP (PB, g)` implies `#P`-AP hardness via
   `Computability.polyTimeParsimonious_of_inSharpP_threeSAT`.
3. **Complexity Collapses**:
   * `sat_mem_BPP_of_sharpSAT_mem_FPRAS`: `sharpThreeSAT ∈ FPRAS encThreeSAT` implies
     `threeSATLanguage ∈ BPP encThreeSAT`.
   * `rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS`: if `(PB, g)` is `#P`-hard under
     `AP`-reductions and admits a `PromiseFPRAS`, then `RP enc = NP enc` for every encoding `enc`.
   * `p_eq_np_of_sharpSAT_mem_FPTAS`: if `sharpThreeSAT ∈ FPTAS encThreeSAT`, then
     `{S | InP enc S} = NP enc` for every encoding `enc`.

## Main results

* `PaperLib.Computability.PromiseAPReducible.mem_PromiseFPRAS`,
  `PaperLib.Computability.APReducible.mem_FPRAS`.
* `PaperLib.Computability.SharpPHardPromiseAP.trans`,
  `PaperLib.Computability.sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible`.
* `PaperLib.Computability.sat_mem_BPP_of_sharpSAT_mem_FPRAS`,
  `PaperLib.Computability.rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS`,
  `PaperLib.Computability.p_eq_np_of_sharpSAT_mem_FPTAS`.

## References

* Martin Dyer, Leslie Ann Goldberg, Catherine Greenhill, and Mark Jerrum, *The relative complexity
  of approximate counting problems*, Algorithmica 38(3):471–500, 2004,
  doi:10.1007/s00453-003-1073-y, Lemma 1 & Section 2.
* Rajeev Motwani and Prabhakar Raghavan, *Randomized Algorithms*, Cambridge University Press,
  1995, ISBN 978-0-521-47465-8, Exercise 1.15 & Chapter 11.
-/

public section

namespace PaperLib.Computability

open _root_.Computability ApproximateCounting PolyCombinators
open scoped ENNReal

/-- Exact number of satisfying truth assignments of a 3-SAT instance `Φ`. -/
@[expose] def sharpThreeSAT (Φ : ThreeSATInstance) : ℕ :=
  (Finset.univ.filter fun τ : Fin Φ.numVars → Bool ↦ ∀ c ∈ Φ.clauses, c.Satisfies τ).card

private lemma sharpThreeSAT_eq_natCard (Φ : ThreeSATInstance) :
    sharpThreeSAT Φ = Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ} :=
  (Nat.subtype_card _ fun _ ↦ by simp).symm

private lemma sharpThreeSAT_pos_iff {Φ : ThreeSATInstance} :
    0 < sharpThreeSAT Φ ↔ Φ ∈ threeSATLanguage := by
  simp [sharpThreeSAT, threeSATLanguage, Finset.card_pos, Finset.Nonempty,
    ThreeSATInstance.isSatisfiable_iff]

private def threeSATVerifierCollapse (p : ThreeSATInstance × List Bool) : Bool :=
  decide (p.2.length = p.1.numVars) &&
    (List.range p.1.clauses.length).all fun j ↦
      (p.2.getD (clauseLit1Var p.1 j) false == clauseLit1Pol p.1 j) ||
      (p.2.getD (clauseLit2Var p.1 j) false == clauseLit2Pol p.1 j) ||
      (p.2.getD (clauseLit3Var p.1 j) false == clauseLit3Pol p.1 j)

private lemma threeSATVerifierCollapse_eq_true_iff (Φ : ThreeSATInstance) (w : List Bool) :
    threeSATVerifierCollapse (Φ, w) = true ↔
      w.length = Φ.numVars ∧ ∀ c ∈ Φ.clauses, c.Satisfies (fun v ↦ w.getD v.val false) := by
  simp only [threeSATVerifierCollapse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq]
  refine and_congr_right' ⟨fun h c hc ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' := h j hj
    simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] at hj'
    exact ThreeSATClause.satisfies_iff.mpr (hj'.elim (Or.imp id Or.inl) (Or.inr ∘ Or.inr))
  · simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj]
    exact (ThreeSATClause.satisfies_iff.mp (h (Φ.clauses[j]'hj) (List.getElem_mem hj))).elim
      (Or.inl ∘ Or.inl) (Or.imp Or.inr id)

private theorem sharpThreeSAT_inSharpP : InSharpP encThreeSAT sharpThreeSAT := by
  let enc := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  have hΦj : ComputableInPolyTime encJ (encodeProdList encodeThreeSAT unaryUnit)
      (fun q ↦ (q.1.1, q.2)) := (pfst.comp pfst).prodMk psnd
  have hw : ComputableInPolyTime encJ (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hV : ComputableInPolyTime enc encodeBool threeSATVerifierCollapse :=
    (peq (psnd.comp (computableInPolyTime_length _))
      (pfst.comp computableInPolyTime_numVars_threeSAT)).and <|
      (pfst.comp computableInPolyTime_numClauses_threeSAT).forall_lt <|
        (((pget_d hw (hΦj.comp computableInPolyTime_clauseLit1Var)).beq_bool
            (hΦj.comp computableInPolyTime_clauseLit1Pol)).or
          ((pget_d hw (hΦj.comp computableInPolyTime_clauseLit2Var)).beq_bool
            (hΦj.comp computableInPolyTime_clauseLit2Pol))).or
        ((pget_d hw (hΦj.comp computableInPolyTime_clauseLit3Var)).beq_bool
          (hΦj.comp computableInPolyTime_clauseLit3Pol))
  refine inSharpP_iff_natCard.mpr ⟨Polynomial.X, threeSATVerifierCollapse, hV, fun Φ ↦ ?_⟩
  rw [sharpThreeSAT_eq_natCard]
  refine Nat.card_congr
    { toFun := fun ⟨τ, hτ⟩ ↦ ⟨List.ofFn τ,
        by simpa [Polynomial.eval_X, encThreeSAT_apply] using le_length_encodeThreeSAT Φ,
        (threeSATVerifierCollapse_eq_true_iff Φ (List.ofFn τ)).mpr
          ⟨List.length_ofFn, fun c hc ↦ ?_⟩⟩
      invFun := fun ⟨w, _, hw⟩ ↦ ⟨fun v ↦ w.getD v.val false,
        ((threeSATVerifierCollapse_eq_true_iff Φ w).mp hw).2⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext <| funext fun v ↦ by simp [List.getD_eq_getElem?_getD]
      right_inv := fun ⟨w, _, hw⟩ ↦ Subtype.ext <| List.ext_getElem
        (by simp [((threeSATVerifierCollapse_eq_true_iff Φ w).mp hw).1]) fun i _ hi2 ↦ by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] }
  rw [show (fun v : Fin Φ.numVars ↦ (List.ofFn τ).getD v.val false) = τ from
    funext fun v ↦ by simp [List.getD_eq_getElem?_getD]]
  exact hτ c hc

private lemma approxWithin_zero_num {p num den : ℕ} (h : ApproxWithin 0 p num den) : num = 0 := by
  rcases h with ⟨hden, hle⟩
  simp only [Nat.cast_zero, sub_zero, zero_div] at hle
  have hdiv0 : (num : ℝ) / (den : ℝ) = 0 := abs_nonpos_iff.mp hle
  have hden0 : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hnum0 : (num : ℝ) = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hden0
  exact_mod_cast hnum0

private lemma headD_encPair_encNat (out : ℕ × ℕ) :
    (encPair encNat encNat out).headD false = decide (0 < out.1) := by
  rcases out with ⟨num, den⟩
  rw [encPair_apply]
  cases num with
  | zero =>
    have h0 : encNat 0 = [] := encodeBinaryNat_zero
    rw [h0, frameBits_nil]
    rfl
  | succ n =>
    have hne : encNat (n + 1) ≠ [] := fun h ↦ by
      have h1 : evalBits (encodeBinaryNat (n + 1)) = evalBits [] := congrArg evalBits h
      simp [evalBits_encodeBinaryNat] at h1
    obtain ⟨b, rest, hbits⟩ := List.exists_cons_of_ne_nil hne
    rw [hbits, frameBits_cons]
    rfl

private def encUnit : Unit ↪ List Bool :=
  ⟨fun _ ↦ [], fun _ _ _ ↦ rfl⟩

private lemma encList_append_singleton (xs : List (List Bool)) (w : List Bool) :
    encList encBits (xs ++ [w]) = encList encBits xs ++ frameBits w := by
  induction xs with
  | nil => simp [encBits]
  | cons x xs ih => simp [ih, List.append_assoc]

/-- Every `PromiseFPRAS` problem `AP`-reduces (making zero oracle calls) to the constant-zero
counting problem on `Unit`. -/
private theorem promiseAPReducible_zero_of_mem_PromiseFPRAS {β : Type}
    {encB : β ↪ List Bool} {PB : Set β} {g : β → ℕ}
    (hg : g ∈ PromiseFPRAS encB PB) :
    PromiseAPReducible encB encUnit PB Set.univ g (fun _ ↦ 0) := by
  obtain ⟨Z, hZ_ppt, hZ_prob⟩ := mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.1 hg
  intro _B
  let M : β × ℕ → OracleProbComp (ℕ × ℕ) := fun yq ↦
    { coins := (Z yq.1 yq.2).coins
      maxQueries := 1
      step := fun bs _ ↦ Sum.inr ((Z yq.1 yq.2).run bs)
      replyCap := fun _ _ ↦ 0 }
  have hM_ppt : IsOraclePPTOn (encPair encB encUnary) (encPair encNat encNat) M := by
    refine ⟨hZ_ppt.1, computableInPolyTime_const _ _ 1, ?_,
      computableInPolyTime_const _ _ 0, fun _ ↦ 0, computableInPolyTime_const _ _ 0,
      fun _ _ _ _ _ hstep ↦ by simp [M] at hstep⟩
    have hfst : ComputableInPolyTime
        (encPair (encPair (encPair encB encUnary) encBits) (encList encBits))
        (encPair (encPair encB encUnary) encBits) Prod.fst :=
      (HasCslibEncoding.of_cslib (ea := encodeProdList (encPair (encPair encB encUnary) encBits)
        (encList encBits))).comp pfst
    have hrun : ComputableInPolyTime
        (encPair (encPair (encPair encB encUnary) encBits) (encList encBits))
        (id : List Bool → List Bool)
        (fun p ↦ encPair encNat encNat ((Z p.1.1.1 p.1.1.2).run p.1.2)) :=
      (hfst.comp hZ_ppt.2).comp (computableInPolyTime_encode_raw (encPair encNat encNat))
    exact computableInPolyTime_of_encode_eq (polyTime_list_cons (pconst true) hrun) fun _ ↦ rfl
  refine ⟨M, hM_ppt, fun y hy q hq ↦ ⟨fun _ _ _ _ hstep ↦ by simp [M] at hstep, fun O _hO ↦ ?_⟩⟩
  exact hZ_prob y hy q hq

/-- Any problem `AP`-reducible to the constant-zero counting problem on `Unit` admits a
`PromiseFPRAS`. -/
private theorem mem_PromiseFPRAS_of_promiseAPReducible_zero {α : Type}
    {encA : α ↪ List Bool} {PA : Set α} {f : α → ℕ}
    (hred : PromiseAPReducible encA encUnit PA Set.univ f (fun _ ↦ 0)) :
    f ∈ PromiseFPRAS encA PA := by
  let rep0 : List Bool := encPair encNat encNat (0, 1)
  obtain ⟨M, hM_ppt, hM_spec⟩ := hred (Polynomial.C rep0.length)
  let encIn : α × ℕ ↪ List Bool := encPair encA encUnary
  let encX : (α × ℕ) × List Bool ↪ List Bool := encPair encIn encBits
  let Z (x : α) (p : ℕ) : ProbComp (ℕ × ℕ) :=
    { coins := (M (x, p)).coins
      run := fun bs ↦ (M (x, p)).runAux (fun _ ↦ rep0) bs (0, 1) (M (x, p)).maxQueries [] }
  have hZ_ppt : IsPPTOn encIn (encPair encNat encNat) (Function.uncurry Z) := by
    refine ⟨hM_ppt.1, ?_⟩
    obtain ⟨stepR, hstepR, hstepR_eq⟩ := exists_total_raw hM_ppt.2.2.1
    obtain ⟨capR, hcapR, hcapR_eq⟩ := exists_total_raw hM_ppt.2.2.2.1
    obtain ⟨Pstep, hPstep⟩ := hstepR.exists_output_length_poly
    have hfstX : ComputableInPolyTime encX encIn Prod.fst :=
      (HasCslibEncoding.of_cslib (ea := encodeProdList encIn encBits)).comp pfst
    have hmaxQ : ComputableInPolyTime encX unaryUnit (fun x ↦ (M x.1).maxQueries) :=
      (hfstX.comp hM_ppt.2.1).comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
    obtain ⟨PmaxQ, hPmaxQ⟩ := hmaxQ.exists_output_length_poly
    let simOne (x : (α × ℕ) × List Bool) (s : List Bool) : List Bool :=
      if s.headD false then s
      else
        let inBits := frameBits (encX x) ++ s.tail
        let res := stepR inBits
        if res.headD false then res
        else false :: (s.tail ++ frameBits (rep0.take (capR inBits).length))
    let simStep (q : (((α × ℕ) × List Bool) × ℕ) × List Bool) : List Bool := simOne q.1.1 q.2
    have hsimStep : ComputableInPolyTime
        (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool) simStep := by
      have hx : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) (fun q ↦ encX q.1.1) :=
        (pfst.comp pfst).comp (computableInPolyTime_encode_raw encX)
      have hs : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) (fun q ↦ q.2) := psnd
      have hstail : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) (fun q ↦ q.2.tail) :=
        hs.comp computableInPolyTime_list_tail
      have hin : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) (fun q ↦ frameBits (encX q.1.1) ++ q.2.tail) :=
        papp (hx.comp computableInPolyTime_frameBits_raw) hstail
      have hres : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool) (fun q ↦ stepR (frameBits (encX q.1.1) ++ q.2.tail)) :=
        hin.comp hstepR
      have hcap : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          unaryUnit (fun q ↦ (capR (frameBits (encX q.1.1) ++ q.2.tail)).length) :=
        plen (hin.comp hcapR)
      have hrep : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool)
          (fun q ↦ frameBits (rep0.take (capR (frameBits (encX q.1.1) ++ q.2.tail)).length)) :=
        (computableInPolyTime_list_take_bits (pconst rep0) hcap).comp
          computableInPolyTime_frameBits_raw
      have hcont : ComputableInPolyTime
          (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
          (id : List Bool → List Bool)
          (fun q ↦ false :: (q.2.tail ++
            frameBits (rep0.take (capR (frameBits (encX q.1.1) ++ q.2.tail)).length))) :=
        polyTime_list_cons (pconst false) (papp hstail hrep)
      exact ComputableInPolyTime.ite (hs.comp computableInPolyTime_list_headD) hs
        (ComputableInPolyTime.ite (hres.comp computableInPolyTime_list_headD) hres hcont)
    let c0 : ℕ := 2 * rep0.length + 1
    have hlen_inv : ∀ x j,
        let s := iterUnary simStep (fun _ ↦ [false]) x j
        (s.headD false = false ∧ s.length ≤ 1 + j * c0) ∨
        (s.headD false = true ∧ s.length ≤ Pstep.eval (2 * (encX x).length + 1 + j * c0)) := by
      intro x j
      induction j with
      | zero => left; simp [iterUnary_zero]
      | succ j ih =>
        rw [iterUnary_succ]
        dsimp only [simStep, simOne]
        set s := iterUnary simStep (fun _ ↦ [false]) x j
        rcases ih with ⟨hh, hlen⟩ | ⟨hh, hlen⟩
        · simp only [hh, Bool.false_eq_true, ↓reduceIte]
          have htail : s.tail.length ≤ j * c0 := by rw [List.length_tail]; omega
          have hin_le : (frameBits (encX x) ++ s.tail).length ≤
              2 * (encX x).length + 1 + (j + 1) * c0 := by
            rw [List.length_append, len_frameBits]
            have : j * c0 ≤ (j + 1) * c0 := Nat.mul_le_mul_right c0 (Nat.le_succ j)
            omega
          set res := stepR (frameBits (encX x) ++ s.tail)
          by_cases hr : res.headD false = true
          · right
            refine ⟨by rw [ite_eq_left hr]; exact hr, ?_⟩
            rw [ite_eq_left hr]
            exact (hPstep _).trans (poly_eval_mono Pstep hin_le)
          · left
            rw [ite_eq_right hr]
            refine ⟨rfl, ?_⟩
            rw [List.length_cons, List.length_append, len_frameBits]
            have htk : (rep0.take (capR (frameBits (encX x) ++ s.tail)).length).length ≤
                rep0.length := List.length_take_le' _ _
            have hstep_c0 : 1 + j * c0 + (2 * rep0.length + 1) = 1 + (j + 1) * c0 := by
              simp [c0, Nat.add_mul]; omega
            omega
        · right
          simp only [hh, ↓reduceIte, true_and]
          refine hlen.trans (poly_eval_mono Pstep ?_)
          have : j * c0 ≤ (j + 1) * c0 := Nat.mul_le_mul_right c0 (Nat.le_succ j)
          omega
    let Qpoly : Polynomial ℕ := Polynomial.C 1 + Polynomial.C c0 * PmaxQ
    let Rpoly : Polynomial ℕ :=
      Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + Polynomial.C c0 * PmaxQ
    let Spoly : Polynomial ℕ := Qpoly + Pstep.comp Rpoly
    have hS : ∀ x j, j ≤ (M x.1).maxQueries →
        (iterUnary simStep (fun _ ↦ [false]) x j).length ≤ Spoly.eval (encX x).length := by
      intro x j hj
      have hjP : j ≤ PmaxQ.eval (encX x).length :=
        hj.trans (by simpa [unaryUnit_def] using hPmaxQ x)
      have hmul : j * c0 ≤ c0 * PmaxQ.eval (encX x).length := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left c0 hjP
      rcases hlen_inv x j with ⟨_, hl⟩ | ⟨_, hl⟩
      · have h1 : 1 + j * c0 ≤ Qpoly.eval (encX x).length := by
          simp only [Qpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
        exact hl.trans (h1.trans (by simp [Spoly]))
      · have h2 : 2 * (encX x).length + 1 + j * c0 ≤ Rpoly.eval (encX x).length := by
          simp only [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]; omega
        have h3 : Pstep.eval (2 * (encX x).length + 1 + j * c0) ≤
            (Pstep.comp Rpoly).eval (encX x).length := by
          rw [Polynomial.eval_comp]; exact poly_eval_mono Pstep h2
        exact hl.trans (h3.trans (by simp [Spoly]))
    have hiter : ComputableInPolyTime encX (id : List Bool → List Bool)
        (fun x ↦ iterUnary simStep (fun _ ↦ [false]) x (M x.1).maxQueries) :=
      hmaxQ.iterate_unary (pconst [false]) hsimStep Spoly hS
    have hpost : ComputableInPolyTime encX (id : List Bool → List Bool)
        (fun x ↦
          let s := iterUnary simStep (fun _ ↦ [false]) x (M x.1).maxQueries
          if s.headD false then s.tail else rep0) :=
      ComputableInPolyTime.ite (hiter.comp computableInPolyTime_list_headD)
        (hiter.comp computableInPolyTime_list_tail) (pconst rep0)
    have hiter_eq : ∀ x k s, iterUnary simStep (fun _ ↦ s) x k = (simOne x)^[k] s := by
      intro x k s
      induction k with
      | zero => exact iterUnary_zero _ _ _
      | succ k ih => rw [iterUnary_succ, ih, Function.iterate_succ_apply']
    have hfix : ∀ x k out, (simOne x)^[k] (true :: out) = true :: out := by
      intro x k out
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        have : simOne x (true :: out) = true :: out := by simp [simOne]
        rw [this, ih]
    have hsim_correct : ∀ x k hist,
        (let s := (simOne x)^[k] (false :: encList encBits hist)
         if s.headD false then s.tail else rep0) =
          encPair encNat encNat ((M x.1).runAux (fun _ ↦ rep0) x.2 (0, 1) k hist) := by
      intro x k
      induction k with
      | zero =>
        intro hist
        simp [OracleProbComp.runAux, rep0]
      | succ k ih =>
        intro hist
        rw [Function.iterate_succ_apply]
        have hin : frameBits (encX x) ++ encList encBits hist =
            encPair encX (encList encBits) (x, hist) :=
          (encPair_apply encX (encList encBits) (x, hist)).symm
        have hstep_val : stepR (frameBits (encX x) ++ encList encBits hist) =
            encSum encBits (encPair encNat encNat) ((M x.1).step x.2 hist) := by
          rw [hin]; exact hstepR_eq (x, hist)
        have hcap_val : (capR (frameBits (encX x) ++ encList encBits hist)).length =
            (M x.1).replyCap x.2 hist := by
          rw [hin, hcapR_eq (x, hist)]; simp [encUnary_apply]
        dsimp only [OracleProbComp.runAux]
        cases hst : (M x.1).step x.2 hist with
        | inr ab =>
          have h1 : simOne x (false :: encList encBits hist) =
              true :: encPair encNat encNat ab := by
            simp [simOne, hstep_val, hst, encSum]
          rw [h1, hfix]
          simp
        | inl q =>
          have h1 : simOne x (false :: encList encBits hist) =
              false :: encList encBits (hist ++ [rep0.take ((M x.1).replyCap x.2 hist)]) := by
            simp [simOne, hstep_val, hst, encSum, hcap_val, encList_append_singleton]
          rw [h1]
          exact ih (hist ++ [rep0.take ((M x.1).replyCap x.2 hist)])
    exact computableInPolyTime_of_encode_eq hpost fun x ↦ by
      rw [hiter_eq]
      have h0 : [false] = false :: encList encBits [] := by rw [encList_nil]
      rw [h0]
      exact (hsim_correct x (M x.1).maxQueries []).symm
  refine mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.2 ⟨Z, hZ_ppt, fun x hx p hp ↦ ?_⟩
  have hO0_valid : IsBoundedValidOracle encUnit Set.univ (fun _ ↦ 0)
      (Polynomial.C rep0.length) (fun _ ↦ rep0) := by
    intro _ _ q _
    refine ⟨0, 1, rfl, ⟨Nat.zero_lt_one, by simp⟩, by simp [rep0]⟩
  exact (hM_spec x hx p hp).2 (fun _ ↦ rep0) hO0_valid

/-- **`PromiseFPRAS` is closed downwards under `PromiseAPReducible`** (Dyer, Goldberg, Greenhill,
and Jerrum 2004, Lemma 1). -/
theorem PromiseAPReducible.mem_PromiseFPRAS {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {PA : Set α} {PB : Set β}
    {f : α → ℕ} {g : β → ℕ}
    (hfg : PromiseAPReducible encA encB PA PB f g)
    (hg : g ∈ PromiseFPRAS encB PB) :
    f ∈ PromiseFPRAS encA PA :=
  mem_PromiseFPRAS_of_promiseAPReducible_zero
    (hfg.trans (promiseAPReducible_zero_of_mem_PromiseFPRAS hg))

/-- Total `FPRAS` is closed downwards under `APReducible`. -/
theorem APReducible.mem_FPRAS {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (hfg : APReducible encA encB f g) (hg : g ∈ ApproximateCounting.FPRAS encB) :
    f ∈ ApproximateCounting.FPRAS encA := by
  rw [← promiseFPRAS_univ_eq] at hg ⊢
  exact PromiseAPReducible.mem_PromiseFPRAS hfg hg

/-- `#P`-hardness under `AP`-reductions transfers along `PromiseAPReducible`. -/
theorem SharpPHardPromiseAP.trans {β γ : Type}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {PB : Set β} {PC : Set γ}
    {g : β → ℕ} {h : γ → ℕ}
    (hg : SharpPHardPromiseAP encB PB g)
    (hgh : PromiseAPReducible encB encC PB PC g h) :
    SharpPHardPromiseAP encC PC h :=
  fun encA f hf ↦ (hg encA f hf).trans hgh

/-- **Cook–Levin criterion for `#P`-AP hardness**: if `sharpThreeSAT` reduces to `(PB, g)` under
`PromiseAPReducible`, then `(PB, g)` is `#P`-hard under `AP`-reductions. -/
theorem sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible {β : Type}
    {encB : β ↪ List Bool} {PB : Set β} {g : β → ℕ}
    (hSAT : PromiseAPReducible encThreeSAT encB Set.univ PB sharpThreeSAT g) :
    SharpPHardPromiseAP encB PB g := by
  intro α encA f hf
  obtain ⟨red, hred_poly, hred_cnt⟩ := polyTimeParsimonious_of_inSharpP_threeSAT hf
  have hpars : ParsimoniousReducible encA encThreeSAT f sharpThreeSAT :=
    ⟨red, hred_poly, fun x ↦ by rw [sharpThreeSAT_eq_natCard]; exact hred_cnt x⟩
  exact PromiseAPReducible.trans (ParsimoniousReducible.apReducible hpars) hSAT

private lemma uniformPMF_fin_toOuterMeasure_eq_card_div {M : ℕ} (f : (Fin M → Bool) → Bool)
    (b : Bool) :
    (((uniformPMF (Fin M → Bool)).map f).toOuterMeasure {b}).toReal =
      ((Finset.univ.filter fun r : Fin M → Bool ↦ f r = b).card : ℝ) / (2 : ℝ) ^ M := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum :
      (∑ r : Fin M → Bool,
        (f ⁻¹' {b}).indicator (fun r ↦ uniformPMF (Fin M → Bool) r) r) =
      ((Finset.univ.filter fun r : Fin M → Bool ↦ f r = b).card : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ M)⁻¹ := by
    have hcongr :
        (∑ r : Fin M → Bool,
          (f ⁻¹' {b}).indicator (fun r ↦ uniformPMF (Fin M → Bool) r) r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin M → Bool ↦ f r = b),
          ((2 : ℝ≥0∞) ^ M)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : f r = b
      · simp [h, uniformPMF, Fintype.card_bool, Fintype.card_fin]
      · simp [h]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- **From `#3SAT ∈ FPRAS` to `3-SAT ∈ BPP`**: running an `FPRAS` for `sharpThreeSAT` at `p = 2`
(`ε = 1 / 2`) and testing `0 < num` decides `threeSATLanguage` with two-sided error at most
`1 / 4 ≤ 1 / 3`. -/
theorem sat_mem_BPP_of_sharpSAT_mem_FPRAS
    (hFPRAS : sharpThreeSAT ∈ ApproximateCounting.FPRAS encThreeSAT) :
    threeSATLanguage ∈ BPP encThreeSAT := by
  rw [← promiseFPRAS_univ_eq] at hFPRAS
  obtain ⟨Z, hZ_ppt, hZ_prob⟩ := mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.1 hFPRAS
  have hprep : ComputableInPolyTime encodeThreeSAT (encPair encThreeSAT encUnary)
      (fun Φ ↦ (Φ, (2 : ℕ))) := by
    have h1 : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
        (fun Φ ↦ frameBits (encodeThreeSAT Φ)) :=
      (computableInPolyTime_encode_raw encodeThreeSAT).comp computableInPolyTime_frameBits_raw
    exact computableInPolyTime_of_encode_eq (papp h1 (pconst (encUnary 2))) fun _ ↦ by
      simp [encPair_apply, encThreeSAT_apply]
  have hcoins : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ (Z Φ 2).coins) :=
    (hprep.comp hZ_ppt.1).comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  obtain ⟨rPoly, hrPoly⟩ := hcoins.exists_output_length_poly
  let V (p : ThreeSATInstance × List Bool) : Bool :=
    decide (0 < ((Z p.1 2).run (p.2.take (Z p.1 2).coins)).1)
  have hV_poly : ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
      encodeBool V := by
    have htake : ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
        (id : List Bool → List Bool) (fun p ↦ p.2.take (Z p.1 2).coins) :=
      computableInPolyTime_list_take_bits psnd (pfst.comp hcoins)
    have harg : ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
        (encPair (encPair encThreeSAT encUnary) encBits)
        (fun p ↦ ((p.1, 2), p.2.take (Z p.1 2).coins)) := by
      have h1 : ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
          (id : List Bool → List Bool)
          (fun p ↦ frameBits (encPair encThreeSAT encUnary (p.1, 2))) :=
        ((pfst.comp hprep).comp (computableInPolyTime_encode_raw _)).comp
          computableInPolyTime_frameBits_raw
      exact computableInPolyTime_of_encode_eq (papp h1 htake) fun _ ↦ by
        simp [encPair_apply, encBits]
    have hrun : ComputableInPolyTime (encodeProdList encodeThreeSAT (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        (fun p ↦ encPair encNat encNat ((Z p.1 2).run (p.2.take (Z p.1 2).coins))) :=
      (harg.comp hZ_ppt.2).comp (computableInPolyTime_encode_raw (encPair encNat encNat))
    exact (hrun.comp computableInPolyTime_list_headD).of_eq fun p ↦ headD_encPair_encNat _
  refine ⟨rPoly, V, hV_poly, fun Φ ↦ ?_⟩
  set M := rPoly.eval (encThreeSAT Φ).length
  set m := (Z Φ 2).coins
  have hmM : m ≤ M := by simpa [M, m, unaryUnit_def, encThreeSAT_apply] using hrPoly Φ
  have hlaw : (uniformPMF (Fin M → Bool)).map (fun r ↦ V (Φ, List.ofFn r)) =
      (ProbComp.eval (Z Φ 2)).map (fun out ↦ decide (0 < out.1)) := by
    have htake_law := congrArg (PMF.map fun bs ↦ decide (0 < ((Z Φ 2).run bs).1))
      (uniformPMF_fin_take hmM)
    simpa only [PMF.map_comp, ProbComp.eval, Function.comp_def, V] using htake_law
  constructor
  · intro hΦ
    have hc_pos : 0 < sharpThreeSAT Φ := sharpThreeSAT_pos_iff.2 hΦ
    have hsub : {out : ℕ × ℕ | ApproxWithin (sharpThreeSAT Φ) 2 out.1 out.2} ⊆
        (fun out : ℕ × ℕ ↦ decide (0 < out.1)) ⁻¹' {true} := by
      rintro ⟨num, den⟩ ⟨_, hle⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      by_contra hnum0
      have hn0 : num = 0 := Nat.eq_zero_of_not_pos hnum0
      subst hn0
      have habs : |(sharpThreeSAT Φ : ℝ)| = (sharpThreeSAT Φ : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, habs] at hle
      have hcR : (1 : ℝ) ≤ (sharpThreeSAT Φ : ℝ) := by exact_mod_cast hc_pos
      linarith
    have hprob34 : (3 / 4 : ℝ) ≤
        (((uniformPMF (Fin M → Bool)).map (fun r ↦ V (Φ, List.ofFn r))).toOuterMeasure
          {true}).toReal := by
      rw [hlaw, PMF.toOuterMeasure_map_apply]
      refine (hZ_prob Φ trivial 2 (by norm_num)).trans ?_
      exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((ProbComp.eval (Z Φ 2)).toOuterMeasure.mono hsub)
    rw [uniformPMF_fin_toOuterMeasure_eq_card_div, le_div_iff₀ (by positivity)] at hprob34
    have hreal : (2 : ℝ) * (2 : ℝ) ^ M ≤ 3 * ((acceptCoinFinset V Φ M).card : ℝ) := by
      change (3 / 4 : ℝ) * (2 : ℝ) ^ M ≤ ((acceptCoinFinset V Φ M).card : ℝ) at hprob34
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
    exact_mod_cast hreal
  · intro hΦ
    have hc0 : sharpThreeSAT Φ = 0 := Nat.eq_zero_of_not_pos (mt sharpThreeSAT_pos_iff.1 hΦ)
    have hsub : {out : ℕ × ℕ | ApproxWithin (sharpThreeSAT Φ) 2 out.1 out.2} ⊆
        (fun out : ℕ × ℕ ↦ decide (0 < out.1)) ⁻¹' {false} := by
      rintro ⟨num, den⟩ happ
      change ApproxWithin (sharpThreeSAT Φ) 2 num den at happ
      rw [hc0] at happ
      simp [approxWithin_zero_num happ]
    have hprob34 : (3 / 4 : ℝ) ≤
        (((uniformPMF (Fin M → Bool)).map (fun r ↦ V (Φ, List.ofFn r))).toOuterMeasure
          {false}).toReal := by
      rw [hlaw, PMF.toOuterMeasure_map_apply]
      refine (hZ_prob Φ trivial 2 (by norm_num)).trans ?_
      exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((ProbComp.eval (Z Φ 2)).toOuterMeasure.mono hsub)
    rw [uniformPMF_fin_toOuterMeasure_eq_card_div, le_div_iff₀ (by positivity)] at hprob34
    have hcompl :
        (acceptCoinFinset V Φ M).card +
          (Finset.univ.filter fun r : Fin M → Bool ↦ V (Φ, List.ofFn r) = false).card =
        2 ^ M := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M → Bool))) (fun r ↦ V (Φ, List.ofFn r) = true)
      simpa [acceptCoinFinset, Bool.not_eq_true, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] using htot
    have hcomplR : ((acceptCoinFinset V Φ M).card : ℝ) +
        ((Finset.univ.filter fun r : Fin M → Bool ↦ V (Φ, List.ofFn r) = false).card : ℝ) =
        (2 : ℝ) ^ M := by exact_mod_cast hcompl
    have hreal : (3 : ℝ) * ((acceptCoinFinset V Φ M).card : ℝ) ≤ (2 : ℝ) ^ M := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
    exact_mod_cast hreal

/-- **Main Approximate-Counting Complexity Collapse (`#P`-AP-hard + `FPRAS` → `RP = NP`)**:
if a promise counting problem `(PB, g)` is `#P`-hard under `AP`-reductions and admits a
`PromiseFPRAS`, then `RP enc = NP enc` for every type `α` and injective encoding `enc`. -/
theorem rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS {β : Type}
    {encB : β ↪ List Bool} {PB : Set β} {g : β → ℕ}
    (hHard : SharpPHardPromiseAP encB PB g)
    (hFPRAS : g ∈ PromiseFPRAS encB PB)
    {α : Type} (enc : α ↪ List Bool) :
    RP enc = NP enc := by
  have hSAT_red : PromiseAPReducible encThreeSAT encB Set.univ PB sharpThreeSAT g :=
    hHard encThreeSAT sharpThreeSAT sharpThreeSAT_inSharpP
  have hSAT_fpras : sharpThreeSAT ∈ ApproximateCounting.FPRAS encThreeSAT := by
    rw [← promiseFPRAS_univ_eq]
    exact hSAT_red.mem_PromiseFPRAS hFPRAS
  exact RP_eq_NP_of_SAT_mem_BPP (sat_mem_BPP_of_sharpSAT_mem_FPRAS hSAT_fpras) enc

/-- **Deterministic `FPTAS` Collapse (`#3SAT ∈ FPTAS → P = NP`)**: if `sharpThreeSAT` admits a
deterministic `FPTAS`, then `threeSATLanguage ∈ InP encodeThreeSAT` and
`{S | InP enc S} = NP enc` for every injective binary encoding `enc`. -/
theorem p_eq_np_of_sharpSAT_mem_FPTAS (hFPTAS : sharpThreeSAT ∈ FPTAS encThreeSAT)
    {α : Type} (enc : α ↪ List Bool) :
    {S : Set α | InP enc S} = NP enc := by
  obtain ⟨A, hA_poly, hA_app⟩ := hFPTAS
  let D (Φ : ThreeSATInstance) : Bool := decide (0 < (A Φ 2).1)
  have hD_poly : ComputableInPolyTime encodeThreeSAT encodeBool D := by
    have hprep : ComputableInPolyTime encodeThreeSAT (encPair encThreeSAT encUnary)
        (fun Φ ↦ (Φ, (2 : ℕ))) := by
      have h1 : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
          (fun Φ ↦ frameBits (encodeThreeSAT Φ)) :=
        (computableInPolyTime_encode_raw encodeThreeSAT).comp computableInPolyTime_frameBits_raw
      exact computableInPolyTime_of_encode_eq (papp h1 (pconst (encUnary 2))) fun _ ↦ by
        simp [encPair_apply, encThreeSAT_apply]
    have hA2 : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
        (fun Φ ↦ encPair encNat encNat (A Φ 2)) :=
      (hprep.comp hA_poly).comp (computableInPolyTime_encode_raw (encPair encNat encNat))
    exact (hA2.comp computableInPolyTime_list_headD).of_eq fun Φ ↦ headD_encPair_encNat _
  have hSAT_P : InP encodeThreeSAT threeSATLanguage := by
    refine inP_iff.mpr ⟨D, fun Φ ↦ ?_, hD_poly⟩
    have happ := hA_app Φ trivial 2 (by norm_num)
    dsimp only [D]
    rw [decide_eq_true_iff]
    constructor
    · intro hΦ
      have hc_pos : 0 < sharpThreeSAT Φ := sharpThreeSAT_pos_iff.2 hΦ
      by_contra hn0
      have h0 : (A Φ 2).1 = 0 := Nat.eq_zero_of_not_pos hn0
      rcases happ with ⟨_, hle⟩
      rw [h0] at hle
      have habs : |(sharpThreeSAT Φ : ℝ)| = (sharpThreeSAT Φ : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, habs] at hle
      have hcR : (1 : ℝ) ≤ (sharpThreeSAT Φ : ℝ) := by exact_mod_cast hc_pos
      linarith
    · intro hpos_num
      rw [← sharpThreeSAT_pos_iff]
      by_contra hc0
      have h0 : sharpThreeSAT Φ = 0 := Nat.eq_zero_of_not_pos hc0
      rw [h0] at happ
      exact Nat.ne_of_gt hpos_num (approxWithin_zero_num happ)
  refine Set.Subset.antisymm (fun _ hS ↦ hS.inNP) fun S hS ↦ ?_
  exact hSAT_P.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hS)

-- Non-vacuity check: the constant-zero counting problem on `Bool` belongs to `PromiseFPRAS` and
-- pulls back along `PromiseAPReducible.refl`.
example : (fun _ : Bool ↦ 0) ∈ PromiseFPRAS encBool Set.univ :=
  (PromiseAPReducible.refl encBool Set.univ (fun _ ↦ 0)).mem_PromiseFPRAS
    (promiseFPTAS_subset_promiseFPRAS
      ⟨fun _ _ ↦ (0, 1), computableInPolyTime_const _ _ (0, 1),
        fun _ _ _ _ ↦ ⟨Nat.zero_lt_one, by simp⟩⟩)

end PaperLib.Computability
