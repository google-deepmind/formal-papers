module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.SharpP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Clocked
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-!
# Promise Approximate Counting, Median Amplification, and AP-Reductions
Foundational definitions and lemmas for approximate counting (Jerrum, Valiant, and Vazirani 1986;
Dyer, Goldberg, Greenhill, and Jerrum 2004), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): `approxRatMedian` with exponential-moment amplification
(`iterCollect_approxRatMedian_failure_le`), `PromiseFPTAS`/`PromiseFPRAS`/`IsBoundedErrorFPRAS`,
parsimonious/`AP`-reductions, and the eager-table hybrid bound (`rAC_hybrid_le`).
## Main definitions & results
* `leRatPair`, `approxRatMedian`, `IsPromiseFPTAS`, `PromiseFPTAS`, `FPTAS`, `IsPromiseFPRAS`,
  `PromiseFPRAS`, `IsBoundedErrorFPRAS`, `PromiseParsimoniousReducible`, `IsBoundedValidOracle`,
  `PromiseAPReducible`, `APReducible`, `SharpPHardPromiseAP`, `SharpPHardAP`.
* `computableInPolyTime_approxRatMedian`, `approxWithin_approxRatMedian`,
  `iterCollect_approxRatMedian_failure_le`, `rAC_hybrid_le`,
  `mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS`, `IsBoundedErrorFPRAS.approx_real`,
  `PromiseParsimoniousReducible.promiseAPReducible`, `PromiseParsimoniousReducible.mem_PromiseFPTAS`
## References
* Dyer, Goldberg, Greenhill, and Jerrum, *The relative complexity of approximate counting problems*,
  Algorithmica 38(3):471–500, 2004, doi:10.1007/s00453-003-1073-y.
* Jerrum, Valiant, and Vazirani, *Random generation of combinatorial structures from a uniform
  distribution*, Theoretical Computer Science 43:169–188, 1986, doi:10.1016/0304-3975(86)90174-X.
-/

public section
namespace PaperLib.Computability
open _root_.Computability
open scoped ENNReal
/-! ### 0. Self-Contained Encodings, Approximation Predicate, and PPT / Oracle-PPT Models -/
namespace ApproximateCounting
/-- Canonical LSB-first binary embedding of natural numbers into bit strings. -/
@[expose] def encNat : ℕ ↪ List Bool where
  toFun := encodeBinaryNat
  inj' a b h := by simpa [evalBits_encodeBinaryNat] using congrArg evalBits h
/-- Tagged binary embedding of a disjoint union `α ⊕ β`. -/
@[expose] def encSum {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    α ⊕ β ↪ List Bool where
  toFun
    | .inl a => false :: encA a
    | .inr b => true :: encB b
  inj' x y h := by
    cases x <;> cases y <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    · exact congrArg Sum.inl (encA.injective h)
    · exact congrArg Sum.inr (encB.injective h)
/-- Relative approximation predicate: `num / den` (`0 < den`) is within multiplicative error
`1 / p` of the natural count `c`. -/
@[expose] def ApproxWithin (c p num den : ℕ) : Prop :=
  0 < den ∧ |(num : ℝ) / den - (c : ℝ)| ≤ (c : ℝ) / p
/-- Uniform probability mass function on a nonempty finite type. -/
@[expose] noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) (by rw [Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)])
/-- Finite-coin probabilistic program outputting values in `β` using `coins` fair bits. -/
structure ProbComp (β : Type) where
  coins : ℕ
  run : List Bool → β
/-- Output probability mass function of a `ProbComp` under uniform fair coins. -/
@[expose] noncomputable def ProbComp.eval {β : Type} (P : ProbComp β) : PMF β :=
  (uniformPMF (Fin P.coins → Bool)).map (fun r ↦ P.run (List.ofFn r))
/-- Deterministic constant probabilistic computation using zero coins. -/
@[expose] def ProbComp.pure {β : Type} (b : β) : ProbComp β := ⟨0, fun _ ↦ b⟩
/-- Uniform strict probabilistic polynomial-time predicate (`IsPPTOn`). -/
@[expose] def IsPPTOn {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (P : α → ProbComp β) : Prop := MultiTapePolyTime (fun a ↦ (P a).coins) encIn encUnary ∧
  MultiTapePolyTime (fun p : α × List Bool ↦ (P p.1).run p.2) (encPair encIn encBits) encOut
/-- Total counting functions admitting an `FPRAS`. -/
@[expose] def IsFPRAS {α : Type} (enc : α ↪ List Bool) (f : α → ℕ)
    (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  IsPPTOn (encPair enc (encPair encUnary encUnary)) (encPair encNat encNat)
    (Function.uncurry fun x ↦ Function.uncurry (A x)) ∧ ∀ x p t, 0 < p → 1 - (1 / 2 : ℝ) ^ t ≤
      ((ProbComp.eval (A x p t)).toOuterMeasure {out | ApproxWithin (f x) p out.1 out.2}).toReal
/-- Class of total counting functions admitting an `FPRAS`. -/
@[expose] def FPRAS {α : Type} (enc : α ↪ List Bool) : Set (α → ℕ) := {f | ∃ A, IsFPRAS enc f A}
/-- Adaptive finite-coin probabilistic oracle program with query budget and reply-length cap. -/
structure OracleProbComp (β : Type) where
  coins : ℕ
  maxQueries : ℕ
  step : List Bool → List (List Bool) → List Bool ⊕ β
  replyCap : List Bool → List (List Bool) → ℕ
/-- Deterministic execution of an `OracleProbComp` against oracle `O` for `k` remaining steps. -/
@[expose] def OracleProbComp.runAux {β : Type} (O : List Bool → List Bool) (P : OracleProbComp β)
    (bs : List Bool) (default : β) : ℕ → List (List Bool) → β
  | 0, _ => default
  | k + 1, hist => match P.step bs hist with
    | .inr b => b
    | .inl q => P.runAux O bs default k (hist ++ [(O q).take (P.replyCap bs hist)])
/-- Output probability mass function of an `OracleProbComp` against oracle `O`. -/
@[expose] noncomputable def OracleProbComp.eval {β : Type} (O : List Bool → List Bool)
    (P : OracleProbComp β) (default : β) : PMF β :=
  (uniformPMF (Fin P.coins → Bool)).map (fun r ↦ P.runAux O (List.ofFn r) default P.maxQueries [])
/-- Every oracle query issued by `P` on any coin tape and reply history within budget satisfies
`Q`. -/
@[expose] def OracleProbComp.QueriesSatisfy {β : Type} (Q : List Bool → Prop)
    (P : OracleProbComp β) : Prop :=
  ∀ (bs : List Bool) (hist : List (List Bool)), hist.length < P.maxQueries →
    ∀ q, P.step bs hist = .inl q → Q q
/-- Uniform strict oracle probabilistic polynomial-time predicate (`IsOraclePPTOn`). -/
@[expose] def IsOraclePPTOn {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (M : α → OracleProbComp β) : Prop :=
  MultiTapePolyTime (fun a ↦ (M a).coins) encIn encUnary ∧
  MultiTapePolyTime (fun a ↦ (M a).maxQueries) encIn encUnary ∧
  MultiTapePolyTime (fun p : (α × List Bool) × List (List Bool) ↦ (M p.1.1).step p.1.2 p.2)
    (encPair (encPair encIn encBits) (encList encBits)) (encSum encBits encOut) ∧
  MultiTapePolyTime (fun p : (α × List Bool) × List (List Bool) ↦ (M p.1.1).replyCap p.1.2 p.2)
    (encPair (encPair encIn encBits) (encList encBits)) encUnary ∧
  ∃ qCap : α → ℕ, MultiTapePolyTime qCap encIn encUnary ∧
    ∀ a bs hist q, hist.length < (M a).maxQueries → (M a).step bs hist = .inl q → q.length ≤ qCap a
/-- Total parsimonious reduction between counting problems on injective binary encodings. -/
@[expose] def ParsimoniousReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → ℕ) (g : β → ℕ) : Prop :=
  ∃ r : α → β, MultiTapePolyTime r encA encB ∧ ∀ a : α, f a = g (r a)
end ApproximateCounting
open ApproximateCounting
/-! ### 1. Shared Framed-List, Pair, and `PMF` Helpers -/
section Helpers
private lemma encNat_apply (n : ℕ) : encNat n = encodeBinaryNat n := rfl
lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ := by
  let _ : MeasurableSpace α := ⊤
  have : MeasureTheory.IsProbabilityMeasure p.toMeasure := PMF.toMeasure.isProbabilityMeasure p
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure p s]; exact MeasureTheory.measure_ne_top p.toMeasure s
private lemma pmf_toOuterMeasure_toReal_mono {α : Type*} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal := ENNReal.toReal_mono
    (pmf_toOuterMeasure_ne_top p t) (p.toOuterMeasure.mono h)
lemma pmf_add_compl {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s + μ.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add,
    show (fun a ↦ s.indicator μ a + sᶜ.indicator μ a) = fun a ↦ μ a by
      ext a; by_cases ha : a ∈ s <;> simp [ha], μ.tsum_coe]
lemma pmf_toReal_add_compl {α : Type*} (μ : PMF α) (s : Set α) :
    (μ.toOuterMeasure s).toReal + (μ.toOuterMeasure sᶜ).toReal = 1 := by
  rw [← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ s) (pmf_toOuterMeasure_ne_top μ sᶜ),
    pmf_add_compl, ENNReal.toReal_one]
lemma pmf_om_le_of_supp {α : Type*} (μ : PMF α) {s t : Set α} (h : s ∩ μ.support ⊆ t) :
    μ.toOuterMeasure s ≤ μ.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]; refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ s
  · by_cases hs : a ∈ μ.support
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h ⟨ha, hs⟩)]
    · rw [PMF.mem_support_iff, not_not] at hs; rw [Set.indicator_of_mem ha, hs]; exact zero_le
  · rw [Set.indicator_of_notMem ha]; exact zero_le
lemma pmf_exists_supp {α : Type*} (μ : PMF α) {s : Set α} (h : μ.toOuterMeasure s ≠ 0) :
    ∃ a ∈ μ.support, a ∈ s := by
  by_contra! hno
  exact h ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
    (Set.disjoint_left.2 fun a hs ha ↦ hno a hs ha))
lemma pmf_bind_om {α β : Type*} (μ : PMF α) (f : α → PMF β) (s : Set β) :
    (μ.bind f).toOuterMeasure s = ∑' a, μ a * (f a).toOuterMeasure s := by
  rw [PMF.toOuterMeasure_apply,
    show (fun b ↦ s.indicator (⇑(μ.bind f)) b) = fun b ↦ ∑' a, μ a * s.indicator (⇑(f a)) b by
      ext b; by_cases hb : b ∈ s <;> simp [hb, PMF.bind_apply], tsum_comm]
  exact tsum_congr fun a ↦ by rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
private lemma pmf_bind_congr {α β : Type*} {μ : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a ↦ ?_; by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
private lemma pmf_map_expect {α β : Type*} (μ : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    (∑' b, (μ.map f) b * g b) = ∑' a, μ a * g (f a) := by
  classical
  simp only [PMF.map_apply]; simp_rw [← ENNReal.tsum_mul_right]; rw [tsum_comm]
  exact tsum_congr fun a ↦ by rw [tsum_eq_single (f a) fun b hb ↦ by simp [hb]]; simp
lemma uniformPMF_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  ext b; classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [uniformPMF, Fintype.card_congr e]
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (e.eq_symm_apply.2 h.symm)]
lemma uniformPMF_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    uniformPMF (α × β) = (uniformPMF α).bind fun a ↦ (uniformPMF β).map fun b ↦ (a, b) := by
  ext ⟨a, b⟩; classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp [uniformPMF, Fintype.card_prod, ENNReal.mul_inv]
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'; rw [PMF.map_apply]; simp [ha'.symm]
lemma uniformPMF_fin_take {m n : ℕ} (h : m ≤ n) :
    (uniformPMF (Fin n → Bool)).map (fun r ↦ (List.ofFn r).take m) =
      (uniformPMF (Fin m → Bool)).map List.ofFn := by
  let e := (Equiv.arrowCongr ((finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm)
    (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have ht : (fun r : Fin n → Bool ↦ (List.ofFn r).take m) =
      (fun p : (Fin m → Bool) × (Fin (n - m) → Bool) ↦ List.ofFn p.1) ∘ e := funext fun r ↦
    List.ext_getElem (by simp [h]) fun i _ _ ↦ by
      simp only [Function.comp_apply, List.getElem_take, List.getElem_ofFn, e, Equiv.trans_apply,
        Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.arrowCongr_apply, Equiv.refl_apply]; congr 1
  rw [ht, ← PMF.map_comp, uniformPMF_map_equiv e, uniformPMF_prod, PMF.map_bind,
    show (fun a : Fin m → Bool ↦ ((uniformPMF (Fin (n - m) → Bool)).map fun b ↦ (a, b)).map
      fun p ↦ List.ofFn p.1) = fun a ↦ PMF.pure (List.ofFn a) from funext fun a ↦ by
      rw [PMF.map_comp]; change (uniformPMF _).map (fun _ ↦ List.ofFn a) = _
      exact PMF.map_const _ _]
  rfl
lemma exists_total_raw {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : MultiTapePolyTime f encIn encOut) : ∃ F : List Bool → List Bool,
      ComputableInPolyTime (id : List Bool → List Bool) id F ∧
        ∀ a : α, F (encIn a) = encOut (f a) := by
  let Q : List Bool → Prop := fun w ↦ ∃ a : α, encIn a = w
  let fSub (w : {w : List Bool // Q w}) : List Bool := encOut (f (Classical.choose w.property))
  obtain ⟨F, hF, hFeq⟩ := (computableInPolyTime_reencode_along hf
    (fun w : {w // Q w} ↦ Classical.choose w.property)
    (fun w ↦ (Classical.choose_spec w.property).symm)
    (fun _ ↦ rfl) : ComputableInPolyTime ((id : List Bool → List Bool) ∘ Subtype.val) id
      fSub).exists_total_bool_list_of_subtype
  refine ⟨F, hF, fun a ↦ ?_⟩; have hqa : Q (encIn a) := ⟨a, rfl⟩
  rw [hFeq (encIn a) hqa]; dsimp only [fSub]; rw [encIn.injective (Classical.choose_spec hqa)]
lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
private lemma uniformPMF_zero_map {β : Type} (b : β) :
    (uniformPMF (Fin 0 → Bool)).map (fun _ ↦ b) = PMF.pure b := by
  ext y; rw [PMF.map_apply, tsum_fintype]; simp [uniformPMF, PMF.pure_apply]
private lemma probComp_eval_pure {β : Type} (b : β) :
    ProbComp.eval (ProbComp.pure b) = PMF.pure b := uniformPMF_zero_map b
@[expose] def frame0 (w : List Bool) : List Bool := w.flatMap (fun b ↦ [true, b]) ++ [false, false]
@[expose] def frame1 (w : List Bool) : List Bool :=
  (w ++ [true]).flatMap (fun b ↦ [true, b]) ++ [false, false]
@[expose] def encF0 (xs : List (List Bool)) : List Bool := xs.flatMap frame0
@[expose] def encF (xs : List (List Bool)) : List Bool :=
  encodeBinaryNatList (xs.map fun w ↦ evalBits (w ++ [true]))
@[expose] def extF (L : List Bool) (k : ℕ) : List Bool :=
  (rawExtractBits L k).take ((rawExtractBits L k).length - 1)
@[expose] def addSent (L : List Bool) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false then [true, L.getD (2 * p + 1) false] else [true, true, false, false]
private lemma length_pairFlatMap (w : List Bool) :
    (w.flatMap (fun b ↦ [true, b])).length = 2 * w.length := by
  have h2 : ∀ b : Bool, ([true, b] : List Bool).length = 2 := fun _ ↦ rfl
  rw [length_flatMap_const h2, Nat.mul_comm]
private lemma pairFlatMap_getD (w : List Bool) {q : ℕ} (hq : q < w.length) :
    (w.flatMap (fun b ↦ [true, b])).getD (2 * q) false = true ∧
    (w.flatMap (fun b ↦ [true, b])).getD (2 * q + 1) false = w[q]'hq := by
  have h2 : ∀ b : Bool, ([true, b] : List Bool).length = 2 := fun _ ↦ rfl
  exact ⟨by simpa [Nat.mul_comm] using getD_flatMap_const h2 w false hq (j := 0) (by omega),
    by simpa [Nat.mul_comm] using getD_flatMap_const h2 w false hq (j := 1) (by omega)⟩
lemma len_frame1 (w : List Bool) : (frame1 w).length = 2 * w.length + 4 := by simp [frame1]; omega
lemma len_frameBits (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  simp [frameBits]; omega
private lemma encBin_eval_true (w : List Bool) :
    encodeBinaryNat (evalBits (w ++ [true])) = w ++ [true] := by
  rw [← normBits_eq_encodeBinaryNat, normBits_def]; simp
lemma encF_nil : encF [] = [] := encodeBinaryNatList_nil
lemma encF_cons (w : List Bool) (ws : List (List Bool)) : encF (w :: ws) = frame1 w ++ encF ws := by
  simp only [encF, List.map_cons, encodeBinaryNatList_cons, encBin_eval_true, frame1,
    List.append_assoc]
lemma encF_app1 (xs : List (List Bool)) (w : List Bool) :
    encF (xs ++ [w]) = encF xs ++ frame1 w := by
  induction xs with
  | nil => simp [encF_nil, encF_cons]
  | cons _ _ ih => simp [encF_cons, ih, List.append_assoc]
lemma rawDelimCount_encF (xs : List (List Bool)) :
    rawDelimCount (encF xs) ((encF xs).length / 2) = xs.length := by
  simp [encF, rawDelimCount_encodeBinaryNatList_length]
lemma extF_encF (xs : List (List Bool)) (k : ℕ) : extF (encF xs) k = xs.getD k [] := by
  simp only [extF, encF, rawExtractBits_encodeBinaryNatList]; by_cases hk : k < xs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, encBin_eval_true,
      List.getD_eq_getElem _ _ hk]; simp
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (not_lt.mp hk)]
    simp [encodeBinaryNat_def]
private lemma addSent_cons2 (b₁ b₂ : Bool) (v : List Bool) :
    addSent (b₁ :: b₂ :: v) =
      (if b₁ then [true, b₂] else [true, true, false, false]) ++ addSent v := by
  simp only [addSent, List.length_cons, show (v.length + 1 + 1) / 2 = v.length / 2 + 1 by omega,
    List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.mul_zero, List.getD_cons_zero,
    List.getD_cons_succ]; congr 1
lemma addSent_encF0 (xs : List (List Bool)) : addSent (encF0 xs) = encF xs := by
  have hf : ∀ w v, addSent (frame0 w ++ v) = frame1 w ++ addSent v := fun w v ↦ by
    induction w with
    | nil => simp [frame0, frame1, addSent_cons2]
    | cons b bs ih =>
      change addSent (true :: b :: (bs.flatMap (fun x ↦ [true, x]) ++ [false, false] ++ v)) = _
      rw [addSent_cons2]; simpa [frame0, frame1, List.flatMap_cons, List.append_assoc] using ih
  induction xs with
  | nil => simp [encF0, addSent, encF_nil]
  | cons w ws ih => change addSent (frame0 w ++ encF0 ws) = _; rw [hf, ih, encF_cons]
lemma computableInPolyTime_addSent :
    ComputableInPolyTime (id : List Bool → List Bool) id addSent := by
  open PolyCombinators in
  exact ((pdiv (plen (computableInPolyTime_id _)) (pconst 2)).build_flatMap_bool
    (ComputableInPolyTime.ite (pget_d pfst (pmul (pconst 2) psnd)) (polyTime_list_cons (pconst true)
      (polyTime_list_cons (pget_d pfst (padd (pmul (pconst 2) psnd) (pconst 1))) (pconst [])))
      (pconst [true, true, false, false]))).of_eq fun _ ↦ rfl
lemma len_extF_le (L : List Bool) (k : ℕ) : (extF L k).length ≤ L.length := by
  refine (List.length_take_le' _ _).trans ?_; rw [rawExtractBits_def]
  have h1 : ∀ l : List ℕ, (l.flatMap fun p ↦ if L.getD (2 * p) false &&
      decide (rawDelimCount L p = k) then [L.getD (2 * p + 1) false] else []).length ≤ l.length :=
    fun l ↦ by
      induction l with
      | nil => simp
      | cons _ _ ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact (h1 _).trans (by simp; omega)
lemma rawDelimCount_le (L : List Bool) (p : ℕ) : rawDelimCount L p ≤ p := by
  rw [rawDelimCount_def]; exact (List.length_filter_le _ _).trans (by simp)
theorem computableInPolyTime_list_take_bits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List Bool} {fk : α → ℕ}
    (hfL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hfk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (fL x).take (fk x)) := by
  open PolyCombinators in
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (fk x) (fL x).length) :=
    (ComputableInPolyTime.ite (ple hfk (plen hfL)) hfk (plen hfL)).of_eq fun x ↦ by
      by_cases h : fk x ≤ (fL x).length <;> simp [h, Nat.min_def]
  exact (hmin.build_bool_list (pget_d (pfst.comp hfL) psnd)).of_eq fun x ↦ by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, Function.comp_apply]
    exact List.getD_eq_getElem _ _ (lt_of_lt_of_le hi1 (Nat.min_le_right _ _))
private theorem encList_eq_flatMap {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    encList enc xs = xs.flatMap fun x ↦ frameBits (enc x) := by
  induction xs with | nil => simp | cons x xs ih => simp [encList_cons, ih]
private theorem encList_length_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList enc) unaryUnit List.length := by
  open PolyCombinators in
  have hbr : HasCslibEncoding (fun xs : List α ↦ encF0 (xs.map enc)) (encList enc) :=
    HasCslibEncoding.of_framedList fun xs ↦ by simp [encF0, frame0, List.flatMap_map]
  have hraw : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L : List Bool ↦ rawDelimCount (addSent L) ((addSent L).length / 2)) :=
    (computableInPolyTime_addSent.prodMk
      (pdiv (plen computableInPolyTime_addSent) (pconst 2))).comp computableInPolyTime_rawDelimCount
  exact hbr.of_cslib.comp (computableInPolyTime_reencode_along hraw
    (fun xs : List α ↦ encF0 (xs.map enc)) (fun _ ↦ rfl)
    fun xs ↦ by simp only [addSent_encF0, rawDelimCount_encF, List.length_map])
private theorem encList_getD_poly {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) enc
      (fun p : List α × ℕ ↦ p.1.getD p.2 d) := by
  open PolyCombinators in
  have hbr : HasCslibEncoding (fun xs : List α ↦ encF0 (xs.map enc)) (encList enc) :=
    HasCslibEncoding.of_framedList fun xs ↦ by simp [encF0, frame0, List.flatMap_map]
  have hpair := (((pfst (ea := encList enc) (eb := unaryUnit)).comp ((hbr.of_cslib.comp
    (computableInPolyTime_encode_raw _)).comp computableInPolyTime_addSent)).prodMk
    (psnd (ea := encList enc) (eb := unaryUnit))).comp computableInPolyTime_rawExtractBits
  have hite := ComputableInPolyTime.ite (plt psnd (pfst.comp (encList_length_poly enc)))
    (computableInPolyTime_list_take_bits hpair (psub (plen hpair) (pconst 1))) (pconst (enc d))
  exact computableInPolyTime_of_encode_eq hite fun p ↦ by
    dsimp only [Function.comp_apply, id_eq]; change enc (p.1.getD p.2 d) =
      if decide (p.2 < p.1.length) then extF (addSent (encF0 (p.1.map enc))) p.2 else enc d
    rw [addSent_encF0, extF_encF]; by_cases h : p.2 < p.1.length
    · simp only [h, decide_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
private lemma computableInPolyTime_pairFM : ComputableInPolyTime (id : List Bool → List Bool) id
    (fun w : List Bool ↦ w.flatMap fun b ↦ [true, b]) := by
  open PolyCombinators in
  exact ((plen (computableInPolyTime_id _)).build_flatMap_bool
    (polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst [])))).of_eq
    fun w ↦ by
      simp only [id_eq]; induction w with
      | nil => simp
      | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simpa using ih
theorem computableInPolyTime_frameBits_raw :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits :=
  PolyCombinators.papp computableInPolyTime_pairFM (PolyCombinators.pconst [false])
theorem computableInPolyTime_frame1_raw :
    ComputableInPolyTime (id : List Bool → List Bool) id frame1 :=
  PolyCombinators.papp ((PolyCombinators.papp (computableInPolyTime_id _)
    (PolyCombinators.pconst [true])).comp computableInPolyTime_pairFM)
    (PolyCombinators.pconst [false, false])
private theorem build_encList_poly {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {enc : β ↪ List Bool} {N : α → ℕ} {elem : α × ℕ → β}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) enc elem) :
    ComputableInPolyTime ea (encList enc) (fun x ↦ (List.range (N x)).map fun i ↦ elem (x, i)) :=
  computableInPolyTime_of_encode_eq (hN.build_flatMap_bool
    ((helem.comp (computableInPolyTime_encode_raw enc)).comp computableInPolyTime_frameBits_raw))
    fun x ↦ by rw [encList_eq_flatMap, List.flatMap_map]; rfl
private theorem multiTapePolyTime_fst {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.fst : α × β → α) (encPair encA encB) encA :=
  (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩).of_cslib.comp
    (computableInPolyTime_fst encA encB)
private theorem multiTapePolyTime_snd {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.snd : α × β → β) (encPair encA encB) encB :=
  (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩).of_cslib.comp
    (computableInPolyTime_snd encA encB)
private theorem multiTapePolyTime_prod {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : α → γ} (hf : MultiTapePolyTime f encA encB)
    (hg : MultiTapePolyTime g encA encC) :
    MultiTapePolyTime (fun a ↦ (f a, g a)) encA (encPair encB encC) :=
  (hf.prodMk hg).comp (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩).to_cslib
end Helpers
/-! ### 2. Rational-Pair Preorder and Polynomial-Time Median (`approxRatMedian`) -/
section RationalMedian
/-- Normalize a numerator/denominator pair so that a zero denominator becomes `1`. -/
@[expose] def normRatPair (a : ℕ × ℕ) : ℕ × ℕ := (a.1, max a.2 1)
theorem pos_snd_normRatPair (a : ℕ × ℕ) : 0 < (normRatPair a).2 := Nat.lt_of_lt_of_le
    Nat.zero_lt_one (Nat.le_max_right a.2 1)
theorem normRatPair_eq_self {a : ℕ × ℕ} (ha : 0 < a.2) : normRatPair a = a := by
  rcases a with ⟨n, d⟩; simp [normRatPair, Nat.max_eq_left (Nat.succ_le_of_lt ha)]
/-- Total cross-multiplied preorder on rational pairs `ℕ × ℕ`, normalizing zero denominators to
`1` so transitivity holds unconditionally on all pairs. -/
@[expose] def leRatPair (a b : ℕ × ℕ) : Prop := a.1 * max b.2 1 ≤ b.1 * max a.2 1
instance instDecidableRelLeRatPair : DecidableRel leRatPair := fun a b ↦ Nat.decLe (a.1 * max b.2
  1) (b.1 * max a.2 1)
theorem leRatPair_refl (a : ℕ × ℕ) : leRatPair a a := le_rfl
theorem leRatPair_total (a b : ℕ × ℕ) : leRatPair a b ∨ leRatPair b a := Nat.le_total _ _
theorem leRatPair_trans {a b c : ℕ × ℕ} (hab : leRatPair a b) (hbc : leRatPair b c) : leRatPair a c
    := by
  unfold leRatPair at hab hbc ⊢
  have h1 : a.1 * max c.2 1 * max b.2 1 ≤ c.1 * max a.2 1 * max b.2 1 := by
    have := Nat.mul_le_mul_right (max c.2 1) hab; have := Nat.mul_le_mul_right (max a.2 1) hbc
    linarith
  exact Nat.le_of_mul_le_mul_right h1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))
theorem leRatPair_iff_div_le {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : leRatPair a b ↔ (a.1 :
    ℝ) / a.2 ≤ (b.1 : ℝ) / b.2 := by
  unfold leRatPair
  rw [Nat.max_eq_left (Nat.succ_le_of_lt ha), Nat.max_eq_left (Nat.succ_le_of_lt hb),
    div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl
private def ltRatIdx (xs : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  let a := xs.getD i (0, 1); let b := xs.getD j (0, 1)
  decide (leRatPair a b) && (!decide (leRatPair b a) || decide (i < j))
private def ratRank (xs : List (ℕ × ℕ)) (i : ℕ) : ℕ := ((List.range xs.length).filter fun j ↦
    ltRatIdx xs j i).length
private lemma ltRatIdx_irrefl (xs : List (ℕ × ℕ)) (i : ℕ) : ltRatIdx xs i i = false := by
  simp [ltRatIdx, leRatPair_refl]
private lemma ltRatIdx_trichotomy (xs : List (ℕ × ℕ)) {i j : ℕ} (hne : i ≠ j) :
    ltRatIdx xs i j = true ∨ ltRatIdx xs j i = true := by
  have ht := leRatPair_total (xs.getD i (0, 1)) (xs.getD j (0, 1))
  have ho := Nat.lt_or_gt_of_ne hne; simp only [ltRatIdx, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases h1 : leRatPair (xs.getD i (0, 1)) (xs.getD j (0, 1))
  · by_cases h2 : leRatPair (xs.getD j (0, 1)) (xs.getD i (0, 1))
    · rcases ho with hlt | hgt; · exact Or.inl ⟨h1, Or.inr hlt⟩
      · exact Or.inr ⟨h2, Or.inr hgt⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨ht.resolve_left h1, Or.inl h1⟩
private lemma ltRatIdx_asymm (xs : List (ℕ × ℕ)) {i j : ℕ} (h1 : ltRatIdx xs i j = true)
    (h2 : ltRatIdx xs j i = true) : False := by
  simp only [ltRatIdx, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h1 h2
  rcases h1.2 with hna | hij; · exact hna h2.1
  · rcases h2.2 with hnb | hji; · exact hnb h1.1
    · omega
private lemma ltRatIdx_trans (xs : List (ℕ × ℕ)) {i j k : ℕ} (hij : ltRatIdx xs i j = true)
    (hjk : ltRatIdx xs j k = true) : ltRatIdx xs i k = true := by
  simp only [ltRatIdx, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hij hjk ⊢
  refine ⟨leRatPair_trans hij.1 hjk.1, ?_⟩
  by_cases hki : leRatPair (xs.getD k (0, 1)) (xs.getD i (0, 1))
  · right; rcases hij.2 with hna | hlt1; · exact absurd (leRatPair_trans hjk.1 hki) hna
    · rcases hjk.2 with hnb | hlt2; · exact absurd (leRatPair_trans hki hij.1) hnb
      · exact lt_trans hlt1 hlt2
  · exact Or.inl hki
private lemma list_ofFn_finVal (n : ℕ) : List.ofFn (fun k : Fin n ↦ k.val) = List.range n := by
  apply List.ext_getElem <;> simp
private lemma ratRank_eq_finset_card (xs : List (ℕ × ℕ)) (u : ℕ) : ratRank xs u =
    (Finset.univ.filter fun k : Fin xs.length ↦ ltRatIdx xs k.val u = true).card := by
  rw [ratRank, ← List.countP_eq_length_filter, ← list_ofFn_finVal xs.length]
  exact List.countP_ofFn (f := fun k : Fin xs.length ↦ k.val) (p := fun j ↦ ltRatIdx xs j u)
private lemma ratRank_lt_of_ltRatIdx (xs : List (ℕ × ℕ)) {i j : ℕ} (hi : i < xs.length)
    (hij : ltRatIdx xs i j = true) : ratRank xs i < ratRank xs j := by
  rw [ratRank_eq_finset_card, ratRank_eq_finset_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun k hk ↦ Finset.mem_filter.2
    ⟨Finset.mem_univ k, ltRatIdx_trans xs (Finset.mem_filter.1 hk).2 hij⟩, fun heq ↦ ?_⟩)
  have h : (⟨i, hi⟩ : Fin xs.length) ∈ Finset.univ.filter (fun k : Fin xs.length ↦
    ltRatIdx xs k.val i = true) := heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
  have h' := (Finset.mem_filter.1 h).2; rw [ltRatIdx_irrefl] at h'; cases h'
private lemma ratRank_lt_length (xs : List (ℕ × ℕ)) {i : ℕ} (hi : i < xs.length) :
    ratRank xs i < xs.length := by
  have hlt : (Finset.univ.filter fun k : Fin xs.length ↦ ltRatIdx xs k.val i = true).card <
      (Finset.univ : Finset (Fin xs.length)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq ↦ by
      have h : (⟨i, hi⟩ : Fin xs.length) ∈ Finset.univ.filter (fun k : Fin xs.length ↦
        ltRatIdx xs k.val i = true) := by rw [heq]; exact Finset.mem_univ _
      have h' := (Finset.mem_filter.1 h).2; rw [ltRatIdx_irrefl] at h'; cases h'⟩)
  simpa [ratRank_eq_finset_card] using hlt
private lemma exists_unique_ratRank (xs : List (ℕ × ℕ)) {m : ℕ} (hm : m < xs.length) :
    ∃ i < xs.length, ratRank xs i = m := by
  have hinj : Function.Injective (fun i : Fin xs.length ↦
      (⟨ratRank xs i.val, ratRank_lt_length xs i.isLt⟩ : Fin xs.length)) := fun i j hij ↦ by
    by_contra hne; have hval : ratRank xs i.val = ratRank xs j.val := congrArg Fin.val hij
    rcases ltRatIdx_trichotomy xs (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hval (ne_of_lt (ratRank_lt_of_ltRatIdx xs i.isLt hlt))
    · exact absurd hval (ne_of_gt (ratRank_lt_of_ltRatIdx xs j.isLt hgt))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨m, hm⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩
/-- The **lower-upper median** of a list of rational pairs `(num, den) : ℕ × ℕ`: selects the
order statistic of rank `xs.length / 2` under `leRatPair` (with ties broken by index, defaulting
to `(0, 1)` on `[]`) and normalizes a zero denominator to `1`. -/
def approxRatMedian (xs : List (ℕ × ℕ)) : ℕ × ℕ := if xs.isEmpty then (0, 1) else
    let idx := findFirstLt xs.length fun i ↦ decide (ratRank xs i = xs.length / 2)
    normRatPair (xs.getD idx (0, 1))
theorem pos_snd_approxRatMedian (xs : List (ℕ × ℕ)) : 0 < (approxRatMedian xs).2 := by
  unfold approxRatMedian; split_ifs
  · decide
  · exact pos_snd_normRatPair _
theorem computableInPolyTime_normRatPair : MultiTapePolyTime normRatPair (encPair encNat encNat)
    (encPair encNat encNat) := by
  open PolyCombinators in
  let hNat : HasCslibEncoding encodeBinaryNat encNat := ⟨computableInPolyTime_id _,
    computableInPolyTime_id _⟩
  have hP := @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ hNat hNat
  have h2 : ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
    (fun p : ℕ × ℕ ↦ max p.2 1) := (ComputableInPolyTime.ite ((psnd.prodMk (pconst 0)).comp
    computableInPolyTime_eq_binNat) (pconst 1) psnd).of_eq fun ⟨_, d⟩ ↦ by cases d <;> simp
  exact (hP.of_cslib.comp (pfst.prodMk h2)).comp hP.to_cslib
theorem computableInPolyTime_decide_leRatPair :
    MultiTapePolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ decide (leRatPair p.1 p.2))
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
  open PolyCombinators in
  let hN : HasCslibEncoding encodeBinaryNat encNat :=
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
  have hP := @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ hN hN
  have hIn := @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ hP hP
  have hBool : HasCslibEncoding encodeBool encBool := inferInstance
  set eIn := encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat)
    (encodeProdList encodeBinaryNat encodeBinaryNat)
  have hmax : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ},
      ComputableInPolyTime ea encodeBinaryNat f →
      ComputableInPolyTime ea encodeBinaryNat (fun x ↦ max (f x) 1) := fun {α αΓ} _ {ea} {f} hf ↦
    (ComputableInPolyTime.ite ((hf.prodMk (pconst 0)).comp computableInPolyTime_eq_binNat)
      (pconst 1) hf).of_eq fun x ↦ by cases h : f x <;> simp [h]
  exact (hIn.of_cslib.comp (((((pfst.comp pfst : ComputableInPolyTime eIn _ _).prodMk
    (hmax (psnd.comp psnd))).comp computableInPolyTime_mul_binNat).prodMk
    (((psnd.comp pfst : ComputableInPolyTime eIn _ _).prodMk (hmax (pfst.comp psnd))).comp
      computableInPolyTime_mul_binNat)).comp computableInPolyTime_le_binNat)).comp hBool.to_cslib
/-- `approxRatMedian` is computable in polynomial time on framed lists of binary pairs. -/
theorem computableInPolyTime_approxRatMedian : MultiTapePolyTime approxRatMedian
    (encList (encPair encNat encNat)) (encPair encNat encNat) := by
  open PolyCombinators in
  set eList := encList (encPair encNat encNat)
  have hBool : HasCslibEncoding encodeBool encBool := inferInstance
  have hle : ComputableInPolyTime (encodeProdList (encPair encNat encNat) (encPair encNat encNat))
      encodeBool (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ decide (leRatPair p.1 p.2)) :=
    ((@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
      ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩).to_cslib.comp
      computableInPolyTime_decide_leRatPair).comp hBool.of_cslib
  have hltIdx : ComputableInPolyTime (encodeProdList (encodeProdList eList unaryUnit) unaryUnit)
      encodeBool (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ ltRatIdx q.1.1 q.2 q.1.2) := by
    set eQ := encodeProdList (encodeProdList eList unaryUnit) unaryUnit
    have hxs : ComputableInPolyTime eQ eList (fun q ↦ q.1.1) := pfst.comp pfst
    have hi : ComputableInPolyTime eQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hj : ComputableInPolyTime eQ unaryUnit (fun q ↦ q.2) := psnd
    have ha := (hxs.prodMk hj).comp (encList_getD_poly (encPair encNat encNat) (0, 1))
    have hb := (hxs.prodMk hi).comp (encList_getD_poly (encPair encNat encNat) (0, 1))
    have hnotba : ComputableInPolyTime eQ encodeBool _ :=
      ComputableInPolyTime.ite ((hb.prodMk ha).comp hle) (pconst false) (pconst true)
    exact (ComputableInPolyTime.ite ((ha.prodMk hb).comp hle)
      (ComputableInPolyTime.ite hnotba (pconst true) (plt hj hi)) (pconst false)).of_eq fun q ↦ by
        simp [Function.comp_apply, ltRatIdx]
  have hlen := encList_length_poly (encPair encNat encNat)
  have hrank : ComputableInPolyTime (encodeProdList eList unaryUnit) unaryUnit
      (fun p : List (ℕ × ℕ) × ℕ ↦ ratRank p.1 p.2) := (pfst.comp hlen).count_lt hltIdx
  have hidx := computableInPolyTime_findFirst_lt hlen (peq hrank (pdiv (pfst.comp hlen) (pconst 2)))
  have hsel := (((computableInPolyTime_id eList).prodMk hidx).comp
    (encList_getD_poly (encPair encNat encNat) (0, 1))).comp computableInPolyTime_normRatPair
  exact (ComputableInPolyTime.ite ((peq hlen (pconst 0)).of_eq (g := fun xs : List (ℕ × ℕ) ↦
    xs.isEmpty) fun xs ↦ by cases xs <;> simp) (pconst (0, 1)) hsel).of_eq fun xs ↦ by
      simp [approxRatMedian]
/-- The encoded bit-length of `approxRatMedian xs` is bounded by `M + 3` whenever every entry of
`xs` has encoded bit-length at most `M`, independent of `xs.length`. -/
theorem length_enc_approxRatMedian_le {xs : List (ℕ × ℕ)} {M : ℕ} (hM : ∀ x ∈ xs, (encPair encNat
    encNat x).length ≤ M) : (encPair encNat encNat (approxRatMedian xs)).length ≤ M + 3 := by
  cases xs with
  | nil =>
    have hlen : (encPair encNat encNat (0, 1)).length = 2 := by
      simp [encPair_apply, frameBits, encNat_apply, encodeBinaryNat_def]
    rw [show approxRatMedian [] = (0, 1) from rfl, hlen]; omega
  | cons a tl =>
    set xs' := a :: tl
    have hm : xs'.length / 2 < xs'.length := Nat.div_lt_self (Nat.succ_pos _) (by omega)
    obtain ⟨i, hi, hri⟩ := exists_unique_ratRank xs' hm
    have hidx_lt : findFirstLt xs'.length (fun j ↦ decide (ratRank xs' j = xs'.length / 2)) <
      xs'.length := ((findFirstLt_spec xs'.length _).1 ⟨i, hi, decide_eq_true hri⟩).1
    set y := xs'.getD (findFirstLt xs'.length fun j ↦ decide (ratRank xs' j = xs'.length / 2)) (0,
      1)
    have hy_le : (encPair encNat encNat y).length ≤ M := hM y (by
      simp only [y, List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt)
    rw [show approxRatMedian xs' = normRatPair y by simp [approxRatMedian, xs', y]]
    rcases y with ⟨n, d⟩
    by_cases hd : d = 0
    · subst hd
      have hlen0 : (encPair encNat encNat (n, 0)).length = (frameBits (encNat n)).length := by
        simp [encPair_apply, encNat_apply, encodeBinaryNat_def]
      have hlen1 : (encPair encNat encNat (n, 1)).length = (frameBits (encNat n)).length + 1 := by
        simp [encPair_apply, encNat_apply, encodeBinaryNat_def]
      simp only [normRatPair, Nat.max_eq_right (Nat.zero_le 1), hlen1]; rw [hlen0] at hy_le; omega
    · rw [normRatPair_eq_self (Nat.pos_of_ne_zero hd)]; omega
/-- Exact natural-number characterization of `ApproxWithin c p num den` for `0 < p`. -/
theorem approxWithin_iff_nat {c p num den : ℕ} (hp : 0 < p) : ApproxWithin c p num den ↔ 0 < den ∧
    c * den * p ≤ num * p + c * den ∧ num * p ≤ c * den * p + c * den := by
  unfold ApproxWithin; constructor
  · rintro ⟨hden, hle⟩; rw [abs_le] at hle
    have hdp : (0 : ℝ) < (den : ℝ) * p := mul_pos (by exact_mod_cast hden) (by exact_mod_cast hp)
    have h1 := mul_le_mul_of_nonneg_right hle.1 hdp.le
    have h2 := mul_le_mul_of_nonneg_right hle.2 hdp.le
    have : ((num : ℝ) / den - c) * (den * p) = (num : ℝ) * p - (c : ℝ) * den * p := by field_simp
    have : (c : ℝ) / p * (den * p) = (c : ℝ) * den := by field_simp
    exact ⟨hden, by exact_mod_cast (by linarith : (c : ℝ) * den * p ≤ (num : ℝ) * p + c * den),
      by exact_mod_cast (by linarith : (num : ℝ) * p ≤ (c : ℝ) * den * p + c * den)⟩
  · rintro ⟨hden, hlo, hhi⟩; refine ⟨hden, abs_le.2 ⟨?_, ?_⟩⟩
    all_goals
      have hdp : (0 : ℝ) < (den : ℝ) * p := mul_pos (by exact_mod_cast hden) (by exact_mod_cast hp)
      have : (c : ℝ) * den * p ≤ (num : ℝ) * p + (c : ℝ) * den := by exact_mod_cast hlo
      have : (num : ℝ) * p ≤ (c : ℝ) * den * p + (c : ℝ) * den := by exact_mod_cast hhi
      refine le_of_mul_le_mul_right ?_ hdp
      have : ((num : ℝ) / den - c) * (den * p) = (num : ℝ) * p - (c : ℝ) * den * p := by field_simp
      have : (c : ℝ) / p * (den * p) = (c : ℝ) * den := by field_simp
      linarith
/-- Executable Boolean test for `ApproxWithin c p x.1 x.2` (exact when `0 < p`). -/
def approxWithinBool (c p : ℕ) (x : ℕ × ℕ) : Bool :=
  decide (0 < x.2) && decide (c * x.2 * p ≤ x.1 * p + c * x.2) &&
    decide (x.1 * p ≤ c * x.2 * p + c * x.2)
theorem approxWithinBool_eq_true_iff {c p : ℕ} (hp : 0 < p) (x : ℕ × ℕ) : approxWithinBool c p x =
    true ↔ ApproxWithin c p x.1 x.2 := by
  simp only [approxWithinBool, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact (approxWithin_iff_nat hp).symm
/-- **Majority correctness of `approxRatMedian`**: if strictly more than half of the pairs in `xs`
satisfy `ApproxWithin c p`, then `approxRatMedian xs` also satisfies `ApproxWithin c p`. -/
theorem approxWithin_approxRatMedian {c p : ℕ} {xs : List (ℕ × ℕ)} (hgood : ∀ x ∈ xs,
    (approxWithinBool c p x = true → ApproxWithin c p x.1 x.2)) (hmaj : xs.length < 2 * xs.countP
    (approxWithinBool c p)) : ApproxWithin c p (approxRatMedian xs).1 (approxRatMedian xs).2 := by
  have hpos : 0 < xs.length := by
    by_contra h0; have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp at hmaj
  have hne : xs.isEmpty = false := by cases xs with | nil => simp at hpos | cons _ _ => rfl
  set m := xs.length / 2; have hm : m < xs.length := Nat.div_lt_self hpos (by omega)
  obtain ⟨i₀, hi₀, hri₀⟩ := exists_unique_ratRank xs hm
  set idx := findFirstLt xs.length fun i ↦ decide (ratRank xs i = m)
  have hspec := (findFirstLt_spec xs.length (fun i ↦ decide (ratRank xs i = m))).1
    ⟨i₀, hi₀, decide_eq_true hri₀⟩
  have hidx_lt : idx < xs.length := hspec.1
  have hidx_rank : ratRank xs idx = m := decide_eq_true_eq.mp hspec.2.1
  set G : Finset (Fin xs.length) := Finset.univ.filter fun k ↦
    approxWithinBool c p (xs.getD k.val (0, 1)) = true
  have hG_maj : xs.length < 2 * G.card := by
    have hG_card : G.card = xs.countP (approxWithinBool c p) := by
      rw [← List.countP_ofFn (f := fun k : Fin xs.length ↦ xs.getD k.val (0, 1))]
      exact congrArg _ (List.ext_getElem (by simp) fun k _ hk2 ↦ by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hk2])
    omega
  set LtSet : Finset (Fin xs.length) := Finset.univ.filter fun k ↦ ltRatIdx xs k.val idx = true
  set GtSet : Finset (Fin xs.length) := Finset.univ.filter fun k ↦ ltRatIdx xs idx k.val = true
  have hLt_card : LtSet.card = m := (ratRank_eq_finset_card xs idx).symm.trans hidx_rank
  have hdisj : Disjoint LtSet (insert ⟨idx, hidx_lt⟩ GtSet) :=
    Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
      have hlt1 := (Finset.mem_filter.mp hk1).2; rcases Finset.mem_insert.mp hk2 with rfl | hgt2
      · rw [ltRatIdx_irrefl] at hlt1; cases hlt1
      · exact ltRatIdx_asymm xs hlt1 (Finset.mem_filter.mp hgt2).2
  have hsum_le : LtSet.card + (GtSet.card + 1) ≤ xs.length := by
    have hcu := Finset.card_le_univ (LtSet ∪ insert ⟨idx, hidx_lt⟩ GtSet)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_insert_of_notMem (by simp [GtSet, ltRatIdx_irrefl]), Fintype.card_fin] at hcu
    omega
  have hex_lo : ∃ k ∈ G, ¬ ltRatIdx xs idx k.val = true := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show G ⊆ GtSet from fun k hk ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ k, hall k hk⟩); omega
  have hex_hi : ∃ k ∈ G, ¬ ltRatIdx xs k.val idx = true := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show G ⊆ LtSet from fun k hk ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ k, hall k hk⟩); omega
  obtain ⟨k₁, hk₁G, hk₁not⟩ := hex_lo; obtain ⟨k₂, hk₂G, hk₂not⟩ := hex_hi
  have hk₁_good := hgood _ (by rw [List.getD_eq_getElem _ _ k₁.isLt]; exact List.getElem_mem _)
    (Finset.mem_filter.mp hk₁G).2
  have hk₂_good := hgood _ (by rw [List.getD_eq_getElem _ _ k₂.isLt]; exact List.getElem_mem _)
    (Finset.mem_filter.mp hk₂G).2
  have hle_of : ∀ a b, ¬ ltRatIdx xs b a = true → leRatPair (xs.getD a (0, 1)) (xs.getD b (0, 1)) :=
    fun a b hnot ↦ by
      by_cases h : a = b; · rw [h]; exact leRatPair_refl _
      · rcases ltRatIdx_trichotomy xs h with hlt | hgt
        · simp only [ltRatIdx, Bool.and_eq_true, decide_eq_true_eq] at hlt; exact hlt.1
        · exact absurd hgt hnot
  rw [show approxRatMedian xs = normRatPair (xs.getD idx (0, 1)) by
    simp [approxRatMedian, hne, idx, m]]
  have hpos_m : 0 < (normRatPair (xs.getD idx (0, 1))).2 := pos_snd_normRatPair _
  have hdiv1 := (leRatPair_iff_div_le hk₁_good.1 hpos_m).1
    (by simpa [leRatPair, normRatPair, max_assoc] using hle_of k₁.val idx hk₁not)
  have hdiv2 := (leRatPair_iff_div_le hpos_m hk₂_good.1).1
    (by simpa [leRatPair, normRatPair, max_assoc] using hle_of idx k₂.val hk₂not)
  exact ⟨hpos_m, abs_le.2
    ⟨by linarith [(abs_le.1 hk₁_good.2).1], by linarith [(abs_le.1 hk₂_good.2).2]⟩⟩
end RationalMedian
/-! ### 3. Promise FPTAS, Promise FPRAS, and Median Confidence Amplification -/
section Schemes
variable {α β γ : Type}
/-- Deterministic `FPTAS` for `(P, f)` on instances encoded by `enc`. -/
@[expose] def IsPromiseFPTAS (enc : α ↪ List Bool) (P : Set α) (f : α → ℕ)
    (A : α → ℕ → ℕ × ℕ) : Prop :=
  MultiTapePolyTime (Function.uncurry A) (encPair enc encUnary) (encPair encNat encNat) ∧ ∀ x ∈ P,
    ∀ p, 0 < p → ApproxWithin (f x) p (A x p).1 (A x p).2
@[expose] def PromiseFPTAS (enc : α ↪ List Bool) (P : Set α) : Set (α → ℕ) :=
  {f | ∃ A, IsPromiseFPTAS enc P f A}
@[expose] def FPTAS (enc : α ↪ List Bool) : Set (α → ℕ) := PromiseFPTAS enc Set.univ
/-- `FPRAS` for a promise counting problem `(P, f)`, matching `IsFPRAS` on `Set.univ`. -/
@[expose] def IsPromiseFPRAS (enc : α ↪ List Bool) (P : Set α) (f : α → ℕ)
    (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  IsPPTOn (encPair enc (encPair encUnary encUnary)) (encPair encNat encNat)
    (Function.uncurry fun x ↦ Function.uncurry (A x)) ∧ ∀ x ∈ P, ∀ p t, 0 < p → 1 - (1 / 2 : ℝ) ^ t
      ≤ ((ProbComp.eval (A x p t)).toOuterMeasure {out | ApproxWithin (f x) p out.1 out.2}).toReal
@[expose] def PromiseFPRAS (enc : α ↪ List Bool) (P : Set α) : Set (α → ℕ) :=
  {f | ∃ A, IsPromiseFPRAS enc P f A}
theorem isPromiseFPRAS_univ_iff {enc : α ↪ List Bool} {f : α → ℕ}
    {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)} : IsPromiseFPRAS enc Set.univ f A ↔ IsFPRAS enc f A := by
  simp [IsPromiseFPRAS, IsFPRAS]
theorem promiseFPRAS_univ_eq (enc : α ↪ List Bool) : PromiseFPRAS enc Set.univ = FPRAS enc := by
  ext f; simp [PromiseFPRAS, FPRAS, isPromiseFPRAS_univ_iff]
theorem promiseFPTAS_subset_promiseFPRAS {enc : α ↪ List Bool} {P : Set α} :
    PromiseFPTAS enc P ⊆ PromiseFPRAS enc P := by
  rintro f ⟨A, hA_poly, hA_acc⟩
  refine ⟨fun x p _ ↦ ProbComp.pure (A x p), ⟨computableInPolyTime_const _ encUnary 0,
    (multiTapePolyTime_prod ((multiTapePolyTime_fst _ _).comp (multiTapePolyTime_fst _ _))
      (((multiTapePolyTime_fst _ _).comp (multiTapePolyTime_snd _ _)).comp
        (multiTapePolyTime_fst _ _))).comp hA_poly⟩, fun x hx p t hp ↦ ?_⟩
  rw [probComp_eval_pure, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_ofPred_eq, hA_acc x hx p hp, ↓reduceIte, ENNReal.toReal_one]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t by positivity]
/-- **Constant-confidence (`3 / 4`) FPRAS** on a promise `P`. -/
@[expose] def IsBoundedErrorFPRAS (enc : α ↪ List Bool) (P : Set α) (f : α → ℕ)
    (Z : α → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  IsPPTOn (encPair enc encUnary) (encPair encNat encNat) (Function.uncurry Z) ∧ ∀ x ∈ P, ∀ p,
    0 < p → 3 / 4 ≤ ((ProbComp.eval (Z x p)).toOuterMeasure
      {out | ApproxWithin (f x) p out.1 out.2}).toReal
/-- **Real-parameter `(1 ± ε)` guarantee** at `p = ⌈ε⁻¹⌉₊` with confidence `3 / 4`. -/
theorem IsBoundedErrorFPRAS.approx_real {enc : α ↪ List Bool} {P : Set α} {f : α → ℕ}
    {Z : α → ℕ → ProbComp (ℕ × ℕ)} (hZ : IsBoundedErrorFPRAS enc P f Z) {x : α} (hx : x ∈ P)
    {ε : ℝ} (hε : 0 < ε) : 3 / 4 ≤ ((ProbComp.eval (Z x ⌈ε⁻¹⌉₊)).toOuterMeasure
      {out | 0 < out.2 ∧ (1 - ε) * (f x : ℝ) ≤ (out.1 : ℝ) / out.2 ∧
        (out.1 : ℝ) / out.2 ≤ (1 + ε) * (f x : ℝ)}).toReal := by
  have hp : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hε); have hinv : (1 : ℝ) / ⌈ε⁻¹⌉₊ ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hp), ← div_le_iff₀' hε, one_div]; exact Nat.le_ceil _
  refine (hZ.2 x hx _ hp).trans (pmf_toOuterMeasure_toReal_mono _ ?_); rintro ⟨num, den⟩ ⟨hden, hle⟩
  have hbd : (f x : ℝ) / ⌈ε⁻¹⌉₊ ≤ ε * (f x : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
  rw [abs_le] at hle; exact ⟨hden, by linarith, by linarith⟩
/-- Collect `k` independent draws from a `PMF` into a list. -/
@[expose] noncomputable def iterCollect {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure [] | k + 1 => μ.bind fun x ↦ (iterCollect μ k).map (x :: ·)
lemma mem_support_iterCollect {α : Type*} {μ : PMF α} : ∀ {t xs}, xs ∈ (iterCollect μ t).support →
    ∀ a ∈ xs, a ∈ μ.support
  | 0, xs, hxs, a, ha => by
    simp only [iterCollect, PMF.mem_support_pure_iff] at hxs; subst hxs; cases ha
  | t + 1, xs, hxs, a, ha => by
    simp only [iterCollect, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hxs
    obtain ⟨x, hx, r, hr, rfl⟩ := hxs; rcases List.mem_cons.1 ha with rfl | h'; · exact hx
    · exact mem_support_iterCollect hr a h'
lemma uniformPMF_fin_map_eq_iterCollect {k : ℕ} {α β : Type*} [Fintype α] [Nonempty α] (f : α → β)
    : (uniformPMF (Fin k → α)).map (fun r ↦ (List.finRange k).map fun i ↦ f (r i)) = iterCollect
    ((uniformPMF α).map f) k := by
  induction k with
  | zero => simp only [iterCollect, List.finRange_zero, List.map_nil]; exact PMF.map_const _ _
  | succ k ih =>
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv (fun _ ↦ α)
    have hcons : (fun r : Fin (k + 1) → α ↦ (List.finRange (k + 1)).map fun i ↦ f (r i)) ∘ e = fun
      p : α × (Fin k → α) ↦ f p.1 :: (List.finRange k).map fun i ↦ f (p.2 i) :=
      funext fun ⟨a, rest⟩ ↦ by
        simp only [Function.comp_apply, List.finRange_succ, List.map_cons, List.map_map, e,
          Fin.consEquiv_apply, Fin.cons_zero]; rfl
    rw [← uniformPMF_map_equiv e, PMF.map_comp, hcons, uniformPMF_prod, PMF.map_bind]
    simp only [iterCollect, PMF.bind_map, ← ih]; refine pmf_bind_congr fun a _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [PMF.map_comp, PMF.map_comp]; rfl
private noncomputable def stepW (b : Bool) : ℝ≥0∞ := if b then (1 / 2 : ℝ≥0∞) else 2
private noncomputable def listW {α : Type*} (good : α → Bool) : List α → ℝ≥0∞
  | [] => 1 | x :: xs => stepW (good x) * listW good xs
lemma ennreal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
private lemma four_pow_listW {α : Type*} (good : α → Bool) (xs : List α) :
    (4 : ℝ≥0∞) ^ (xs.countP good) * listW good xs = (2 : ℝ≥0∞) ^ xs.length := by
  induction xs with
  | nil => simp [listW]
  | cons x xs ih =>
    cases hx : good x
    · simp only [List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, listW, stepW,
        List.length_cons, pow_succ']; rw [← ih]; ring
    · simp only [List.countP_cons, hx, ↓reduceIte, listW, stepW, List.length_cons, pow_succ']
      have h42 : (4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 2 := by
        rw [← ennreal_half, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      rw [show (4 : ℝ≥0∞) * 4 ^ xs.countP good * (1 / 2 * listW good xs) =
        ((4 : ℝ≥0∞) * (1 / 2)) * (4 ^ xs.countP good * listW good xs) by ring, h42, ih]
private lemma one_le_listW {α : Type*} {good : α → Bool} {xs : List α}
    (h : 2 * xs.countP good ≤ xs.length) : (1 : ℝ≥0∞) ≤ listW good xs := by
  have hp : (4 : ℝ≥0∞) ^ (xs.countP good) ≤ (2 : ℝ≥0∞) ^ xs.length := by
    rw [show (4 : ℝ≥0∞) ^ xs.countP good = (2 : ℝ≥0∞) ^ (2 * xs.countP good) by
      rw [pow_mul]; norm_num]; exact pow_le_pow_right₀ (by norm_num) h
  by_contra! hlt
  have hst := ENNReal.mul_lt_mul_left (a := (4 : ℝ≥0∞) ^ xs.countP good) (by positivity)
    (ENNReal.pow_ne_top (by norm_num)) hlt
  rw [mul_comm, four_pow_listW, one_mul] at hst; exact not_le_of_gt hst hp
private lemma tsum_stepW_le {α : Type*} (μ : PMF α) (good : α → Bool)
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {a | good a = true}).toReal) :
    (∑' a, μ a * stepW (good a)) ≤ ENNReal.ofReal (7 / 8) := by
  set G : Set α := {a | good a = true}; have hsumR := pmf_toReal_add_compl μ G
  have hpt : (fun a ↦ μ a * stepW (good a)) =
      fun a ↦ (1 / 2 : ℝ≥0∞) * G.indicator μ a + 2 * Gᶜ.indicator μ a := by
    ext a; by_cases ha : good a = true <;> simp [G, stepW, ha, mul_comm]
  rw [hpt, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← PMF.toOuterMeasure_apply,
    ← PMF.toOuterMeasure_apply, ← ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top μ G),
    ← ENNReal.ofReal_toReal (pmf_toOuterMeasure_ne_top μ Gᶜ), ← ennreal_half,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
private lemma tsum_iterCollect_listW_le {α : Type*} (μ : PMF α) (good : α → Bool)
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {a | good a = true}).toReal) (k : ℕ) :
    (∑' xs, iterCollect μ k xs * listW good xs) ≤ (ENNReal.ofReal (7 / 8)) ^ k := by
  induction k with
  | zero => simp [iterCollect, listW]
  | succ k ih =>
    have hmap : ∀ a : α, (∑' xs, ((iterCollect μ k).map (a :: ·)) xs * listW good xs) =
        stepW (good a) * (∑' acc, iterCollect μ k acc * listW good acc) := fun a ↦ by
      rw [pmf_map_expect]
      simp_rw [listW, ← mul_assoc, mul_comm (iterCollect μ k _) (stepW _), mul_assoc]
      exact ENNReal.tsum_mul_left
    have hlhs : (∑' xs, iterCollect μ (k + 1) xs * listW good xs) =
        (∑' a, μ a * stepW (good a)) * (∑' acc, iterCollect μ k acc * listW good acc) := by
      simp only [iterCollect, PMF.bind_apply]
      rw [tsum_congr fun _ ↦ ENNReal.tsum_mul_right.symm, tsum_comm, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun a ↦ by
        simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left, hmap a, ← mul_assoc]
    rw [hlhs, pow_succ']; exact mul_le_mul' (tsum_stepW_le μ good hprob) ih
/-- **Exponential-moment majority bound**: `6 * t` independent draws with per-sample accuracy
`≥ 3 / 4` fail `approxRatMedian` accuracy with probability at most `(1 / 2) ^ t`. -/
theorem iterCollect_approxRatMedian_failure_le {c p : ℕ} (hp : 0 < p) (μ : PMF (ℕ × ℕ))
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {out | ApproxWithin c p out.1 out.2}).toReal) (t : ℕ) :
    ((iterCollect μ (6 * t)).map approxRatMedian).toOuterMeasure
      {out | ApproxWithin c p out.1 out.2}ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ t := by
  set good := approxWithinBool c p
  have hge : {out : ℕ × ℕ | ApproxWithin c p out.1 out.2} = {out | good out = true} :=
    Set.ext fun out ↦ (approxWithinBool_eq_true_iff hp out).symm
  rw [PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (μ := (iterCollect μ (6 * t)).toOuterMeasure)
    (t := {xs | ¬ (xs.length < 2 * xs.countP good)}) fun xs hxs ↦ ?_).trans ?_
  · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hxs ⊢
    exact fun hmaj ↦ hxs (approxWithin_approxRatMedian
      (fun y _ hy ↦ (approxWithinBool_eq_true_iff hp y).1 hy) hmaj)
  · rw [PMF.toOuterMeasure_apply]
    have hpt : ∀ xs : List (ℕ × ℕ), ({xs : List (ℕ × ℕ) | ¬ (xs.length < 2 * xs.countP good)} :
        Set _).indicator (iterCollect μ (6 * t)) xs ≤ iterCollect μ (6 * t) xs * listW good xs :=
      fun xs ↦ by
        by_cases hb : ¬ (xs.length < 2 * xs.countP good)
        · rw [Set.indicator_of_mem hb]
          simpa using mul_le_mul' le_rfl (one_le_listW (Nat.not_lt.1 hb)) (a := iterCollect μ _ xs)
        · rw [Set.indicator_of_notMem hb]; exact zero_le
    have h78 : (ENNReal.ofReal (7 / 8)) ^ 6 ≤ (1 / 2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_pow (by norm_num), ← ennreal_half]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact (tsum_le_tsum hpt).trans ((tsum_iterCollect_listW_le μ good (hge ▸ hprob) _).trans
      ((pow_mul _ 6 t).le.trans (pow_le_pow_left₀ (by positivity) h78 t)))
/-- **Median confidence amplification for `PromiseFPRAS`** (Jerrum, Valiant, and Vazirani 1986,
Lemma 6.1): taking the median `approxRatMedian` of `6 * (t + 1)` independent runs boosts success
probability `3 / 4` to `1 - (1 / 2) ^ (t + 1) ≥ 1 - (1 / 2) ^ t`. Consequently, `(P, f)` admits a
`PromiseFPRAS` if and only if it admits a `(3 / 4)`-confidence `IsBoundedErrorFPRAS`. -/
theorem mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS {enc : α ↪ List Bool} {P : Set α}
    {f : α → ℕ} : f ∈ PromiseFPRAS enc P ↔ ∃ Z, IsBoundedErrorFPRAS enc P f Z := by
  constructor
  · rintro ⟨A, hA_ppt, hA_prob⟩; refine ⟨fun x p ↦ A x p 2, ⟨?_, ?_⟩, fun x hx p hp ↦ ?_⟩
    · exact (multiTapePolyTime_prod (multiTapePolyTime_fst _ _) (multiTapePolyTime_prod
        (multiTapePolyTime_snd _ _) (computableInPolyTime_const _ encUnary 2))).comp hA_ppt.1
    · exact (multiTapePolyTime_prod (multiTapePolyTime_prod
        ((multiTapePolyTime_fst _ _).comp (multiTapePolyTime_fst _ _))
        (multiTapePolyTime_prod ((multiTapePolyTime_fst _ _).comp (multiTapePolyTime_snd _ _))
          (computableInPolyTime_const _ encUnary 2))) (multiTapePolyTime_snd _ _)).comp hA_ppt.2
    · have h := hA_prob x hx p 2 hp; linarith [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num]
  · rintro ⟨Z, hZ_ppt, hZ_prob⟩; let A (x : α) (p t : ℕ) : ProbComp (ℕ × ℕ) :=
      let k := 6 * (t + 1); let W := (Z x p).coins
      { coins := k * W
        run := fun bs ↦ approxRatMedian ((List.range k).map fun i ↦
          (Z x p).run ((bs.drop (i * W)).take W)) }
    refine ⟨A, ⟨?_, ?_⟩, fun x hx p t hp ↦ ?_⟩
    · open PolyCombinators in
      have hU : HasCslibEncoding unaryUnit encUnary := inferInstance
      have hxp := multiTapePolyTime_prod (multiTapePolyTime_fst enc (encPair encUnary encUnary))
        ((multiTapePolyTime_snd _ _).comp (multiTapePolyTime_fst _ _))
      have ht := ((multiTapePolyTime_snd enc (encPair encUnary encUnary)).comp
        (multiTapePolyTime_snd encUnary encUnary)).comp hU.of_cslib
      have hW := (hxp.comp hZ_ppt.1).comp hU.of_cslib
      exact (pmul (pmul (pconst 6) (padd ht (pconst 1))) hW).comp hU.to_cslib
    · open PolyCombinators in
      have hU : HasCslibEncoding unaryUnit encUnary := inferInstance
      set eIn := encPair (encPair enc (encPair encUnary encUnary)) encBits
      have hq := multiTapePolyTime_fst (encPair enc (encPair encUnary encUnary)) encBits
      have hbs : ComputableInPolyTime eIn (id : List Bool → List Bool) (fun r ↦ r.2) :=
        multiTapePolyTime_snd _ _
      have hxp := multiTapePolyTime_prod (hq.comp (multiTapePolyTime_fst _ _))
        ((hq.comp (multiTapePolyTime_snd _ _)).comp (multiTapePolyTime_fst _ _))
      have ht := ((hq.comp (multiTapePolyTime_snd _ _)).comp
        (multiTapePolyTime_snd _ _)).comp hU.of_cslib
      have hW := (hxp.comp hZ_ppt.1).comp hU.of_cslib
      have hslice := computableInPolyTime_list_take_bits
        (polyTime_list_drop (pfst.comp hbs) (pmul psnd (pfst.comp hW))) (pfst.comp hW)
      have helem := (((pfst.comp hxp).prodMk hslice).comp (@instHasCslibEncodingProd _ _ _ _ _ _ _ _
        _ _ ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
        (inferInstance : HasCslibEncoding (id : List Bool → List Bool) encBits)).to_cslib).comp
        hZ_ppt.2
      exact (build_encList_poly (pmul (pconst 6) (padd ht (pconst 1))) helem).comp
        computableInPolyTime_approxRatMedian
    · let k := 6 * (t + 1); let W := (Z x p).coins
      let e : (Fin (k * W) → Bool) ≃ (Fin k → Fin W → Bool) := (Equiv.arrowCongr
        finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
      have hrun : (fun tape : Fin (k * W) → Bool ↦ (A x p t).run (List.ofFn tape)) =
        (approxRatMedian ∘ fun blk : Fin k → Fin W → Bool ↦ (List.finRange k).map fun i ↦ (Z x
        p).run (List.ofFn (blk i))) ∘ e := funext fun tape ↦ congrArg approxRatMedian <|
        List.ext_getElem (by simp [k]) fun i hi _ ↦ by
          have hik : i < k := by simpa [k] using hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
          congr 1; refine List.ext_getElem (by
            have := Nat.mul_le_mul_right W hik; rw [Nat.succ_mul] at this
            simp only [List.length_take, List.length_drop, List.length_ofFn, W] at this ⊢; omega)
            fun j hj _ ↦ by
            simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, e,
              Equiv.trans_apply, Equiv.curry_apply]
            congr 1; apply Fin.ext; simp [finProdFinEquiv]; ring
      have hev : (A x p t).eval = (iterCollect (Z x p).eval k).map approxRatMedian := by
        dsimp only [ProbComp.eval]
        rw [hrun, ← PMF.map_comp, uniformPMF_map_equiv e, ← PMF.map_comp,
          uniformPMF_fin_map_eq_iterCollect (fun r : Fin W → Bool ↦ (Z x p).run (List.ofFn r))]
      have hfail := iterCollect_approxRatMedian_failure_le hp (Z x p).eval (hZ_prob x hx p hp) (t +
        1)
      have hadd := pmf_toReal_add_compl (A x p t).eval {out | ApproxWithin (f x) p out.1 out.2}
      have hfR : ((A x p t).eval.toOuterMeasure {out | ApproxWithin (f x) p out.1 out.2}ᶜ).toReal ≤
        (1 / 2 : ℝ) ^ t := by
        rw [hev]; refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) hfail).trans ?_
        rw [ENNReal.toReal_pow, ← ennreal_half, ENNReal.toReal_ofReal (by norm_num)]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ t)
      linarith
end Schemes
/-! ### 4. Promise Parsimonious Reductions and AP-Reductions -/
section Reductions
variable {α β γ : Type}
/-- **Promise parsimonious reduction** from `(PA, f)` to `(PB, g)`: a polynomial-time computable
map `r : α → β` sending promises to promises and preserving exact counts on `PA`. -/
@[expose] def PromiseParsimoniousReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (PA : Set α) (PB : Set β) (f : α → ℕ) (g : β → ℕ) : Prop :=
  ∃ r : α → β, MultiTapePolyTime r encA encB ∧ ∀ a ∈ PA, r a ∈ PB ∧ f a = g (r a)
theorem promiseParsimoniousReducible_univ_iff {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α
    → ℕ} {g : β → ℕ} : PromiseParsimoniousReducible encA encB Set.univ Set.univ f g ↔
    ParsimoniousReducible encA encB f g := by
  simp [PromiseParsimoniousReducible, ParsimoniousReducible]
@[refl]
theorem PromiseParsimoniousReducible.refl (encA : α ↪ List Bool) (PA : Set α) (f : α → ℕ) :
    PromiseParsimoniousReducible encA encA PA PA f f := ⟨id, computableInPolyTime_id encA, fun _ ha
    ↦ ⟨ha, rfl⟩⟩
@[trans]
theorem PromiseParsimoniousReducible.trans {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ
    ↪ List Bool} {PA : Set α} {PB : Set β} {PC : Set γ} {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ} (hfg :
    PromiseParsimoniousReducible encA encB PA PB f g) (hgh : PromiseParsimoniousReducible encB encC
    PB PC g h) : PromiseParsimoniousReducible encA encC PA PC f h := by
  rcases hfg with ⟨r₁, hr₁, h₁⟩; rcases hgh with ⟨r₂, hr₂, h₂⟩
  exact ⟨r₂ ∘ r₁, hr₁.comp hr₂, fun a ha ↦
    let ⟨h1a, hf⟩ := h₁ a ha; let ⟨h2a, hg⟩ := h₂ (r₁ a) h1a; ⟨h2a, hf.trans hg⟩⟩
/-- `PromiseFPTAS` is closed downwards under `PromiseParsimoniousReducible`. -/
theorem PromiseParsimoniousReducible.mem_PromiseFPTAS {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {PA : Set α} {PB : Set β} {f : α → ℕ} {g : β → ℕ} (hred : PromiseParsimoniousReducible encA
    encB PA PB f g) (hg : g ∈ PromiseFPTAS encB PB) : f ∈ PromiseFPTAS encA PA := by
  rcases hred with ⟨r, hr, hfg⟩; rcases hg with ⟨A, hA_poly, hA_acc⟩
  refine ⟨fun x p ↦ A (r x) p, (multiTapePolyTime_prod ((multiTapePolyTime_fst _ _).comp hr)
    (multiTapePolyTime_snd _ _)).comp hA_poly, fun x hx p hp ↦ ?_⟩
  rcases hfg x hx with ⟨hrx, hfx⟩; rw [hfx]; exact hA_acc (r x) hrx p hp
/-- `PromiseFPRAS` is closed downwards under `PromiseParsimoniousReducible`. -/
theorem PromiseParsimoniousReducible.mem_PromiseFPRAS {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {PA : Set α} {PB : Set β} {f : α → ℕ} {g : β → ℕ}
    (hred : PromiseParsimoniousReducible encA encB PA PB f g) (hg : g ∈ PromiseFPRAS encB PB) :
    f ∈ PromiseFPRAS encA PA := by
  rcases hred with ⟨r, hr, hfg⟩; rcases hg with ⟨A, hA_ppt, hA_prob⟩
  refine ⟨fun x p t ↦ A (r x) p t, ⟨(multiTapePolyTime_prod ((multiTapePolyTime_fst _ _).comp hr)
    (multiTapePolyTime_snd _ _)).comp hA_ppt.1, (multiTapePolyTime_prod (multiTapePolyTime_prod
      (((multiTapePolyTime_fst _ _).comp (multiTapePolyTime_fst _ _)).comp hr)
      ((multiTapePolyTime_fst _ _).comp (multiTapePolyTime_snd _ _)))
      (multiTapePolyTime_snd _ _)).comp hA_ppt.2⟩, fun x hx p t hp ↦ ?_⟩
  rcases hfg x hx with ⟨hrx, hfx⟩; rw [hfx]; exact hA_prob (r x) hrx p t hp
/-- A deterministic `B`-bounded valid oracle for `(PB, g)`. -/
@[expose] def IsBoundedValidOracle (encB : β ↪ List Bool) (PB : Set β) (g : β → ℕ)
    (B : Polynomial ℕ) (O : List Bool → List Bool) : Prop := ∀ y ∈ PB, ∀ q, 0 < q →
    ∃ num den : ℕ, O (encPair encB encUnary (y, q)) = encPair encNat encNat (num, den) ∧
      ApproxWithin (g y) q num den ∧
      (encPair encNat encNat (num, den)).length ≤ B.eval (encPair encB encUnary (y, q)).length
/-- **Approximation-Preserving (`AP`) reduction** from `(PA, f)` to `(PB, g)` (Dyer, Goldberg,
Greenhill, and Jerrum 2004, Section 2, p. 475). -/
@[expose] def PromiseAPReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool) (PA : Set α)
    (PB : Set β) (f : α → ℕ) (g : β → ℕ) : Prop := ∀ B : Polynomial ℕ,
    ∃ M : α × ℕ → OracleProbComp (ℕ × ℕ), IsOraclePPTOn (encPair encA encUnary) (encPair encNat
      encNat) M ∧ ∀ x ∈ PA, ∀ p, 0 < p → OracleProbComp.QueriesSatisfy (fun req ↦ ∃ y ∈ PB, ∃ q >
      0, req = encPair encB encUnary (y, q)) (M (x, p)) ∧ ∀ O : List Bool → List Bool,
      IsBoundedValidOracle encB PB g B O → 3 / 4 ≤ ((OracleProbComp.eval O (M (x, p)) (0,
      1)).toOuterMeasure {out | ApproxWithin (f x) p out.1 out.2}).toReal
@[expose] def APReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool) (f : α → ℕ) (g : β → ℕ) :
    Prop := PromiseAPReducible encA encB Set.univ Set.univ f g
@[expose] def SharpPHardPromiseAP (encB : β ↪ List Bool) (PB : Set β) (g : β → ℕ) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (f : α → ℕ), InSharpP encA f →
    PromiseAPReducible encA encB Set.univ PB f g
@[expose] def SharpPHardAP (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  SharpPHardPromiseAP encB Set.univ g
private def unframeStep (p : (List Bool × ℕ) × List Bool) : List Bool := if p.2.headD false then
    p.2 else if p.1.1.getD (2 * p.1.2) false then false :: p.1.1.getD (2 * p.1.2 + 1) false ::
    p.2.tail else true :: p.2.tail
private theorem iterUnary_unframeStep (u v : List Bool) : ∀ k, iterUnary unframeStep (fun _ ↦
    [false]) (frameBits u ++ v) k = if k ≤ u.length then false :: (u.take k).reverse else true ::
    u.reverse := fun k ↦ by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ, ih]; by_cases hk : k < u.length
    · have hlen_p : (u.flatMap (fun b ↦ [true, b])).length = 2 * u.length := length_pairFlatMap u
      have hget : ∀ j < 2, (frameBits u ++ v).getD (2 * k + j) false =
          if j = 0 then true else u[k]'hk := fun j hj ↦ by
        simp only [frameBits, List.append_assoc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        match j, hj with
        | 0, _ => exact (pairFlatMap_getD u hk).1
        | 1, _ => exact (pairFlatMap_getD u hk).2
      have h0 := hget 0 (by omega); have h1 := hget 1 (by omega)
      simp only [Nat.add_zero, ↓reduceIte, Nat.one_ne_zero] at h0 h1
      simp only [hk.le, show k + 1 ≤ u.length from hk, ↓reduceIte, unframeStep, List.headD_cons,
        Bool.false_eq_true, h0, h1, List.tail_cons, List.take_succ_eq_append_getElem hk,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    · by_cases hkeq : k = u.length
      · subst hkeq; have hget0 : (frameBits u ++ v).getD (2 * u.length) false = false := by
          simp only [frameBits, List.append_assoc]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_pairFlatMap]),
            length_pairFlatMap, Nat.sub_self]; rfl
        simp only [le_rfl, show ¬ (u.length + 1 ≤ u.length) by omega, ↓reduceIte, unframeStep,
          List.headD_cons, Bool.false_eq_true, hget0, List.tail_cons, List.take_length]
      · simp only [show ¬ (k ≤ u.length) by omega, show ¬ (k + 1 ≤ u.length) by omega, ↓reduceIte,
          unframeStep, List.headD_cons]
private theorem length_iterUnary_unframeStep (bs : List Bool) (k : ℕ) :
    (iterUnary unframeStep (fun _ ↦ [false]) bs k).length ≤ k + 1 := by
  induction k with
  | zero => rw [iterUnary_zero]; simp
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [unframeStep]
    split_ifs <;> [omega; (simp only [List.length_cons, List.length_tail]; omega);
      (simp only [List.length_cons, List.length_tail]; omega)]
private def unframeFstRaw (bs : List Bool) : List Bool :=
  (iterUnary unframeStep (fun _ ↦ [false]) bs bs.length).tail.reverse
private theorem unframeFstRaw_eq (u v : List Bool) : unframeFstRaw (frameBits u ++ v) = u := by
  have hlen : ¬ ((frameBits u ++ v).length ≤ u.length) := by
    rw [List.length_append, frameBits, List.length_append, length_pairFlatMap]; simp; omega
  rw [unframeFstRaw, iterUnary_unframeStep, ite_eq_right_iff.mpr fun h ↦ absurd h hlen]; simp
private def decodePairNatNat (bs : List Bool) : ℕ × ℕ :=
  let u := unframeFstRaw bs; (evalBits u, evalBits (bs.drop (2 * u.length + 1)))
private theorem decodePairNatNat_enc (a b : ℕ) :
    decodePairNatNat (encPair encNat encNat (a, b)) = (a, b) := by
  have hlen : (frameBits (encNat a)).length = 2 * (encNat a).length + 1 := by
    rw [frameBits, List.length_append, length_pairFlatMap]; rfl
  dsimp only [decodePairNatNat]
  rw [encPair_apply, unframeFstRaw_eq, ← hlen, List.drop_left, encNat_apply, encNat_apply,
    evalBits_encodeBinaryNat, evalBits_encodeBinaryNat]
private theorem computableInPolyTime_decodePairNatNat :
    MultiTapePolyTime decodePairNatNat encBits (encPair encNat encNat) := by
  open PolyCombinators in
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList (id : List Bool → List Bool)
      unaryUnit) (id : List Bool → List Bool)) (id : List Bool → List Bool) unframeStep := by
    set eS := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    have hbs : ComputableInPolyTime eS (id : List Bool → List Bool) (fun p ↦ p.1.1) :=
      pfst.comp pfst
    have h2k := pmul (pconst 2) (pfst.comp psnd : ComputableInPolyTime eS unaryUnit _)
    have hacc : ComputableInPolyTime eS (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
    have htail := hacc.comp computableInPolyTime_list_tail
    exact ComputableInPolyTime.ite (hacc.comp computableInPolyTime_list_headD) hacc
      (ComputableInPolyTime.ite (pget_d hbs h2k) (polyTime_list_cons (pconst false)
        (polyTime_list_cons (pget_d hbs (padd h2k (pconst 1))) htail))
        (polyTime_list_cons (pconst true) htail))
  have hunframe : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      unframeFstRaw := (((plen (computableInPolyTime_id (id : List Bool → List Bool))).iterate_unary
    (pconst [false]) hstep (Polynomial.X + 1) fun bs j hj ↦ by
      have := length_iterUnary_unframeStep bs j
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, id_eq] at hj ⊢
      omega).comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
  have hv := polyTime_list_drop (computableInPolyTime_id _)
    (padd (pmul (pconst 2) (plen hunframe)) (pconst 1))
  have hf1 : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat (fun bs ↦
      evalBits (unframeFstRaw bs)) := computableInPolyTime_of_raw
    (hunframe.comp computableInPolyTime_normBits) fun bs ↦ normBits_eq_encodeBinaryNat _
  have hf2 : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat (fun bs ↦
      evalBits (bs.drop (2 * (unframeFstRaw bs).length + 1))) := computableInPolyTime_of_raw
    (hv.comp computableInPolyTime_normBits) fun bs ↦ normBits_eq_encodeBinaryNat _
  let hN : HasCslibEncoding encodeBinaryNat encNat :=
    ⟨computableInPolyTime_id _, computableInPolyTime_id _⟩
  exact (hf1.prodMk hf2).comp (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ hN hN).to_cslib
/-- **Every parsimonious reduction is an `AP`-reduction**: given `r : α → β` with `r x ∈ PB` and
`f x = g (r x)` for `x ∈ PA`, forward `(r x, p)` directly to the `(PB, g)`-oracle (guarding `p = 0`
without calling the oracle) and decode the returned `(num, den)` pair. -/
theorem PromiseParsimoniousReducible.promiseAPReducible {encA : α ↪ List Bool} {encB : β ↪ List
    Bool} {PA : Set α} {PB : Set β} {f : α → ℕ} {g : β → ℕ} (hred : PromiseParsimoniousReducible
    encA encB PA PB f g) : PromiseAPReducible encA encB PA PB f g := by
  obtain ⟨r, hr, hfg⟩ := hred; intro B
  let reqFn (xp : α × ℕ) : List Bool := encPair encB encUnary (r xp.1, xp.2)
  let limFn (xp : α × ℕ) : ℕ := B.eval (reqFn xp).length
  let M (xp : α × ℕ) : OracleProbComp (ℕ × ℕ) :=
    { coins := 0
      maxQueries := if xp.2 = 0 then 1 else 2
      step := fun _ hist ↦ if xp.2 = 0 then .inr (0, 1)
        else if hist.length = 0 then .inl (reqFn xp) else .inr (decodePairNatNat (hist.getD 0 []))
      replyCap := fun _ _ ↦ limFn xp }
  have hreq : MultiTapePolyTime reqFn (encPair encA encUnary) encBits := (multiTapePolyTime_prod
    ((multiTapePolyTime_fst _ _).comp hr) (multiTapePolyTime_snd _ _)).comp
    (computableInPolyTime_encode_raw (encPair encB encUnary))
  have hU : HasCslibEncoding unaryUnit encUnary := inferInstance
  have hlim : MultiTapePolyTime limFn (encPair encA encUnary) encUnary := (hreq.comp
    (computableInPolyTime_evalPoly_unary (id : List Bool → List Bool) B)).comp hU.to_cslib
  have hM_ppt : IsOraclePPTOn (encPair encA encUnary) (encPair encNat encNat) M := by
    open PolyCombinators in
    refine ⟨computableInPolyTime_const _ encUnary 0, ?_, ?_, ((multiTapePolyTime_fst _ _).comp
      (multiTapePolyTime_fst _ _)).comp hlim, fun xp ↦ (reqFn xp).length, (plen hreq).comp
      hU.to_cslib, fun xp bs hist q _ hq ↦ ?_⟩
    · have hpU := (multiTapePolyTime_snd encA encUnary).comp hU.of_cslib
      exact ((ComputableInPolyTime.ite (peq hpU (pconst 0)) (pconst 1) (pconst 2)).comp
        hU.to_cslib).of_eq fun xp ↦ by by_cases h : xp.2 = 0 <;> simp [M, h]
    · set eStep := encPair (encPair (encPair encA encUnary) encBits) (encList encBits)
      have hxp := (multiTapePolyTime_fst (encPair (encPair encA encUnary) encBits)
        (encList encBits)).comp (multiTapePolyTime_fst _ _)
      have hhist := multiTapePolyTime_snd (encPair (encPair encA encUnary) encBits)
        (encList encBits)
      have hp0 := peq ((hxp.comp (multiTapePolyTime_snd encA encUnary)).comp hU.of_cslib) (pconst 0)
      have hhist0 := peq (hhist.comp (encList_length_poly encBits)) (pconst 0)
      have hdec := ((hhist.prodMk (pconst 0)).comp (encList_getD_poly encBits [])).comp
        computableInPolyTime_decodePairNatNat
      exact computableInPolyTime_of_raw (ComputableInPolyTime.ite hp0
        (pconst (eb := (id : List Bool → List Bool)) (true :: encPair encNat encNat (0, 1)))
        (ComputableInPolyTime.ite hhist0 (polyTime_list_cons (pconst false) (hxp.comp hreq))
          (polyTime_list_cons (pconst true) (hdec.comp (computableInPolyTime_encode_raw _)))))
        fun s ↦ by
          by_cases h1 : s.1.1.2 = 0; · simp [M, h1, encSum]
          · by_cases h2 : s.2.length = 0 <;> simp [M, h1, h2, encSum, encBits]
    · dsimp only [M] at hq; split_ifs at hq; cases hq; exact le_rfl
  refine ⟨M, hM_ppt, fun x hx p hp ↦ ⟨?_, fun O hO ↦ ?_⟩⟩
  · intro bs hist _ q hq; simp only [M, hp.ne', ↓reduceIte] at hq
    split_ifs at hq; cases hq; exact ⟨r x, (hfg x hx).1, p, hp, rfl⟩
  · obtain ⟨hrx, heq⟩ := hfg x hx; obtain ⟨num, den, hO_eq, happrox, hlen⟩ := hO (r x) hrx p hp
    have htake : (O (reqFn (x, p))).take (limFn (x, p)) = encPair encNat encNat (num, den) := by
      dsimp only [reqFn, limFn] at hlen ⊢; rw [hO_eq]; exact List.take_of_length_le hlen
    have hrun : ∀ bs, (M (x, p)).runAux O bs (0, 1) (M (x, p)).maxQueries [] = (num, den) :=
      fun bs ↦ by simp only [M, OracleProbComp.runAux, hp.ne', ↓reduceIte, List.length_nil,
        List.nil_append, List.length_singleton, Nat.one_ne_zero, List.getD_cons_zero, htake,
        decodePairNatNat_enc]
    have heval : OracleProbComp.eval O (M (x, p)) (0, 1) = PMF.pure (num, den) := by
      dsimp only [OracleProbComp.eval]
      rw [show (fun r : Fin (M (x, p)).coins → Bool ↦ (M (x, p)).runAux O (List.ofFn r) (0, 1)
        (M (x, p)).maxQueries []) = fun _ ↦ (num, den) from funext fun r ↦ hrun _]
      exact uniformPMF_zero_map (num, den)
    rw [heval, PMF.toOuterMeasure_pure_apply, heq]
    simp only [Set.mem_ofPred_eq, happrox, ↓reduceIte, ENNReal.toReal_one]; norm_num
/-- Every `PromiseAPReducible` relation is reflexive. -/
@[refl]
theorem PromiseAPReducible.refl (encA : α ↪ List Bool) (PA : Set α) (f : α → ℕ) :
    PromiseAPReducible encA encA PA PA f f :=
  (PromiseParsimoniousReducible.refl encA PA f).promiseAPReducible
theorem ParsimoniousReducible.apReducible {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ}
    {g : β → ℕ} (h : ParsimoniousReducible encA encB f g) : APReducible encA encB f g :=
  (promiseParsimoniousReducible_univ_iff.2 h).promiseAPReducible
end Reductions
section MemoCoupling
abbrev CacheB := List (List Bool × List Bool)
abbrev OPCB := OracleProbComp (ℕ × ℕ)
private lemma pmf_filter_expect_le {α : Type*} (μ : PMF α) (G : Set α)
    (hG : ∃ a ∈ G, a ∈ μ.support) {ε δ : ℝ≥0∞} (herr : μ.toOuterMeasure Gᶜ ≤ ε)
    {g₁ g₂ : α → ℝ≥0∞} (hg1 : ∀ a, g₁ a ≤ 1) (hg : ∀ a, g₁ a ≤ g₂ a + δ) :
    (∑' a, (μ.filter G hG) a * g₁ a) ≤ (∑' a, μ a * g₂ a) + δ + ε := by
  set pG := μ.toOuterMeasure G; set qB := μ.toOuterMeasure Gᶜ
  have hp0 : pG ≠ 0 := by
    obtain ⟨x, hxG, hxs⟩ := hG
    rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]; exact fun hd ↦ hd hxs hxG
  have hle : ∀ a, (μ.filter G hG) a ≤ μ a + ε * (μ.filter G hG) a := fun a ↦ by
    by_cases ha : a ∈ G
    · have hm : pG * (μ.filter G hG) a = μ a := by
        rw [PMF.filter_apply, Set.indicator_of_mem ha, ← PMF.toOuterMeasure_apply, mul_comm pG,
          mul_assoc, ENNReal.inv_mul_cancel hp0 (pmf_toOuterMeasure_ne_top μ G), mul_one]
      exact ((one_mul _).symm.trans ((congrArg (· * _) (pmf_add_compl μ G).symm).trans
        ((add_mul _ _ _).trans (congrArg (· + _) hm)))).le.trans (by gcongr)
    · rw [PMF.filter_apply, Set.indicator_of_notMem ha, zero_mul]; exact zero_le
  have hpt : ∀ a, (μ.filter G hG) a * g₁ a ≤ μ a * g₂ a + δ * μ a + ε * (μ.filter G hG) a :=
    fun a ↦ (mul_le_mul' (hle a) le_rfl).trans <| by
      rw [add_mul, mul_assoc]
      exact (add_le_add (mul_le_mul' le_rfl (hg a))
        (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hg1 a)))).trans_eq (by ring)
  exact (tsum_le_tsum hpt).trans_eq (by
    rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe,
      PMF.tsum_coe, mul_one, mul_one])
@[expose] def aLk (c : CacheB) (q : List Bool) : Option (List Bool) :=
  (c.find? fun kv ↦ kv.1 == q).map Prod.snd
private lemma aLk_append_none {c : CacheB} {q v : List Bool} (h : aLk c q = none) (q' : List Bool) :
    aLk (c ++ [(q, v)]) q' = if q' = q then some v else aLk c q' := by
  simp only [aLk, List.find?_append]; cases hf : c.find? fun kv ↦ kv.1 == q' with
  | some kv => simp [show q' ≠ q from fun heq ↦ by subst heq; simp [aLk, hf] at h]
  | none => by_cases heq : q' = q; · subst heq; simp
            · simp [heq, beq_false_of_ne (Ne.symm heq)]
/-- Bit strings of length at most `n` (local wrapper to avoid orphan `Fintype` instances). -/
@[ext] structure WordUp (n : ℕ) where
  val : List Bool
  prop : val.length ≤ n
  deriving DecidableEq
noncomputable instance instFintypeWordUp (n : ℕ) : Fintype (WordUp n) := by
  have hinj : Function.Injective (fun w : WordUp n ↦ ((⟨w.val.length, Nat.lt_succ_of_le w.prop⟩ :
    Fin (n + 1)), fun i : Fin n ↦ w.val.getD i.val false)) := fun w₁ w₂ h ↦ by
    refine WordUp.ext (List.ext_getElem (congrArg (fun p ↦ p.1.val) h) fun i hi1 hi2 ↦ ?_)
    have hg : w₁.val.getD i false = w₂.val.getD i false :=
      congrFun (congrArg Prod.snd h) ⟨i, lt_of_lt_of_le hi1 w₁.prop⟩
    rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hg
  haveI : Finite (WordUp n) := Finite.of_injective _ hinj; exact Fintype.ofFinite (WordUp n)
private lemma sum_wordUp_one {V : ℕ} (μ : PMF (List Bool)) (hs : ∀ v ∈ μ.support, v.length ≤ V) :
    (∑ v : WordUp V, μ v.val) = 1 := by
  have hz : μ.toOuterMeasure {w | w.length ≤ V}ᶜ = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun w hw hn ↦ hn (hs w hw))
  have h1 := pmf_add_compl μ {w | w.length ≤ V}; rw [hz, add_zero] at h1
  rw [← h1, PMF.toOuterMeasure_apply,
    tsum_eq_sum (s := Finset.univ.image (WordUp.val : WordUp V → List Bool)) fun w hw ↦
      Set.indicator_of_notMem (fun hl ↦ hw (Finset.mem_image.2 ⟨⟨w, hl⟩, by simp⟩)) _,
    Finset.sum_image (fun _ _ _ _ h ↦ WordUp.ext h)]
  exact Finset.sum_congr rfl fun v _ ↦ (Set.indicator_of_mem v.prop _).symm
noncomputable def pTab {L V : ℕ} (dist : List Bool → PMF (List Bool))
    (hs : ∀ q : WordUp L, ∀ v ∈ (dist q.val).support, v.length ≤ V) (used : Finset (WordUp L)) :
    PMF ({q : WordUp L // q ∉ used} → WordUp V) :=
  PMF.ofFintype (fun f ↦ ∏ q : {q : WordUp L // q ∉ used}, dist q.val.val (f q).val) (by
    rw [← Fintype.prod_sum fun (q : {q : WordUp L // q ∉ used}) (v : WordUp V) ↦
      dist q.val.val v.val]
    exact Finset.prod_eq_one fun q _ ↦ sum_wordUp_one (dist q.val.val) (hs q.val))
lemma pTab_apply {L V : ℕ} (dist : List Bool → PMF (List Bool))
    (hs : ∀ q : WordUp L, ∀ v ∈ (dist q.val).support, v.length ≤ V) (used : Finset (WordUp L))
    (f : {q : WordUp L // q ∉ used} → WordUp V) :
    pTab dist hs used f = ∏ q : {q : WordUp L // q ∉ used}, dist q.val.val (f q).val := by
  simp [pTab]
private def extTab {L V : ℕ} {used : Finset (WordUp L)} (q₀ : WordUp L) (v : WordUp V)
    (f' : {q : WordUp L // q ∉ insert q₀ used} → WordUp V) :
    {q : WordUp L // q ∉ used} → WordUp V :=
  fun q ↦ if h : q.val = q₀ then v else f' ⟨q.val, by simp [h, q.property]⟩
private lemma pTab_split {L V : ℕ} (dist : List Bool → PMF (List Bool))
    (hs : ∀ q : WordUp L, ∀ v ∈ (dist q.val).support, v.length ≤ V) (used : Finset (WordUp L))
    (q₀ : WordUp L) (hq₀ : q₀ ∉ used) : pTab dist hs used = (dist q₀.val).bind fun w ↦
      if hw : w.length ≤ V then (pTab dist hs (insert q₀ used)).map (extTab q₀ ⟨w, hw⟩)
      else PMF.pure (fun _ ↦ ⟨[], Nat.zero_le _⟩) := by
  classical
  ext f; let q₀' : {q : WordUp L // q ∉ used} := ⟨q₀, hq₀⟩
  let emb (q : {q : WordUp L // q ∉ insert q₀ used}) : {q : WordUp L // q ∉ used} :=
    ⟨q.val, fun h ↦ q.property (Finset.mem_insert_of_mem h)⟩
  let fR : {q : WordUp L // q ∉ insert q₀ used} → WordUp V := fun q ↦ f (emb q)
  have hfe : extTab q₀ (f q₀') fR = f := funext fun q ↦ by
    dsimp only [extTab, fR, emb]; split_ifs with h; · congr 1; exact Subtype.ext h.symm
    · rfl
  have hps : (∏ q : {q : WordUp L // q ∉ used}, dist q.val.val (f q).val) = dist q₀.val (f q₀').val
      * ∏ q : {q : WordUp L // q ∉ insert q₀ used}, dist q.val.val (fR q).val := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀')]; congr 1
    refine (Finset.prod_nbij emb (fun q _ ↦ Finset.mem_erase.2 ⟨fun h ↦ q.property (by
      have : q.val = q₀ := congrArg (fun x : {q : WordUp L // q ∉ used} ↦ x.val) h; simp [this]),
      Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext (congrArg
        (fun x : {q : WordUp L // q ∉ used} ↦ x.val) h)) (fun q hq ↦ ?_) fun _ _ ↦ rfl).symm
    rcases Finset.mem_erase.1 hq with ⟨hne, _⟩
    exact ⟨⟨q.val, by simp only [Finset.mem_insert, not_or]; exact ⟨fun h ↦ hne (Subtype.ext h),
      q.property⟩⟩, Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext rfl⟩
  rw [PMF.bind_apply, tsum_eq_single (f q₀').val]
  · simp only [(f q₀').prop, ↓reduceDIte, PMF.map_apply]; rw [tsum_eq_single fR]
    · simp only [hfe, ↓reduceIte, pTab_apply, hps]
    · intro g hg; simp [show f ≠ extTab q₀ (f q₀') g from fun heq ↦ hg (funext fun q ↦ by
        have hq := congrFun heq (emb q); have h0 : q.val ≠ q₀ := fun h ↦ q.property (by simp [h])
        simpa [fR, emb, extTab, h0] using hq.symm)]
  · intro w hw; by_cases hl : w.length ≤ V
    · simp only [hl, ↓reduceDIte, PMF.map_apply]
      simp [show ∀ g, f ≠ extTab q₀ ⟨w, hl⟩ g from fun g heq ↦ by
        have hq := congrFun heq q₀'; simp only [extTab, q₀', ↓reduceDIte] at hq
        exact hw (congrArg WordUp.val hq).symm]
    · simp [show dist q₀.val w = 0 by
        by_contra hne; exact hl (hs q₀ w ((PMF.mem_support_iff _ _).2 hne))]
@[expose] def tOr {L V : ℕ} (c : CacheB) (used : Finset (WordUp L))
    (f : {q : WordUp L // q ∉ used} → WordUp V) (fb : List Bool → List Bool) (q : List Bool) :
    List Bool :=
  match aLk c q with
  | some v => v
  | none => if h : q.length ≤ L then if hu : ⟨q, h⟩ ∈ used then fb q else (f ⟨⟨q, h⟩, hu⟩).val
      else fb q
private lemma tOr_ext {L V : ℕ} {c : CacheB} {u : Finset (WordUp L)} {q₀ : WordUp L}
    (hm : ∀ q : WordUp L, q ∈ u ↔ (aLk c q.val).isSome) (hn : aLk c q₀.val = none) (v : WordUp V)
    (f' : {q : WordUp L // q ∉ insert q₀ u} → WordUp V) (fb : List Bool → List Bool) :
    tOr c u (extTab q₀ v f') fb = tOr (c ++ [(q₀.val, v.val)]) (insert q₀ u) f' fb := by
  funext q; simp only [tOr, aLk_append_none hn]; by_cases heq : q = q₀.val
  · subst heq; have hnot : q₀ ∉ u := by rw [hm]; simp [hn]
    simp [hn, q₀.prop, hnot, extTab]
  · simp only [heq, ↓reduceIte]; cases hlu : aLk c q with
    | some _ => rfl
    | none =>
      by_cases hl : q.length ≤ L
      · have hne : (⟨q, hl⟩ : WordUp L) ≠ q₀ := fun h ↦ heq (congrArg WordUp.val h)
        have hnot : (⟨q, hl⟩ : WordUp L) ∉ u := by rw [hm]; simp [hlu]
        simp [hl, hnot, show (⟨q, hl⟩ : WordUp L) ∉ insert q₀ u by simp [hne, hnot], extTab, hne]
      · simp [hl]
@[expose] def pCoins {κ : Type} (d : κ) (off m : ℕ) (r : Fin m → κ) (idx : ℕ) : κ :=
  if h : idx - off < m then r ⟨idx - off, h⟩ else d
private lemma pCoins_cons {κ : Type} (d : κ) (off n : ℕ) (a : κ) (rest : Fin n → κ) :
    pCoins d off (n + 1) (Fin.cons a rest) off = a ∧ ∀ idx, off + 1 ≤ idx →
      pCoins d off (n + 1) (Fin.cons a rest) idx = pCoins d (off + 1) n rest idx := by
  refine ⟨by simp [pCoins], fun idx hi ↦ ?_⟩; dsimp only [pCoins]; by_cases hlt : idx - off < n + 1
  · have hlt' : idx - (off + 1) < n := by omega
    simp only [hlt, hlt', ↓reduceDIte]
    rw [show (⟨idx - off, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨idx - (off + 1), hlt'⟩ from
      Fin.ext (by simp; omega), Fin.cons_succ]
  · simp only [hlt, show ¬ (idx - (off + 1) < n) by omega, ↓reduceDIte]
@[expose] def rTC (M : OPCB) {κ : Type} (af : List Bool → κ → List Bool) (rIn : ℕ → κ)
    (bs : List Bool) : ℕ → List (List Bool) → CacheB → (ℕ × ℕ) × CacheB
  | 0, _, c => ((0, 1), c)
  | k + 1, h, c => match M.step bs h with
    | .inr ab => (ab, c)
    | .inl req => match aLk c req with
      | some ans => rTC M af rIn bs k (h ++ [ans.take (M.replyCap bs h)]) c
      | none => let ans := af req (rIn c.length); rTC M af rIn bs k
          (h ++ [ans.take (M.replyCap bs h)]) (c ++ [(req, ans)])
@[expose] def rAC (M : OPCB) {κ : Type} (af : List Bool → κ → List Bool) (rIn : ℕ → κ) :
    ∀ t, (Fin t → List Bool) → CacheB → List (ℕ × ℕ)
  | 0, _, _ => []
  | t + 1, rOut, c => let p := rTC M af rIn (rOut 0) M.maxQueries [] c
      p.1 :: rAC M af rIn t (fun i ↦ rOut i.succ) p.2
private def rCD (M : OPCB) (O : List Bool → List Bool) (bs : List Bool) (k : ℕ)
    (h : List (List Bool)) (t : ℕ) (rR : Fin t → List Bool) : List (ℕ × ℕ) :=
  M.runAux O bs (0, 1) k h :: (List.finRange t).map fun i ↦ M.runAux O (rR i) (0, 1) M.maxQueries []
private def rCC (M : OPCB) {κ : Type} (af : List Bool → κ → List Bool) (rIn : ℕ → κ)
    (bs : List Bool) (k : ℕ) (h : List (List Bool)) (t : ℕ) (rR : Fin t → List Bool) (c : CacheB) :
    List (ℕ × ℕ) := let p := rTC M af rIn bs k h c; p.1 :: rAC M af rIn t rR p.2
private lemma rTC_congr (M : OPCB) {κ : Type} (af : List Bool → κ → List Bool) {r₁ r₂ : ℕ → κ}
    (bs : List Bool) (k : ℕ) (h : List (List Bool)) (c : CacheB)
    (hr : ∀ idx, c.length ≤ idx → r₁ idx = r₂ idx) :
    rTC M af r₁ bs k h c = rTC M af r₂ bs k h c := by
  induction k generalizing h c with
  | zero => rfl
  | succ k ih =>
    dsimp only [rTC]; cases M.step bs h with
    | inr _ => rfl
    | inl q => dsimp only; cases aLk c q with
      | some _ => exact ih _ c hr
      | none => rw [hr c.length le_rfl]; exact ih _ _ fun idx hi ↦ hr idx (by simp at hi; omega)
private lemma rTC_cache_le (M : OPCB) {κ : Type} (af : List Bool → κ → List Bool) (r : ℕ → κ)
    (bs : List Bool) (k : ℕ) (h : List (List Bool)) (c : CacheB) :
    c.length ≤ (rTC M af r bs k h c).2.length := by
  induction k generalizing h c with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [rTC]; cases M.step bs h with
    | inr _ => exact le_rfl
    | inl q => dsimp only; cases aLk c q with
      | some _ => exact ih _ c
      | none => dsimp only; have h1 := ih (h ++ [(af q (r c.length)).take (M.replyCap bs h)])
                  (c ++ [(q, af q (r c.length))]); simp at h1; omega
private lemma rAC_congr (M : OPCB) {κ : Type} (af : List Bool → κ → List Bool) {r₁ r₂ : ℕ → κ}
    (t : ℕ) (rOut : Fin t → List Bool) (c : CacheB) (hr : ∀ idx, c.length ≤ idx → r₁ idx = r₂ idx) :
    rAC M af r₁ t rOut c = rAC M af r₂ t rOut c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    dsimp only [rAC]; have htr := rTC_congr M af (rOut 0) M.maxQueries [] c hr; rw [htr]; congr 1
    exact ih _ _ fun idx hi ↦
      hr idx ((htr ▸ rTC_cache_le M af r₁ (rOut 0) M.maxQueries [] c).trans hi)
/-- **Direct eager-table filter-coupling hybrid bound**: an eager finite oracle table sampled from
a filtered valid-approximation distribution shifts any output event probability of `t` memoized
coin-indexed executions of `M` by at most `(t * M.maxQueries) * ε`. -/
theorem rAC_hybrid_le {L V : ℕ} {κ : Type} [Fintype κ] [Nonempty κ] (M : OPCB) (d : κ)
    (af : List Bool → κ → List Bool) (Dg : List Bool → PMF (List Bool)) (VK : List Bool → Prop)
    (GV : List Bool → Set (List Bool))
    (hpos : ∀ q, VK q → ∃ v ∈ GV q, v ∈ ((uniformPMF κ).map (af q)).support)
    (hDg : ∀ q (hq : VK q), Dg q = ((uniformPMF κ).map (af q)).filter (GV q) (hpos q hq))
    (hDgs : ∀ q : WordUp L, ∀ v ∈ (Dg q.val).support, v.length ≤ V) {ε : ℝ≥0∞}
    (herr : ∀ q, VK q → ((uniformPMF κ).map (af q)).toOuterMeasure (GV q)ᶜ ≤ ε)
    (hv : M.QueriesSatisfy fun q ↦ VK q ∧ q.length ≤ L) (fb : List Bool → List Bool) (t : ℕ)
    (rOut : Fin t → List Bool) (c : CacheB) (u : Finset (WordUp L))
    (hm : ∀ q : WordUp L, q ∈ u ↔ (aLk c q.val).isSome) (m : ℕ) (hml : t * M.maxQueries ≤ m)
    (S : Set (List (ℕ × ℕ))) :
    ((pTab Dg hDgs u).map fun f ↦ (List.finRange t).map fun i ↦ M.runAux (tOr c u f fb) (rOut i)
      (0, 1) M.maxQueries []).toOuterMeasure S ≤ ((uniformPMF (Fin m → κ)).map fun rIn ↦ rAC M af
      (pCoins d c.length m rIn) t rOut c).toOuterMeasure S + (t * M.maxQueries : ℕ) * ε := by
  let T := pTab Dg hDgs; let U (n : ℕ) := uniformPMF (Fin n → κ)
  induction t generalizing c u m S with
  | zero =>
    simp only [rAC, List.finRange_zero, List.map_nil, Nat.cast_zero, zero_mul, add_zero]
    change (PMF.map (Function.const _ []) _).toOuterMeasure S ≤
      (PMF.map (Function.const _ []) _).toOuterMeasure S; rw [PMF.map_const, PMF.map_const]
  | succ t iht =>
    let rS : Fin t → List Bool := fun i ↦ rOut i.succ; let Q := M.maxQueries; let R0 := rOut 0
    have hcons : ∀ ab c u (hu : ∀ q : WordUp L, q ∈ u ↔ (aLk c q.val).isSome) n (hn : t * Q ≤ n),
      (((T u).map fun f ↦ (List.finRange t).map fun i ↦ M.runAux (tOr c u f fb) (rS i) (0, 1) Q
      []).map (ab :: ·)).toOuterMeasure S ≤ (((U n).map fun rIn ↦ rAC M af (pCoins d c.length n
      rIn) t rS c).map (ab :: ·)).toOuterMeasure S + (t * Q : ℕ) * ε := fun ab c u hu n hn ↦ by
      conv_lhs => rw [PMF.toOuterMeasure_map_apply]
      conv_rhs => rw [PMF.toOuterMeasure_map_apply]
      exact iht rS c u hu n hn ((ab :: ·) ⁻¹' S)
    have hc : ∀ k h, h.length + k ≤ Q → ∀ c u, (∀ q : WordUp L, q ∈ u ↔ (aLk c q.val).isSome) → ∀
      n, k + t * Q ≤ n → ((T u).map fun f ↦ rCD M (tOr c u f fb) R0 k h t rS).toOuterMeasure S ≤
      ((U n).map fun rIn ↦ rCC M af (pCoins d c.length n rIn) R0 k h t rS c).toOuterMeasure S +
        ((k + t * Q : ℕ) : ℝ≥0∞) * ε := fun k ↦ by
      induction k with
      | zero => intro h _ c u hu n hn; simp only [Nat.zero_add]
                have := hcons (0, 1) c u hu n (by omega); rwa [PMF.map_comp, PMF.map_comp] at this
      | succ k ihk =>
        intro h hk c u hu n hn; cases hst : M.step R0 h with
        | inr ab =>
          rw [show (fun f : {q : WordUp L // q ∉ u} → WordUp V ↦ rCD M (tOr c u f fb) R0 (k + 1) h
            t rS) = (ab :: ·) ∘ fun f ↦ (List.finRange t).map fun i ↦ M.runAux (tOr c u f fb) (rS i)
            (0, 1) Q [] from funext fun f ↦ by simp [rCD, OracleProbComp.runAux, hst, Q],
            show (fun rIn ↦ rCC M af (pCoins d c.length n rIn) R0 (k + 1) h t rS c) = (ab :: ·) ∘
            fun rIn ↦ rAC M af (pCoins d c.length n rIn) t rS c from funext fun rIn ↦ by
              simp [rCC, rTC, hst], ← PMF.map_comp, ← PMF.map_comp]
          refine (hcons ab c u hu n (by omega)).trans ?_; gcongr; exact Nat.le_add_left _ _
        | inl req =>
          obtain ⟨hvk, hql⟩ := hv R0 h (by omega) req hst; let q₀ : WordUp L := ⟨req, hql⟩
          cases hlu : aLk c req with
          | some ans =>
            rw [show (fun f : {q : WordUp L // q ∉ u} → WordUp V ↦ rCD M (tOr c u f fb) R0 (k + 1)
              h t rS) = fun f ↦ rCD M (tOr c u f fb) R0 k (h ++ [ans.take (M.replyCap R0 h)]) t rS
              from funext fun f ↦ by simp [rCD, OracleProbComp.runAux, hst, tOr, hlu],
              show (fun rIn ↦ rCC M af (pCoins d c.length n rIn) R0 (k + 1) h t rS c) = fun rIn ↦
              rCC M af (pCoins d c.length n rIn) R0 k (h ++ [ans.take (M.replyCap R0 h)]) t rS c
              from funext fun rIn ↦ by simp [rCC, rTC, hst, hlu]]
            refine (ihk _ (by simp; omega) c u hu n (by omega)).trans ?_; gcongr; omega
          | none =>
            have hq0 : q₀ ∉ u := by rw [hu]; simp [q₀, hlu]
            obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            let G₁ (w : List Bool) : ℝ≥0∞ := if w.length ≤ V then ((T (insert q₀ u)).map fun f' ↦
              rCD M (tOr (c ++ [(req, w)]) (insert q₀ u) f' fb) R0 k (h ++ [w.take (M.replyCap R0
              h)]) t rS).toOuterMeasure S else 0
            let G₂ (w : List Bool) : ℝ≥0∞ := ((U n').map fun rest ↦ rCC M af (pCoins d (c ++ [(req,
              w)]).length n' rest) R0 k (h ++ [w.take (M.replyCap R0 h)]) t rS (c ++ [(req,
              w)])).toOuterMeasure S
            have hL : ((T u).map fun f ↦ rCD M (tOr c u f fb) R0 (k + 1) h t rS).toOuterMeasure S =
              ∑' w, Dg req w * G₁ w := by
              dsimp only [T]; rw [pTab_split Dg hDgs u q₀ hq0, PMF.map_bind, pmf_bind_om]
              refine tsum_congr fun w ↦ ?_; by_cases hlw : w.length ≤ V
              · simp only [hlw, ↓reduceDIte, G₁, ↓reduceIte, PMF.map_comp]; congr 1
                refine congrArg (fun p : PMF _ ↦ p.toOuterMeasure S) (congrArg (PMF.map · _) ?_)
                funext f'; have hor := tOr_ext hu hlu ⟨w, hlw⟩ f' fb
                have hv' : tOr c u (extTab q₀ ⟨w, hlw⟩ f') fb req = w := by
                  rw [hor]; simp [tOr, q₀, aLk_append_none hlu]
                simp only [Function.comp_apply, rCD, OracleProbComp.runAux, hst, hv', hor, q₀]
              · simp [q₀, show Dg req w = 0 by
                  by_contra hne; exact hlw (hDgs q₀ w ((PMF.mem_support_iff _ _).2 hne))]
            have hR : ((U (n' + 1)).map fun rIn ↦ rCC M af (pCoins d c.length (n' + 1) rIn) R0 (k +
              1) h t rS c).toOuterMeasure S = ∑' w, ((uniformPMF κ).map (af req)) w * G₂ w := by
              dsimp only [U]
              rw [← uniformPMF_map_equiv (Fin.consEquiv fun _ ↦ κ), PMF.map_comp, uniformPMF_prod,
                PMF.map_bind, pmf_bind_om, pmf_map_expect]
              refine tsum_congr fun a ↦ ?_; congr 1; rw [PMF.map_comp]
              refine congrArg (fun p : PMF _ ↦ p.toOuterMeasure S) (congrArg (PMF.map · _) ?_)
              funext rest; obtain ⟨hp0, hpS⟩ := pCoins_cons d c.length n' a rest
              simp only [Function.comp_apply, Fin.consEquiv_apply, rCC, rTC, hst, hlu, hp0]
              set c' := c ++ [(req, af req a)]; set h' := h ++ [(af req a).take (M.replyCap R0 h)]
              have hlc : c'.length = c.length + 1 := by simp [c']
              have h1 := rTC_congr M af R0 k h' c'
                (r₁ := pCoins d c.length (n' + 1) (Fin.cons a rest))
                (r₂ := pCoins d c'.length n' rest) fun idx hi ↦ by
                  rw [hlc] at hi ⊢; exact hpS idx hi
              rw [h1]; congr 1; exact rAC_congr M af t rS _ fun idx hi ↦ by
                have hge := (rTC_cache_le M af (pCoins d c'.length n' rest) R0 k h' c').trans hi
                rw [hlc] at hge ⊢; exact hpS idx hge
            rw [hL, hR, hDg req hvk]
            refine (pmf_filter_expect_le ((uniformPMF κ).map (af req)) (GV req) (hpos req hvk)
              (herr req hvk) (g₁ := G₁) (g₂ := G₂) (δ := (k + t * Q : ℕ) * ε) (fun w ↦ by
                dsimp only [G₁]; split_ifs
                · exact (le_add_right le_rfl).trans (pmf_add_compl _ S).le
                · exact zero_le) fun w ↦ ?_).trans_eq (by push_cast; ring)
            dsimp only [G₁]; split_ifs with hlw
            · have hu' : ∀ q : WordUp L, q ∈ insert q₀ u ↔ (aLk (c ++ [(req, w)]) q.val).isSome :=
                fun q ↦ by
                  rw [Finset.mem_insert, hu, aLk_append_none hlu]; by_cases heq : q.val = req
                  · have : q = q₀ := WordUp.ext heq; simp [this, q₀]
                  · have : q ≠ q₀ := fun h ↦ heq (congrArg WordUp.val h); simp [this, heq]
              exact ihk _ (by simp; omega) (c ++ [(req, w)]) (insert q₀ u) hu' n' (by omega)
            · exact zero_le
    have h0 := hc Q [] (by simp) c u hm m (by dsimp only [Q]; rw [Nat.succ_mul] at hml; omega)
    rw [show (fun f : {q : WordUp L // q ∉ u} → WordUp V ↦ rCD M (tOr c u f fb) R0 Q [] t rS) =
      fun f ↦ (List.finRange (t + 1)).map fun i ↦ M.runAux (tOr c u f fb) (rOut i) (0, 1) Q []
      from funext fun f ↦ by simp [rCD, R0, rS, Q, List.finRange_succ]] at h0
    simpa [rCC, rAC, R0, rS, Q, Nat.succ_mul, Nat.add_comm] using h0
end MemoCoupling
example : ApproxWithin 2 2 (approxRatMedian [(0, 1), (4, 2), (5, 2)]).1
    (approxRatMedian [(0, 1), (4, 2), (5, 2)]).2 :=
  approxWithin_approxRatMedian (fun y _ hy ↦ (approxWithinBool_eq_true_iff (by norm_num) y).1 hy)
    (by decide)
end PaperLib.Computability
