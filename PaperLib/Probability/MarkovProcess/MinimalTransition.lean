/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.JumpChainPath

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Minimal Transition Probabilities, Resolvents, and Backward Volterra Minimality

This module derives the minimal transition probabilities
$P_t^\infty(x, y) = \mathbb{P}_x(\omega(t) = y)$
and real transition probabilities $P_t(x, y)$ from the jump-holding law `QMatrix.ctmcLaw` on
`CTMCPath S`, defines the resolvent $G^\infty(x, y) = \int_0^\infty P_t^\infty(x, y)\,\mathrm{d}t$
and real resolvent $G(x, y)$, constructs the minimal backward iterates $P_t^{(n)}(x, y)$, and
establishes the supremum representation $P_t^\infty = \sup_n P_t^{(n)}$, the Kolmogorov backward
Volterra integral equation, backward minimality, and measurability in time.

## Main declarations

* `ProbabilityTheory.QMatrix.transProbStep`, `ProbabilityTheory.QMatrix.transProbENN`,
  `ProbabilityTheory.QMatrix.transProb`, `ProbabilityTheory.QMatrix.resolventENN`,
  `ProbabilityTheory.QMatrix.resolvent`.
* `ProbabilityTheory.QMatrix.transProbENN_eq_iSup_transProbStep`,
  `ProbabilityTheory.QMatrix.transProbENN_backward_integral`,
  `ProbabilityTheory.QMatrix.transProbENN_minimal_backward`,
  `ProbabilityTheory.QMatrix.measurable_transProbENN`,
  `ProbabilityTheory.QMatrix.measurable_transProb`.

## References

* R. Loeffen, P. Patie, J. Wang, *Fluctuation theory of continuous-time skip-free downward
  Markov chains with applications to branching processes with immigration*, arXiv:2208.14425
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

namespace QMatrix

section TransStep

variable {S : Type*} (Q : QMatrix S)

/-- Minimal backward iterates `P_t^{(n)}(x, y)` in `ℝ≥0∞`. -/
noncomputable def transProbStep : ℕ → ℝ≥0 → S → S → ℝ≥0∞
  | 0, t, x, y => @ite _ (x = y) (Classical.propDecidable _)
      (ENNReal.ofReal (Real.exp (-Q.totalRate x * t))) 0
  | n + 1, t, x, y =>
      @ite _ (x = y) (Classical.propDecidable _)
        (ENNReal.ofReal (Real.exp (-Q.totalRate x * t))) 0 +
      ∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * transProbStep n (t - u.toNNReal) z y)

/-- Base case `transProbStep 0`. -/
lemma transProbStep_zero (t : ℝ≥0) (x y : S) [Decidable (x = y)] :
    Q.transProbStep 0 t x y =
      if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0 := by
  change @ite _ (x = y) (Classical.propDecidable _) _ _ = _
  split_ifs <;> rfl

/-- Diagonal base case `transProbStep 0 t x x`. -/
@[simp]
lemma transProbStep_zero_self (t : ℝ≥0) (x : S) :
    Q.transProbStep 0 t x x = ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) := by
  classical
  rw [Q.transProbStep_zero, ite_eq_left rfl]

/-- Off-diagonal base case `transProbStep 0 t x y` for `x ≠ y`. -/
@[simp]
lemma transProbStep_zero_of_ne (t : ℝ≥0) {x y : S} (hxy : x ≠ y) :
    Q.transProbStep 0 t x y = 0 := by
  classical
  rw [Q.transProbStep_zero, ite_eq_right hxy]

/-- Recursive step `transProbStep (n + 1)`. -/
lemma transProbStep_succ (n : ℕ) (t : ℝ≥0) (x y : S) [Decidable (x = y)] :
    Q.transProbStep (n + 1) t x y =
      (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) +
      ∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) := by
  change @ite _ (x = y) (Classical.propDecidable _) _ _ + _ = _
  split_ifs <;> rfl

/-- Minimal step iterates `Q.transProbStep n t x y` are monotone nondecreasing in `n`. -/
lemma transProbStep_mono (t : ℝ≥0) (x y : S) :
    Monotone (fun n ↦ Q.transProbStep n t x y) := by
  classical
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n generalizing t x y with
  | zero =>
      rw [transProbStep_zero, transProbStep_succ]
      exact le_self_add
  | succ n ih =>
      rw [transProbStep_succ, transProbStep_succ]
      refine add_le_add le_rfl (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u _ ↦ ?_))
      gcongr with z
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]
        gcongr
        exact ih _ _ _

end TransStep

section TransDefs

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

/-- Extended transition probability `P_t^∞(x, y) := Q.ctmcLaw (some x) {ω | ω t = some y}` in
`ℝ≥0∞`. -/
noncomputable def transProbENN (t : ℝ≥0) (x y : S) : ℝ≥0∞ :=
  Q.ctmcLaw (some x) {ω | ω t = some y}

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.transProbENN`. -/
lemma transProbENN_def (t : ℝ≥0) (x y : S) :
    Q.transProbENN t x y = Q.ctmcLaw (some x) {ω | ω t = some y} := by
  unfold transProbENN; rfl

/-- Real-valued transition probability `P_t(x, y) := (P_t^∞(x, y)).toReal` in `[0, 1]`. -/
noncomputable def transProb (t : ℝ≥0) (x y : S) : ℝ :=
  (Q.transProbENN t x y).toReal

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.transProb`. -/
lemma transProb_def (t : ℝ≥0) (x y : S) :
    Q.transProb t x y = (Q.transProbENN t x y).toReal := by
  unfold transProb; rfl

omit [Countable S] in
private lemma measurableSet_eval_some (t : ℝ≥0) (y : S) :
    MeasurableSet {ω : CTMCPath S | ω t = some y} := by
  have hsing : MeasurableSet ({some y} : Set (Option S)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (measurableSet_singleton y)
  exact hsing.preimage (CTMCPath.measurable_eval t)

/-- Total transition mass `∑' y, P_t^∞(x, y)` is at most `1`. -/
lemma tsum_transProbENN_le_one (t : ℝ≥0) (x : S) :
    (∑' y : S, Q.transProbENN t x y) ≤ 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint fun y : S ↦ {ω : CTMCPath S | ω t = some y}) := by
    intro y₁ y₂ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    exact hne (Option.some.inj (h₁.symm.trans h₂))
  have hm : ∀ y : S, MeasurableSet {ω : CTMCPath S | ω t = some y} :=
    fun y ↦ measurableSet_eval_some t y
  calc ∑' y : S, Q.transProbENN t x y
      = Q.ctmcLaw (some x) (⋃ y : S, {ω | ω t = some y}) :=
        (measure_iUnion hdisj hm).symm
    _ ≤ 1 := prob_le_one

/-- `Q.transProbENN t x y ≤ 1`. -/
lemma transProbENN_le_one (t : ℝ≥0) (x y : S) : Q.transProbENN t x y ≤ 1 :=
  (le_tsum (fun y ↦ Q.transProbENN t x y) y).trans (Q.tsum_transProbENN_le_one t x)

/-- `Q.transProbENN t x y ≠ ⊤`. -/
lemma transProbENN_ne_top (t : ℝ≥0) (x y : S) : Q.transProbENN t x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Q.transProbENN_le_one t x y)

/-- `ENNReal.ofReal (Q.transProb t x y) = Q.transProbENN t x y`. -/
@[simp]
lemma ofReal_transProb (t : ℝ≥0) (x y : S) :
    ENNReal.ofReal (Q.transProb t x y) = Q.transProbENN t x y := by
  rw [transProb_def, ENNReal.ofReal_toReal (Q.transProbENN_ne_top t x y)]

/-- `0 ≤ Q.transProb t x y`. -/
lemma transProb_nonneg (t : ℝ≥0) (x y : S) : 0 ≤ Q.transProb t x y :=
  ENNReal.toReal_nonneg

/-- `Q.transProb t x y ≤ 1`. -/
lemma transProb_le_one (t : ℝ≥0) (x y : S) : Q.transProb t x y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Q.transProbENN_le_one t x y)

/-- `|Q.transProb t x y| ≤ 1`. -/
lemma abs_transProb_le_one (t : ℝ≥0) (x y : S) : |Q.transProb t x y| ≤ 1 :=
  (abs_of_nonneg (Q.transProb_nonneg t x y)).trans_le (Q.transProb_le_one t x y)

/-- `y ↦ Q.transProb t x y` is summable. -/
lemma summable_transProb (t : ℝ≥0) (x : S) : Summable (fun y ↦ Q.transProb t x y) := by
  refine ENNReal.summable_toReal ?_
  exact (lt_of_le_of_lt (Q.tsum_transProbENN_le_one t x) ENNReal.one_lt_top).ne

/-- `∑' y, Q.transProb t x y ≤ 1`. -/
lemma tsum_transProb_le_one (t : ℝ≥0) (x : S) : (∑' y : S, Q.transProb t x y) ≤ 1 := by
  have hle : (∑' y : S, ENNReal.ofReal (Q.transProb t x y)) ≤ 1 := by
    simpa only [ofReal_transProb] using Q.tsum_transProbENN_le_one t x
  rw [← ENNReal.ofReal_tsum_of_nonneg (Q.transProb_nonneg t x) (Q.summable_transProb t x)] at hle
  exact (ENNReal.ofReal_le_one).mp hle

/-- Extended resolvent `G^∞(x, y) := ∫_0^∞ P_t^∞(x, y) dt` in `ℝ≥0∞`. -/
noncomputable def resolventENN (x y : S) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), Q.transProbENN t.toNNReal x y

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.resolventENN`. -/
lemma resolventENN_def (x y : S) :
    Q.resolventENN x y = ∫⁻ t in Set.Ioi (0 : ℝ), Q.transProbENN t.toNNReal x y := by
  unfold resolventENN; rfl

/-- Real-valued resolvent `G(x, y) := (G^∞(x, y)).toReal`. -/
noncomputable def resolvent (x y : S) : ℝ :=
  (Q.resolventENN x y).toReal

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.resolvent`. -/
lemma resolvent_def (x y : S) : Q.resolvent x y = (Q.resolventENN x y).toReal := by
  unfold resolvent; rfl

/-- `0 ≤ Q.resolvent x y`. -/
lemma resolvent_nonneg (x y : S) : 0 ≤ Q.resolvent x y := ENNReal.toReal_nonneg

/-- `ENNReal.ofReal (Q.resolvent x y) = Q.resolventENN x y` when `Q.resolventENN x y ≠ ⊤`. -/
lemma ofReal_resolvent {x y : S} (hfin : Q.resolventENN x y ≠ ⊤) :
    ENNReal.ofReal (Q.resolvent x y) = Q.resolventENN x y := by
  rw [resolvent_def, ENNReal.ofReal_toReal hfin]

end TransDefs

/-! ### Minimal backward iterates and first-jump conditioning -/

section MinimalBackward

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

private def eventN (n : ℕ) (t : ℝ≥0) (y : S) : Set (ℕ → ℝ≥0∞ × Option S) :=
  {h | (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) ∧ jumpSeqToPath h t = some y}

private lemma measurable_jumpSeqJumpTime {S' : Type*} [MeasurableSpace S'] (n : ℕ) :
    Measurable (fun h : ℕ → ℝ≥0∞ × Option S' ↦ jumpSeqJumpTime h n) := by
  induction n with
  | zero =>
      simp_rw [jumpSeqJumpTime_zero]
      exact measurable_const
  | succ n ih =>
      simp_rw [jumpSeqJumpTime_succ]
      exact ih.add (measurable_fst.comp (measurable_pi_apply (n + 1)))

private lemma measurableSet_eventN (n : ℕ) (t : ℝ≥0) (y : S) :
    MeasurableSet (eventN n t y) := by
  have hm1 : MeasurableSet {h : ℕ → ℝ≥0∞ × Option S | (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 1)} :=
    measurableSet_lt measurable_const (measurable_jumpSeqJumpTime (n + 1))
  have hsing : MeasurableSet ({some y} : Set (Option S)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (measurableSet_singleton y)
  have hm2 : MeasurableSet {h : ℕ → ℝ≥0∞ × Option S | jumpSeqToPath h t = some y} :=
    hsing.preimage ((CTMCPath.measurable_eval t).comp (measurable_jumpSeqToPath (S := S)))
  exact hm1.inter hm2

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma eventN_mono (t : ℝ≥0) (y : S) :
    Monotone (fun n : ℕ ↦ eventN n t y) := by
  intro m n hmn h ⟨hm, hp⟩
  refine ⟨lt_of_lt_of_le hm (jumpSeqJumpTime_mono h (Nat.add_le_add_right hmn 1)), hp⟩

private lemma iUnion_eventN_ae (x y : S) (t : ℝ≥0) :
    (⋃ n : ℕ, eventN (S := S) n t y) =ᵐ[Q.jumpSeqLaw (some x)]
      {h : ℕ → ℝ≥0∞ × Option S | jumpSeqToPath h t = some y} := by
  filter_upwards with h
  simp only [Set.mem_iUnion, eventN, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, hp⟩; exact hp
  · intro hp
    rcases jumpSeqToPath_eq_some_iff.mp hp with ⟨n, _, h2, _, _⟩
    exact ⟨n, h2, hp⟩

private def replaceZeroFst {α β : Type*} (u : α) (h : ℕ → α × β) (k : ℕ) : α × β :=
  if k = 0 then (u, (h 0).2) else h k

private lemma replaceZeroFst_snd {α β : Type*} (u : α) (h : ℕ → α × β) (k : ℕ) :
    (replaceZeroFst u h k).2 = (h k).2 := by
  dsimp [replaceZeroFst]
  split_ifs with hk
  · subst hk; rfl
  · rfl

private lemma measurable_replaceZeroFst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (u : α) : Measurable (replaceZeroFst (α := α) (β := β) u) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k = 0
  · subst hk
    have h0 : Measurable (fun h : ℕ → α × β ↦ (u, (h 0).2)) :=
      measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply 0))
    simpa [replaceZeroFst] using h0
  · simpa [replaceZeroFst, hk] using measurable_pi_apply k

private lemma jumpSeqJumpTime_replaceZeroFst {S' : Type*} (u : ℝ≥0∞)
    (h : ℕ → ℝ≥0∞ × Option S') (n : ℕ) :
    jumpSeqJumpTime (replaceZeroFst u h) n = jumpSeqJumpTime h n := by
  induction n with
  | zero => simp [jumpSeqJumpTime_zero]
  | succ n ih => simp [jumpSeqJumpTime_succ, ih, replaceZeroFst]

private lemma jumpSeqExplosionTime_replaceZeroFst {S' : Type*} (u : ℝ≥0∞)
    (h : ℕ → ℝ≥0∞ × Option S') :
    jumpSeqExplosionTime (replaceZeroFst u h) = jumpSeqExplosionTime h := by
  simp [jumpSeqExplosionTime_def, jumpSeqJumpTime_replaceZeroFst]

private lemma jumpSeqToPath_replaceZeroFst {S' : Type*} (u : ℝ≥0∞)
    (h : ℕ → ℝ≥0∞ × Option S') (t : ℝ≥0) :
    jumpSeqToPath (replaceZeroFst u h) t = jumpSeqToPath h t := by
  have heq : ∀ y : S', jumpSeqToPath (replaceZeroFst u h) t = some y ↔
      jumpSeqToPath h t = some y := by
    intro y
    simp only [jumpSeqToPath_eq_some_iff, jumpSeqJumpTime_replaceZeroFst, replaceZeroFst_snd]
  cases hL : jumpSeqToPath (replaceZeroFst u h) t with
  | some y => exact ((heq y).mp hL).symm
  | none =>
      cases hR : jumpSeqToPath h t with
      | none => rfl
      | some y => exact absurd ((heq y).mpr hR) (by simp [hL])

private lemma markovChainLaw_dirac_map_replaceZero (p : ℝ≥0∞ × Option S) :
    (markovChainLaw (Measure.dirac p) Q.jumpHoldKernel).map (replaceZeroFst 0) =
      markovChainLaw (Measure.dirac (0, p.2)) Q.jumpHoldKernel := by
  set P := markovChainLaw (Measure.dirac p) Q.jumpHoldKernel
  have hm0 : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ h 0) := measurable_pi_apply 0
  refine Measure.eq_markovChainLaw (Measure.dirac (0, p.2)) Q.jumpHoldKernel ?_ ?_
  · rw [Measure.map_map hm0 (measurable_replaceZeroFst 0)]
    have hcomp : ((fun h : ℕ → ℝ≥0∞ × Option S ↦ h 0) ∘ replaceZeroFst 0) =
        (fun q : ℝ≥0∞ × Option S ↦ ((0 : ℝ≥0∞), q.2)) ∘ (fun h ↦ h 0) := by
      funext h; simp [replaceZeroFst]
    have hm_f : Measurable (fun q : ℝ≥0∞ × Option S ↦ ((0 : ℝ≥0∞), q.2)) :=
      measurable_const.prodMk measurable_snd
    have hmap0 : P.map ((fun q : ℝ≥0∞ × Option S ↦ ((0 : ℝ≥0∞), q.2)) ∘ fun h ↦ h 0) =
        (P.map fun h ↦ h 0).map (fun q : ℝ≥0∞ × Option S ↦ ((0 : ℝ≥0∞), q.2)) :=
      (Measure.map_map hm_f hm0).symm
    rw [hcomp]
    refine hmap0.trans ?_
    rw [markovChainLaw_map_eval_zero (Measure.dirac p) Q.jumpHoldKernel,
      Measure.map_dirac' hm_f]
  · intro n
    let fFin : (Fin (n + 1) → ℝ≥0∞ × Option S) → (Fin (n + 1) → ℝ≥0∞ × Option S) :=
      fun w i ↦ if i.val = 0 then (0, (w i).2) else w i
    have hfFin : Measurable fFin := by
      rw [measurable_pi_iff]
      intro i
      by_cases hi : i.val = 0
      · simp only [fFin, hi, ↓reduceIte]
        exact measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply i))
      · simp only [fFin, hi, ↓reduceIte]
        exact measurable_pi_apply i
    have hstep_m : Measurable
        (fun h : ℕ → ℝ≥0∞ × Option S ↦ (fun i : Fin (n + 1) ↦ h i.val, h (n + 1))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk (measurable_pi_apply _)
    have hpref_m : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    refine Measure.ext_prod fun {A} {C} hA hC ↦ ?_
    have hcomp_step :
        (fun h : ℕ → ℝ≥0∞ × Option S ↦ (fun i : Fin (n + 1) ↦ h i.val, h (n + 1))) ∘
          replaceZeroFst 0 =
        (Prod.map fFin id) ∘
          (fun h : ℕ → ℝ≥0∞ × Option S ↦ (fun i : Fin (n + 1) ↦ h i.val, h (n + 1))) := by
      funext h
      refine Prod.ext ?_ (by simp [replaceZeroFst])
      funext i
      dsimp [fFin, replaceZeroFst]
      split_ifs with hi
      · simp [hi]
      · rfl
    have hcomp_pref :
        (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.val) ∘ replaceZeroFst 0 =
        fFin ∘ (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.val) := by
      funext h i
      dsimp [fFin, replaceZeroFst]
      split_ifs with hi
      · simp [hi]
      · rfl
    have hpreProd : (Prod.map fFin (id : ℝ≥0∞ × Option S → ℝ≥0∞ × Option S)) ⁻¹' (A ×ˢ C) =
        (fFin ⁻¹' A) ×ˢ C := by
      ext q; simp
    have hLHS :
        ((P.map (replaceZeroFst 0)).map
            (fun h ↦ (fun i : Fin (n + 1) ↦ h i.val, h (n + 1)))) (A ×ˢ C) =
          ∫⁻ w in fFin ⁻¹' A, Q.jumpHoldKernel (w (Fin.last n)) C
            ∂(P.map fun h (i : Fin (n + 1)) ↦ h i.val) := by
      have hmap_s : P.map ((Prod.map fFin (id : ℝ≥0∞ × Option S → ℝ≥0∞ × Option S)) ∘
            fun h ↦ (fun i : Fin (n + 1) ↦ h i.val, h (n + 1))) =
          (P.map fun h ↦ (fun i : Fin (n + 1) ↦ h i.val, h (n + 1))).map (Prod.map fFin id) :=
        (Measure.map_map (hfFin.prodMap measurable_id) hstep_m).symm
      rw [Measure.map_map hstep_m (measurable_replaceZeroFst 0), hcomp_step, hmap_s,
        Measure.map_apply (hfFin.prodMap measurable_id) (hA.prod hC), hpreProd,
        markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac p) Q.jumpHoldKernel n,
        Measure.compProd_apply_prod (hA.preimage hfFin) hC]
      simp [P, Kernel.comap_apply]
    have hRHS :
        (((P.map (replaceZeroFst 0)).map fun h (i : Fin (n + 1)) ↦ h i.val) ⊗ₘ
            Q.jumpHoldKernel.comap
              (fun w : Fin (n + 1) → ℝ≥0∞ × Option S ↦ w (Fin.last n))
              (measurable_pi_apply (Fin.last n))) (A ×ˢ C) =
          ∫⁻ w in fFin ⁻¹' A, Q.jumpHoldKernel (w (Fin.last n)) C
            ∂(P.map fun h (i : Fin (n + 1)) ↦ h i.val) := by
      have hmap_p : P.map (fFin ∘ fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin (n + 1) ↦ h i.val) =
          (P.map fun h (i : Fin (n + 1)) ↦ h i.val).map fFin :=
        (Measure.map_map hfFin hpref_m).symm
      rw [Measure.compProd_apply_prod hA hC,
        Measure.map_map hpref_m (measurable_replaceZeroFst 0), hcomp_pref, hmap_p]
      have hg : Measurable
          (fun w : Fin (n + 1) → ℝ≥0∞ × Option S ↦ Q.jumpHoldKernel (w (Fin.last n)) C) :=
        (Q.jumpHoldKernel.measurable_coe hC).comp (measurable_pi_apply (Fin.last n))
      simp_rw [Kernel.comap_apply]
      rw [setLIntegral_map hA hg hfFin]
      refine setLIntegral_congr_fun (hA.preimage hfFin) fun w _ ↦ ?_
      have hlast : (fFin w (Fin.last n)).2 = (w (Fin.last n)).2 := by
        dsimp [fFin]
        split_ifs <;> rfl
      simp [Q.jumpHoldKernel_apply, hlast]
    exact hLHS.trans hRHS.symm

private lemma jumpSeqLaw_step_one (x : Option S) :
    (Q.jumpSeqLaw x).map (fun h ↦ h 1) = (Q.holdMeasure x).prod (Q.jumpStateMeasure x) := by
  rw [jumpSeqLaw_def,
    Measure.markovChainLaw_map_eval (Measure.dirac (0, x)) Q.jumpHoldKernel 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _)]
  simp [Q.jumpHoldKernel_apply]

private lemma jumpSeqLaw_eval_one_shift_apply (x : S)
    {B : Set ((ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S))} (hB : MeasurableSet B) :
    Q.jumpSeqLaw (some x) ((fun h ↦ (h 1, fun k ↦ h (k + 1))) ⁻¹' B) =
      ∫⁻ p, Q.jumpHoldKernel.markovChainKernel p {g | (p, g) ∈ B}
        ∂((Q.holdMeasure (some x)).prod (Q.jumpStateMeasure (some x))) := by
  set P := Q.jumpSeqLaw (some x)
  let proj : (Fin 2 → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) →
      (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) :=
    fun q ↦ (q.1 (Fin.last 1), q.2)
  have hproj : Measurable proj :=
    ((measurable_pi_apply (Fin.last 1)).comp measurable_fst).prodMk measurable_snd
  have hpref : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin 2 ↦ h i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hshift1 : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun k : ℕ ↦ h (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have hjoint : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦
      (fun i : Fin 2 ↦ h i.val, fun k ↦ h (k + 1))) :=
    hpref.prodMk hshift1
  have hpre : (fun h : ℕ → ℝ≥0∞ × Option S ↦ (h 1, fun k ↦ h (k + 1))) ⁻¹' B =
      (fun h ↦ (fun i : Fin 2 ↦ h i.val, fun k ↦ h (k + 1))) ⁻¹' (proj ⁻¹' B) := by
    ext h; rfl
  have hshift_eq : (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun k : ℕ ↦ h (k + 1)) =
      (TauCeti.Probability.shift (ℝ≥0∞ × Option S))^[1] := by
    funext h k; simp [TauCeti.Probability.shift_apply]
  have hjoint_eq : (fun h : ℕ → ℝ≥0∞ × Option S ↦
        (fun i : Fin 2 ↦ h i.val, fun k ↦ h (k + 1))) =
      fun h ↦ (fun i : Fin 2 ↦ h i.val,
        (TauCeti.Probability.shift (ℝ≥0∞ × Option S))^[1] h) := by
    funext h
    exact Prod.ext rfl (congrFun hshift_eq h)
  have hmap : P.map (fun h ↦ (fun i : Fin 2 ↦ h i.val, fun k ↦ h (k + 1))) =
      (P.map fun h (i : Fin 2) ↦ h i.val) ⊗ₘ
        Q.jumpHoldKernel.markovChainKernel.comap (fun w : Fin 2 → _ ↦ w (Fin.last 1))
          (measurable_pi_apply (Fin.last 1)) := by
    rw [hjoint_eq]
    dsimp only [P]
    rw [jumpSeqLaw_def]
    exact Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
      (Measure.dirac (0, some x)) Q.jumpHoldKernel 1
  rw [hpre, ← Measure.map_apply hjoint (hB.preimage hproj), hmap,
    Measure.compProd_apply (hB.preimage hproj)]
  have hmap_last : (P.map fun h (i : Fin 2) ↦ h i.val).map (fun w ↦ w (Fin.last 1)) =
      (Q.holdMeasure (some x)).prod (Q.jumpStateMeasure (some x)) := by
    rw [Measure.map_map (measurable_pi_apply (Fin.last 1)) hpref]
    exact Q.jumpSeqLaw_step_one (some x)
  have hint_eq : (fun a : Fin 2 → ℝ≥0∞ × Option S ↦
      ((Q.jumpHoldKernel.markovChainKernel.comap (fun w : Fin 2 → _ ↦ w (Fin.last 1))
        (measurable_pi_apply (Fin.last 1))) a) (Prod.mk a ⁻¹' (proj ⁻¹' B))) =
      fun a : Fin 2 → ℝ≥0∞ × Option S ↦
        Q.jumpHoldKernel.markovChainKernel (a (Fin.last 1)) {g | (a (Fin.last 1), g) ∈ B} := by
    funext a
    rw [Kernel.comap_apply]
    rfl
  rw [hint_eq]
  have hl := lintegral_map (μ := P.map fun h (i : Fin 2) ↦ h i.val)
    (Kernel.measurable_kernel_prodMk_left (κ := Q.jumpHoldKernel.markovChainKernel) hB)
    (measurable_pi_apply (Fin.last 1))
  rw [hmap_last] at hl
  exact hl.symm

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma holdMeasure_lintegral_Iic_coe (x : S) (t : ℝ≥0) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u in Set.Iic (t : ℝ≥0∞), f u ∂(Q.holdMeasure (some x)) =
      ∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Q.totalRate x * Real.exp (-Q.totalRate x * u)) *
          f (ENNReal.ofReal u) := by
  rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
  · have hm : Q.holdMeasure (some x) (Set.Iic (t : ℝ≥0∞)) = 0 := by
      rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm, Measure.dirac_apply' _ measurableSet_Iic]
      simp
    rw [setLIntegral_measure_zero _ _ hm, ← h0]
    simp
  · rw [Q.holdMeasure_of_totalRate_pos hpos, ← lintegral_indicator measurableSet_Iic,
      lintegral_map (hf.indicator measurableSet_Iic) ENNReal.measurable_ofReal]
    have hpdf : expMeasure (Q.totalRate x) =
        volume.withDensity (fun u ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u)) := rfl
    rw [hpdf]
    change ∫⁻ a, ((Set.Iic (t : ℝ≥0∞)).indicator f ∘ ENNReal.ofReal) a ∂(volume.withDensity _) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume
      (Measurable.ennreal_ofReal (measurable_exponentialPDFReal (Q.totalRate x)))
      ((hf.indicator measurableSet_Iic).comp ENNReal.measurable_ofReal)]
    simp_rw [Pi.mul_apply, Function.comp_apply]
    rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (0 : ℝ)) (b := t))]
    have hcompl0 : ∫⁻ u in (Set.Ioo (0 : ℝ) t)ᶜ,
        ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) *
          (Set.Iic (t : ℝ≥0∞)).indicator f (ENNReal.ofReal u) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      have hne0 : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) t)ᶜ), u ≠ (0 : ℝ) :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hnet : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) t)ᶜ), u ≠ (t : ℝ) :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hmem : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) t)ᶜ), u ∉ Set.Ioo (0 : ℝ) t :=
        ae_restrict_mem measurableSet_Ioo.compl
      filter_upwards [hne0, hnet, hmem] with u hu0 hut hu_out
      rcases lt_or_gt_of_ne hu0 with hneg | hpos_u
      · have hzero : exponentialPDF (Q.totalRate x) u = 0 := exponentialPDF_of_neg hneg
        change exponentialPDF (Q.totalRate x) u * _ = _
        rw [hzero, zero_mul]
      · have hgt : (t : ℝ) < u := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hut rfl
          · exact hu_out ⟨hpos_u, hlt⟩
        have hnot : ENNReal.ofReal u ∉ Set.Iic (t : ℝ≥0∞) := by
          simp only [Set.mem_Iic, not_le, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_lt_ofReal_iff hpos_u |>.mpr hgt
        simp [Set.indicator_of_notMem hnot]
    rw [hcompl0, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hexp : ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) =
        ENNReal.ofReal (Q.totalRate x * Real.exp (-Q.totalRate x * u)) := by
      change exponentialPDF (Q.totalRate x) u = _
      rw [exponentialPDF_of_nonneg hu.1.le, neg_mul]
    have hmem : ENNReal.ofReal u ∈ Set.Iic (t : ℝ≥0∞) := by
      simp only [Set.mem_Iic, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hu.2.le
    rw [hexp, Set.indicator_of_mem hmem]

omit [Countable S] [MeasurableSingletonClass S] in
private lemma jumpStateMeasure_lintegral (x : S) {g : Option S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y', g y' ∂(Q.jumpStateMeasure (some x)) =
      if Q.totalRate x = 0 then g (some x)
      else ENNReal.ofReal (Q.cemeteryRate x / Q.totalRate x) * g none +
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z / Q.totalRate x) * g (some z)) := by
  by_cases h0 : Q.totalRate x = 0
  · rw [ite_eq_left h0, Q.jumpStateMeasure_of_totalRate_eq_zero h0, lintegral_dirac' _ hg]
  · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
    rw [ite_eq_right h0, Q.jumpStateMeasure_of_totalRate_pos hpos, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac' _ hg, lintegral_sum_measure]
    congr 1
    refine tsum_congr fun z ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hg]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : z ∈ ({x}ᶜ : Set S) := by simp [hzx]
      rw [Set.indicator_of_mem hne, ite_eq_right hzx, smul_eq_mul]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma measurable_transProbStep_sub (n : ℕ) (x y : S) :
    Measurable (fun t : ℝ ↦ Q.transProbStep n t.toNNReal x y) := by
  classical
  induction n generalizing x y with
  | zero =>
      change Measurable (fun t : ℝ ↦ @ite _ (x = y) (Classical.propDecidable _)
        (ENNReal.ofReal (Real.exp (-Q.totalRate x * (t.toNNReal : ℝ)))) 0)
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        fun_prop
      · simp only [hxy, ↓reduceIte]
        exact measurable_const
  | succ n ih =>
      have heq : (fun t : ℝ ↦ Q.transProbStep (n + 1) t.toNNReal x y) =
          fun t : ℝ ↦
            (@ite _ (x = y) (Classical.propDecidable _)
              (ENNReal.ofReal (Real.exp (-Q.totalRate x * (t.toNNReal : ℝ)))) 0) +
            ENNReal.ofReal (Real.exp (-Q.totalRate x * (t.toNNReal : ℝ))) *
              ∫⁻ v in Set.Ioo (0 : ℝ) t.toNNReal,
                ENNReal.ofReal (Real.exp (Q.totalRate x * v)) *
                  ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                    (ENNReal.ofReal (Q x z) * Q.transProbStep n v.toNNReal z y) := by
        ext t
        rw [transProbStep_succ]
        congr 1
        have hsub :
            ∫⁻ u in Set.Ioo (0 : ℝ) (t.toNNReal : ℝ),
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x z) * Q.transProbStep n (t.toNNReal - u.toNNReal) z y) =
            ∫⁻ v in Set.Ioo (0 : ℝ) (t.toNNReal : ℝ),
              ENNReal.ofReal (Real.exp (-Q.totalRate x * ((t.toNNReal : ℝ) - v))) *
                ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x z) * Q.transProbStep n v.toNNReal z y) := by
          let f : ℝ → ℝ≥0∞ := fun v ↦
            ENNReal.ofReal (Real.exp (-Q.totalRate x * ((t.toNNReal : ℝ) - v))) *
              ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x z) * Q.transProbStep n v.toNNReal z y)
          have hpre_Ioo : (fun u : ℝ ↦ (t.toNNReal : ℝ) - u) ⁻¹' Set.Ioo (0 : ℝ) t.toNNReal =
              Set.Ioo (0 : ℝ) t.toNNReal := by
            ext u
            simp only [Set.mem_preimage, Set.mem_Ioo, sub_pos, sub_lt_self_iff]
            exact and_comm
          have hmp := (Measure.measurePreserving_sub_left volume (t.toNNReal : ℝ))
          have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft _).measurableEmbedding f
            (Set.Ioo (0 : ℝ) t.toNNReal)
          rw [hpre_Ioo] at he
          refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_).trans he
          dsimp [f]
          have hsub_u : t.toNNReal - u.toNNReal = ((t.toNNReal : ℝ) - u).toNNReal := by
            ext
            have hle : u.toNNReal ≤ t.toNNReal :=
              NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2.le)
            rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le),
              Real.coe_toNNReal _ hu.1.le]
          rw [sub_sub_cancel, hsub_u]
          simp only [Real.coe_toNNReal']
        rw [hsub, ← lintegral_const_mul]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 3
          ring
        · refine (Measurable.ennreal_ofReal (by fun_prop)).mul ?_
          refine Measurable.tsum fun z ↦ ?_
          by_cases hzx : z = x
          · simp only [hzx, ↓reduceIte]; exact measurable_const
          · simp only [hzx, ↓reduceIte]
            exact measurable_const.mul (ih z y)
      rw [heq]
      refine Measurable.add ?_ ?_
      · by_cases hxy : x = y
        · simp only [hxy, ↓reduceIte]; fun_prop
        · simp only [hxy, ↓reduceIte]; exact measurable_const
      · refine (Measurable.ennreal_ofReal (by fun_prop)).mul ?_
        refine Monotone.measurable fun t₁ t₂ ht ↦ ?_
        exact lintegral_mono_set (Set.Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr
          (Real.toNNReal_le_toNNReal ht)))

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma measurable_transProbStep_sub_nnreal (n : ℕ) (t : ℝ≥0) (z y : S) :
    Measurable (fun u : ℝ≥0∞ ↦ Q.transProbStep n (t - u.toNNReal) z y) := by
  have heq : (fun u : ℝ≥0∞ ↦ Q.transProbStep n (t - u.toNNReal) z y) =
      (fun r : ℝ ↦ Q.transProbStep n r.toNNReal z y) ∘
        (fun u : ℝ≥0∞ ↦ ((t - u.toNNReal : ℝ≥0) : ℝ)) := by
    funext u; simp [Real.toNNReal_coe]
  rw [heq]
  have hsub : Measurable (fun u : ℝ≥0 ↦ ((t - u : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp (continuous_const.sub continuous_id)).measurable
  exact (Q.measurable_transProbStep_sub n z y).comp (hsub.comp ENNReal.measurable_toNNReal)

private lemma toNNReal_ofReal (u : ℝ) : (ENNReal.ofReal u).toNNReal = u.toNNReal := by
  by_cases hu : 0 ≤ u
  · conv_lhs => rw [← Real.coe_toNNReal u hu]
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]
  · have hle := le_of_not_ge hu
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toNNReal_zero, Real.toNNReal_of_nonpos hle]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma measurable_transProbStep_sub_real (n : ℕ) (t : ℝ≥0) (z y : S) :
    Measurable (fun u : ℝ ↦ Q.transProbStep n (t - u.toNNReal) z y) := by
  have heq : (fun u : ℝ ↦ Q.transProbStep n (t - u.toNNReal) z y) =
      (fun r : ℝ≥0∞ ↦ Q.transProbStep n (t - r.toNNReal) z y) ∘ ENNReal.ofReal := by
    funext u; simp [toNNReal_ofReal]
  rw [heq]
  exact (Q.measurable_transProbStep_sub_nnreal n t z y).comp ENNReal.measurable_ofReal

private lemma jumpSeqJumpTime_shift_add {S' : Type*} (h : ℕ → ℝ≥0∞ × Option S') (m : ℕ) :
    jumpSeqJumpTime h (m + 1) = (h 1).1 + jumpSeqJumpTime (fun k ↦ h (k + 1)) m := by
  induction m with
  | zero => simp [jumpSeqJumpTime_zero]
  | succ m ih =>
      rw [jumpSeqJumpTime_succ, ih, jumpSeqJumpTime_succ, add_assoc]

private lemma jumpSeqToPath_shift_add {S' : Type*} {h : ℕ → ℝ≥0∞ × Option S'} {t : ℝ≥0}
    (h0 : (h 0).2 ≠ none) (hle : (h 1).1 ≤ (t : ℝ≥0∞)) {y : S'} :
    jumpSeqToPath h t = some y ↔
      jumpSeqToPath (fun k ↦ h (k + 1)) (t - (h 1).1.toNNReal) = some y := by
  have h1ne : (h 1).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  set u : ℝ≥0 := (h 1).1.toNNReal
  have hu_coe : (u : ℝ≥0∞) = (h 1).1 := ENNReal.coe_toNNReal h1ne
  have hut : u ≤ t := ENNReal.coe_le_coe.mp (hu_coe.symm ▸ hle)
  have ht_eq : (t : ℝ≥0∞) = (u : ℝ≥0∞) + ((t - u : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hut]
  simp only [jumpSeqToPath_eq_some_iff]
  constructor
  · rintro ⟨m, hm1, hm2, hnone, hval⟩
    rcases m with _ | k
    · simp only [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero, zero_add] at hm2
      exact absurd (hm2.trans_le hle) (lt_irrefl _)
    · refine ⟨k, ?_, ?_, fun j hj ↦ hnone (j + 1) (by omega), hval⟩
      · rw [jumpSeqJumpTime_shift_add, ← hu_coe, ht_eq] at hm1
        exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).mp hm1
      · rw [jumpSeqJumpTime_shift_add, ← hu_coe, ht_eq] at hm2
        exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp hm2
  · rintro ⟨k, hk1, hk2, hnone, hval⟩
    refine ⟨k + 1, ?_, ?_, ?_, hval⟩
    · rw [jumpSeqJumpTime_shift_add, ← hu_coe, ht_eq]
      gcongr
    · rw [jumpSeqJumpTime_shift_add, ← hu_coe, ht_eq]
      exact ENNReal.add_lt_add_left ENNReal.coe_ne_top hk2
    · intro j hj
      rcases j with _ | j
      · exact h0
      · exact hnone j (by omega)

private lemma jumpSeqLaw_eventN_eq_transProbStep (n : ℕ) (t : ℝ≥0) (x y : S) :
    Q.jumpSeqLaw (some x) (eventN (S := S) n t y) = Q.transProbStep n t x y := by
  classical
  induction n generalizing t x y with
  | zero =>
      have hae : eventN (S := S) 0 t y =ᵐ[Q.jumpSeqLaw (some x)]
          {h | x = y ∧ (t : ℝ≥0∞) < (h 1).1} := by
        filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x),
          Q.ctmcLaw_jumpSeq_ae_hold_pos (some x)] with h h0 hpos
        simp only [eventN, Set.mem_ofPred_eq, jumpSeqJumpTime_succ, jumpSeqJumpTime_zero, zero_add]
        constructor
        · rintro ⟨hlt, hp⟩
          rcases jumpSeqToPath_eq_some_iff.mp hp with ⟨m, hm1, _, _, hm_val⟩
          rcases m with _ | k
          · have hxy : some x = some y := by rw [← hm_val, h0]
            exact ⟨Option.some.inj hxy, hlt⟩
          · have h1le : (h 1).1 ≤ jumpSeqJumpTime h (k + 1) := by
              simpa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero] using
                jumpSeqJumpTime_mono h (Nat.succ_le_succ (Nat.zero_le k))
            exact absurd (hlt.trans_le (h1le.trans hm1)) (lt_irrefl _)
        · rintro ⟨rfl, hlt⟩
          refine ⟨hlt, jumpSeqToPath_eq_some_iff.mpr
            ⟨0, by simp [jumpSeqJumpTime_zero],
              by simpa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero] using hlt, ?_, ?_⟩⟩
          · intro k hk
            obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
            simp [h0]
          · simp [h0]
      rw [measure_congr hae, transProbStep_zero]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, true_and]
        have hpre : {h : ℕ → ℝ≥0∞ × Option S | (t : ℝ≥0∞) < (h 1).1} =
            (fun h ↦ h 1) ⁻¹' (Set.Ioi (t : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) := by
          ext h; simp
        have hm : MeasurableSet (Set.Ioi (t : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) :=
          measurableSet_Ioi.prod MeasurableSet.univ
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hm, Q.jumpSeqLaw_step_one (some x),
          Measure.prod_prod, measure_univ, mul_one, Q.holdMeasure_Ioi_coe x t]
      · simp [hxy]
  | succ n ih =>
      have hae : eventN (S := S) (n + 1) t y =ᵐ[Q.jumpSeqLaw (some x)]
          ({h | x = y ∧ (t : ℝ≥0∞) < (h 1).1} ∪
            {h | (h 1).1 ≤ (t : ℝ≥0∞) ∧
              (fun k ↦ h (k + 1)) ∈ eventN (S := S) n (t - (h 1).1.toNNReal) y}) := by
        filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)] with h h0
        simp only [eventN, Set.mem_ofPred_eq, Set.mem_union]
        rcases lt_or_ge (t : ℝ≥0∞) (h 1).1 with hlt | hle
        · have hle_n2 : (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 2) :=
            lt_of_lt_of_le (by simpa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero] using hlt)
              (jumpSeqJumpTime_mono h (Nat.succ_le_succ (Nat.zero_le _)))
          constructor
          · rintro ⟨_, hp⟩
            rcases jumpSeqToPath_eq_some_iff.mp hp with ⟨m, hm1, _, _, hm_val⟩
            rcases m with _ | k
            · exact Or.inl ⟨Option.some.inj (by rw [← hm_val, h0]), hlt⟩
            · have h1le : (h 1).1 ≤ jumpSeqJumpTime h (k + 1) := by
                simpa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero] using
                  jumpSeqJumpTime_mono h (Nat.succ_le_succ (Nat.zero_le k))
              exact absurd (hlt.trans_le (h1le.trans hm1)) (lt_irrefl _)
          · rintro (⟨rfl, _⟩ | ⟨hle', _⟩)
            · refine ⟨hle_n2, jumpSeqToPath_eq_some_iff.mpr
                ⟨0, by simp [jumpSeqJumpTime_zero],
                  by simpa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero] using hlt, ?_, ?_⟩⟩
              · intro k hk
                obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
                simp [h0]
              · simp [h0]
            · exact absurd hlt (not_lt.mpr hle')
        · have h0ne : (h 0).2 ≠ none := by simp [h0]
          have h1ne : (h 1).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
          have hut : (h 1).1.toNNReal ≤ t :=
            ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal h1ne).symm ▸ hle)
          have ht_eq : (t : ℝ≥0∞) = ((h 1).1.toNNReal : ℝ≥0∞) +
              ((t - (h 1).1.toNNReal : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.coe_add, add_tsub_cancel_of_le hut]
          have htime : (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 2) ↔
              ((t - (h 1).1.toNNReal : ℝ≥0) : ℝ≥0∞) <
                jumpSeqJumpTime (fun k ↦ h (k + 1)) (n + 1) := by
            rw [jumpSeqJumpTime_shift_add, ← ENNReal.coe_toNNReal h1ne, ht_eq]
            exact ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top
          have hpath := jumpSeqToPath_shift_add h0ne hle (y := y)
          constructor
          · rintro ⟨ht', hp⟩
            exact Or.inr ⟨hle, htime.mp ht', hpath.mp hp⟩
          · rintro (⟨_, hlt⟩ | ⟨_, ht', hp⟩)
            · exact absurd hlt (not_lt.mpr hle)
            · exact ⟨htime.mpr ht', hpath.mpr hp⟩
      let B : Set ((ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S)) :=
        {q | q.1.1 ≤ (t : ℝ≥0∞) ∧
          ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞) < jumpSeqJumpTime q.2 (n + 1) ∧
          jumpSeqToPath q.2 (t - q.1.1.toNNReal) = some y}
      have hB : MeasurableSet B := by
        have hm_sub : Measurable (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
            ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞)) :=
          ENNReal.continuous_coe.measurable.comp (measurable_const.sub
            (ENNReal.measurable_toNNReal.comp (measurable_fst.comp measurable_fst)))
        have hm_j : ∀ m : ℕ, Measurable
            (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦ jumpSeqJumpTime q.2 m) :=
          fun m ↦ (measurable_jumpSeqJumpTime m).comp measurable_snd
        have heval2 : ∀ k : ℕ, Measurable
            (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦ (q.2 k).2) :=
          fun k ↦ measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
        have hB1 : MeasurableSet
            {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) | q.1.1 ≤ (t : ℝ≥0∞)} :=
          measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
        have hB2 : MeasurableSet
            {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) |
              ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞) < jumpSeqJumpTime q.2 (n + 1)} :=
          measurableSet_lt hm_sub (hm_j (n + 1))
        have hB3 : MeasurableSet
            {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) |
              jumpSeqToPath q.2 (t - q.1.1.toNNReal) = some y} := by
          have heqB3 :
              {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) |
                jumpSeqToPath q.2 (t - q.1.1.toNNReal) = some y} =
              ⋃ m : ℕ,
                ({q | jumpSeqJumpTime q.2 m ≤ ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞)} ∩
                 {q | ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞) < jumpSeqJumpTime q.2 (m + 1)} ∩
                 (⋂ k ∈ Finset.range (m + 1), {q | (q.2 k).2 ≠ none}) ∩
                 {q | (q.2 m).2 = some y}) := by
            ext q
            simp only [Set.mem_ofPred_eq, jumpSeqToPath_eq_some_iff, Set.mem_iUnion,
              Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, and_assoc]
          rw [heqB3]
          refine MeasurableSet.iUnion fun m ↦ ?_
          have hsing_y : MeasurableSet ({some y} : Set (Option S)) := by
            simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
              (measurableSet_singleton y)
          refine (((measurableSet_le (hm_j m) hm_sub).inter
            (measurableSet_lt hm_sub (hm_j (m + 1)))).inter ?_).inter ?_
          · refine MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ ?_
            exact (Option.measurableSet_none.preimage (heval2 k)).compl
          · exact hsing_y.preimage (heval2 m)
        have hB_eq : B =
            {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) | q.1.1 ≤ (t : ℝ≥0∞)} ∩
              {q | ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞) < jumpSeqJumpTime q.2 (n + 1)} ∩
              {q | jumpSeqToPath q.2 (t - q.1.1.toNNReal) = some y} := by
          ext q
          simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
        rw [hB_eq]
        exact (hB1.inter hB2).inter hB3
      have hdisj : Disjoint {h : ℕ → ℝ≥0∞ × Option S | x = y ∧ (t : ℝ≥0∞) < (h 1).1}
          ((fun h ↦ (h 1, fun k ↦ h (k + 1))) ⁻¹' B) := by
        rw [Set.disjoint_iff]
        rintro h ⟨⟨_, hlt⟩, hle, _⟩
        exact absurd hlt (not_lt.mpr hle)
      have hmB_pre :
          MeasurableSet ((fun h : ℕ → ℝ≥0∞ × Option S ↦ (h 1, fun k ↦ h (k + 1))) ⁻¹' B) :=
        hB.preimage ((measurable_pi_apply 1).prodMk
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)))
      have hpart1 : Q.jumpSeqLaw (some x) {h | x = y ∧ (t : ℝ≥0∞) < (h 1).1} =
          if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0 := by
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, true_and]
          have hpre : {h : ℕ → ℝ≥0∞ × Option S | (t : ℝ≥0∞) < (h 1).1} =
              (fun h ↦ h 1) ⁻¹' (Set.Ioi (t : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) := by
            ext h; simp
          have hm : MeasurableSet (Set.Ioi (t : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) :=
            measurableSet_Ioi.prod MeasurableSet.univ
          rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hm,
            Q.jumpSeqLaw_step_one (some x), Measure.prod_prod, measure_univ, mul_one,
            Q.holdMeasure_Ioi_coe x t]
        · simp [hxy]
      have hpart2 :
          Q.jumpSeqLaw (some x) ((fun h ↦ (h 1, fun k ↦ h (k + 1))) ⁻¹' B) =
            ∫⁻ u in Set.Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) := by
        rw [Q.jumpSeqLaw_eval_one_shift_apply x hB]
        have hker_eval : ∀ p : ℝ≥0∞ × Option S,
            Q.jumpHoldKernel.markovChainKernel p {g | (p, g) ∈ B} =
              if p.1 ≤ (t : ℝ≥0∞) then
                match p.2 with
                | none => 0
                | some z => Q.transProbStep n (t - p.1.toNNReal) z y
              else 0 := by
          intro p
          by_cases hle : p.1 ≤ (t : ℝ≥0∞)
          · simp only [hle, ↓reduceIte]
            have hev : {g : ℕ → ℝ≥0∞ × Option S | (p, g) ∈ B} =
                replaceZeroFst 0 ⁻¹' eventN (S := S) n (t - p.1.toNNReal) y := by
              ext g
              simp only [Set.mem_ofPred_eq, B, hle, true_and, Set.mem_preimage, eventN,
                jumpSeqJumpTime_replaceZeroFst, jumpSeqToPath_replaceZeroFst]
            rw [hev, Kernel.markovChainKernel_apply,
              ← Measure.map_apply (measurable_replaceZeroFst 0) (measurableSet_eventN _ _ _),
              Q.markovChainLaw_dirac_map_replaceZero p, ← Q.jumpSeqLaw_def]
            cases hp2 : p.2 with
            | none =>
                have hnone : ∀ᵐ g ∂(Q.jumpSeqLaw none), (g 0).2 = none := by
                  filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero none] with g hg0
                  simp [hg0]
                rw [measure_eq_zero_iff_ae_notMem.mpr]
                filter_upwards [hnone] with g hg
                rintro ⟨_, hp⟩
                rcases jumpSeqToPath_eq_some_iff.mp hp with ⟨m, _, _, hnone_g, _⟩
                exact hnone_g 0 (Nat.zero_le m) hg
            | some z =>
                exact ih (t - p.1.toNNReal) z y
          · simp only [hle, ↓reduceIte]
            have hempty : {g : ℕ → ℝ≥0∞ × Option S | (p, g) ∈ B} = ∅ := by
              ext g
              simp [B, hle]
            rw [hempty, measure_empty]
        simp_rw [hker_eval]
        have hmeas_prod : Measurable (fun p : ℝ≥0∞ × Option S ↦
            if p.1 ≤ (t : ℝ≥0∞) then
              match p.2 with
              | none => (0 : ℝ≥0∞)
              | some z => Q.transProbStep n (t - p.1.toNNReal) z y
            else 0) := by
          refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_
            measurable_const
          have heq_m : (fun p : ℝ≥0∞ × Option S ↦
              match p.2 with
              | none => (0 : ℝ≥0∞)
              | some z => Q.transProbStep n (t - p.1.toNNReal) z y) =
              fun p ↦ ∑' z : S, if p.2 = some z then
                Q.transProbStep n (t - p.1.toNNReal) z y else 0 := by
            ext p
            cases p.2 with
            | none => simp
            | some z => simp
          rw [heq_m]
          refine Measurable.tsum fun z ↦ ?_
          have hsing : MeasurableSet ({some z} : Set (Option S)) := by
            simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
              (measurableSet_singleton z)
          refine Measurable.ite (hsing.preimage measurable_snd) ?_ measurable_const
          exact (Q.measurable_transProbStep_sub_nnreal n t z y).comp measurable_fst
        rw [lintegral_prod _ hmeas_prod.aemeasurable]
        by_cases h0 : Q.totalRate x = 0
        · have hhold0 : Q.holdMeasure (some x) (Set.Iic (t : ℝ≥0∞)) = 0 := by
            rw [Q.holdMeasure_of_totalRate_eq_zero h0, Measure.dirac_apply' _ measurableSet_Iic]
            simp
          have hLHS0 : ∫⁻ u, ∫⁻ y',
              (if u ≤ (t : ℝ≥0∞) then
                match y' with
                | none => (0 : ℝ≥0∞)
                | some z => Q.transProbStep n (t - u.toNNReal) z y
              else 0) ∂Q.jumpStateMeasure (some x) ∂Q.holdMeasure (some x) = 0 := by
            have hsplit := lintegral_add_compl (μ := Q.holdMeasure (some x))
              (fun u ↦ ∫⁻ y',
                (if u ≤ (t : ℝ≥0∞) then
                  match y' with
                  | none => (0 : ℝ≥0∞)
                  | some z => Q.transProbStep n (t - u.toNNReal) z y
                else 0) ∂Q.jumpStateMeasure (some x))
              (measurableSet_Iic (a := (t : ℝ≥0∞)))
            have h1 : ∫⁻ u in Set.Iic (t : ℝ≥0∞), ∫⁻ y',
                (if u ≤ (t : ℝ≥0∞) then
                  match y' with
                  | none => (0 : ℝ≥0∞)
                  | some z => Q.transProbStep n (t - u.toNNReal) z y
                else 0) ∂Q.jumpStateMeasure (some x) ∂Q.holdMeasure (some x) = 0 :=
              setLIntegral_measure_zero _ _ hhold0
            have h2 : ∫⁻ u in (Set.Iic (t : ℝ≥0∞))ᶜ, ∫⁻ y',
                (if u ≤ (t : ℝ≥0∞) then
                  match y' with
                  | none => (0 : ℝ≥0∞)
                  | some z => Q.transProbStep n (t - u.toNNReal) z y
                else 0) ∂Q.jumpStateMeasure (some x) ∂Q.holdMeasure (some x) = 0 := by
              refine setLIntegral_eq_zero measurableSet_Iic.compl fun u hu ↦ ?_
              have hnot : ¬ u ≤ (t : ℝ≥0∞) := by simpa using hu
              simp [hnot]
            rw [← hsplit, h1, h2, zero_add]
          have hRHS0 : ∫⁻ u in Set.Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) = 0 := by
            refine setLIntegral_eq_zero measurableSet_Ioo fun u _ ↦ ?_
            have hzero_z : (fun z : S ↦ @ite _ (z = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) = 0 := by
              funext z
              by_cases hzx : z = x
              · simp [hzx]
              · have hq0 : Q x z = 0 := by
                  have := Q.abs_entry_le_totalRate x z
                  rw [h0, abs_nonpos_iff] at this
                  exact this
                simp [hzx, hq0]
            simp [hzero_z]
          exact hLHS0.trans hRHS0.symm
        · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
          have heq_inner : (fun u : ℝ≥0∞ ↦ ∫⁻ y',
              (if u ≤ (t : ℝ≥0∞) then
                match y' with
                | none => (0 : ℝ≥0∞)
                | some z => Q.transProbStep n (t - u.toNNReal) z y
              else 0) ∂(Q.jumpStateMeasure (some x))) =
              (Set.Iic (t : ℝ≥0∞)).indicator (fun u ↦
                ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q x z / Q.totalRate x) *
                    Q.transProbStep n (t - u.toNNReal) z y)) := by
            ext u
            by_cases hu : u ≤ (t : ℝ≥0∞)
            · rw [Set.indicator_of_mem hu]
              simp only [hu, ↓reduceIte]
              have hg_m : Measurable (fun y' : Option S ↦ match y' with
                  | none => (0 : ℝ≥0∞)
                  | some z => Q.transProbStep n (t - u.toNNReal) z y) :=
                Option.measurable_iff.mpr (measurable_of_countable _)
              rw [Q.jumpStateMeasure_lintegral x hg_m, ite_eq_right h0, mul_zero, zero_add]
            · rw [Set.indicator_of_notMem hu]
              simp [hu]
          have hf_meas : Measurable (fun u : ℝ≥0∞ ↦
              ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q x z / Q.totalRate x) *
                  Q.transProbStep n (t - u.toNNReal) z y)) := by
            refine Measurable.tsum fun z ↦ ?_
            by_cases hzx : z = x
            · simp only [hzx, ↓reduceIte]; exact measurable_const
            · simp only [hzx, ↓reduceIte]
              exact measurable_const.mul (Q.measurable_transProbStep_sub_nnreal n t z y)
          rw [heq_inner, lintegral_indicator measurableSet_Iic,
            Q.holdMeasure_lintegral_Iic_coe x t hf_meas]
          refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          conv_rhs => rw [← ENNReal.tsum_mul_left]
          have hu_nn : (ENNReal.ofReal u).toNNReal = u.toNNReal := toNNReal_ofReal u
          refine tsum_congr fun z ↦ ?_
          by_cases hzx : z = x
          · simp [hzx]
          · simp only [hzx, ↓reduceIte, hu_nn]
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hdiv_eq : Q.totalRate x * Real.exp (-Q.totalRate x * u) *
                (Q x z / Q.totalRate x) = Real.exp (-Q.totalRate x * u) * Q x z := by
              field_simp [hpos.ne']
            rw [hdiv_eq, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [measure_congr hae]
      change Q.jumpSeqLaw (some x) ({h | x = y ∧ (t : ℝ≥0∞) < (h 1).1} ∪
        ((fun h ↦ (h 1, fun k ↦ h (k + 1))) ⁻¹' B)) = _
      rw [measure_union hdisj hmB_pre, hpart1, hpart2, transProbStep_succ]

/-- Identification of the extended transition probabilities with the supremum of minimal backward
iterates: `Q.transProbENN t x y = ⨆ n : ℕ, Q.transProbStep n t x y`. -/
theorem transProbENN_eq_iSup_transProbStep (t : ℝ≥0) (x y : S) :
    Q.transProbENN t x y = ⨆ n : ℕ, Q.transProbStep n t x y := by
  rw [transProbENN_def, ctmcLaw_def, Measure.map_apply (measurable_jumpSeqToPath (S := S))
    (measurableSet_eval_some t y)]
  have hpre : jumpSeqToPath ⁻¹' {ω : CTMCPath S | ω t = some y} =
      {h : ℕ → ℝ≥0∞ × Option S | jumpSeqToPath h t = some y} := rfl
  rw [hpre, ← measure_congr (Q.iUnion_eventN_ae x y t),
    (eventN_mono t y).measure_iUnion]
  exact iSup_congr fun n ↦ Q.jumpSeqLaw_eventN_eq_transProbStep n t x y

/-- `Q.transProbENN 0 x y = if x = y then 1 else 0`. -/
lemma transProbENN_zero (x y : S) [Decidable (x = y)] :
    Q.transProbENN 0 x y = if x = y then 1 else 0 := by
  rw [Q.transProbENN_eq_iSup_transProbStep]
  have hstep : ∀ n : ℕ, Q.transProbStep n 0 x y = if x = y then 1 else 0 := by
    intro n
    cases n with
    | zero => simp [transProbStep_zero]
    | succ n =>
        rw [transProbStep_succ]
        simp
  simp [hstep]

/-- `Q.transProbENN 0 x x = 1`. -/
@[simp]
lemma transProbENN_zero_self (x : S) : Q.transProbENN 0 x x = 1 := by
  classical
  rw [Q.transProbENN_zero, ite_eq_left rfl]

/-- `Q.transProbENN 0 x y = 0` when `x ≠ y`. -/
@[simp]
lemma transProbENN_zero_of_ne {x y : S} (hxy : x ≠ y) : Q.transProbENN 0 x y = 0 := by
  classical
  rw [Q.transProbENN_zero, ite_eq_right hxy]

/-- `Q.transProb 0 x y = if x = y then 1 else 0`. -/
lemma transProb_zero (x y : S) [Decidable (x = y)] :
    Q.transProb 0 x y = if x = y then 1 else 0 := by
  rw [transProb_def, Q.transProbENN_zero]
  split_ifs <;> simp

/-- `Q.transProb 0 x x = 1`. -/
@[simp]
lemma transProb_zero_self (x : S) : Q.transProb 0 x x = 1 := by
  classical
  rw [Q.transProb_zero, ite_eq_left rfl]

/-- `Q.transProb 0 x y = 0` when `x ≠ y`. -/
@[simp]
lemma transProb_zero_of_ne {x y : S} (hxy : x ≠ y) : Q.transProb 0 x y = 0 := by
  classical
  rw [Q.transProb_zero, ite_eq_right hxy]

/-- `Q.transProbStep n t x y ≤ Q.transProbENN t x y`. -/
lemma transProbStep_le_transProbENN (n : ℕ) (t : ℝ≥0) (x y : S) :
    Q.transProbStep n t x y ≤ Q.transProbENN t x y := by
  rw [Q.transProbENN_eq_iSup_transProbStep]
  exact le_iSup (fun m ↦ Q.transProbStep m t x y) n

/-- `ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) ≤ Q.transProbENN t x x`. -/
lemma transProbENN_diag_ge_exp (t : ℝ≥0) (x : S) :
    ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) ≤ Q.transProbENN t x x := by
  have h0 := Q.transProbStep_le_transProbENN 0 t x x
  simpa only [transProbStep_zero_self] using h0

/-- `Real.exp (-Q.totalRate x * t) ≤ Q.transProb t x x`. -/
lemma transProb_diag_ge_exp (t : ℝ≥0) (x : S) :
    Real.exp (-Q.totalRate x * t) ≤ Q.transProb t x x := by
  have hle := Q.transProbENN_diag_ge_exp t x
  rw [← Q.ofReal_transProb t x x] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Q.transProb_nonneg t x x)).mp hle

private lemma finset_sum_iSup_ennreal {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ i ∈ s, Monotone (fun n ↦ f n i)) :
    (⨆ n : ℕ, ∑ i ∈ s, f n i) = ∑ i ∈ s, ⨆ n : ℕ, f n i := by
  classical
  refine le_antisymm (iSup_le fun n ↦ Finset.sum_le_sum fun i _ ↦ le_iSup (fun m ↦ f m i) n) ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h_ih : (∑ i ∈ s, ⨆ n : ℕ, f n i) ≤ ⨆ n : ℕ, ∑ i ∈ s, f n i :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine le_trans (add_le_add le_rfl h_ih) ?_
      rw [ENNReal.iSup_add]
      simp_rw [ENNReal.add_iSup]
      refine iSup_le fun m ↦ iSup_le fun k ↦ ?_
      refine le_iSup_of_le (max m k) ?_
      rw [Finset.sum_insert ha]
      refine add_le_add (hf a (Finset.mem_insert_self a s) (le_max_left m k)) ?_
      exact Finset.sum_le_sum fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi) (le_max_right m k)

/-- Extended transition probabilities satisfy the backward Volterra integral equation. -/
theorem transProbENN_backward_integral (t : ℝ≥0) (x y : S) [Decidable (x = y)] :
    Q.transProbENN t x y =
      (if x = y then ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) else 0) +
      ∫⁻ u in Set.Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
          ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbENN (t - u.toNNReal) z y) := by
  classical
  have hmeas_sum : ∀ n : ℕ, Measurable (fun u : ℝ ↦
      ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) := by
    intro n
    refine (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.tsum fun z ↦ ?_)
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte]; exact measurable_const
    · simp only [hzx, ↓reduceIte]
      exact measurable_const.mul (Q.measurable_transProbStep_sub_real n t z y)
  have hmono_int : Monotone (fun n (u : ℝ) ↦
      ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) := by
    intro m n hmn u
    dsimp only
    gcongr with z
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte]
      gcongr
      exact Q.transProbStep_mono _ z y hmn
  have hiSup_term : ∀ u : ℝ,
      (⨆ n : ℕ, ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) =
      ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbENN (t - u.toNNReal) z y) := by
    intro u
    rw [← ENNReal.mul_iSup]
    congr 1
    have hmon_z : ∀ z : S, Monotone (fun n ↦ @ite _ (z = x) (Classical.propDecidable _) 0
        (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) := by
      intro z m n hmn
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]
        gcongr
        exact Q.transProbStep_mono _ z y hmn
    have hswap : (⨆ n : ℕ, ⨆ s : Finset S, ∑ z ∈ s, @ite _ (z = x) (Classical.propDecidable _) 0
        (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) =
        ⨆ s : Finset S, ⨆ n : ℕ, ∑ z ∈ s, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) := iSup_comm
    calc ⨆ n : ℕ, ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)
        = ⨆ n : ℕ, ⨆ s : Finset S, ∑ z ∈ s, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) := by
          refine iSup_congr fun n ↦ tsum_eq_iSup_sum
      _ = ⨆ s : Finset S, ⨆ n : ℕ, ∑ z ∈ s, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) := hswap
      _ = ⨆ s : Finset S, ∑ z ∈ s, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbENN (t - u.toNNReal) z y) := by
          refine iSup_congr fun s ↦ ?_
          rw [finset_sum_iSup_ennreal s _ (fun z _ ↦ hmon_z z)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hzx : z = x
          · simp [hzx]
          · simp only [hzx, ↓reduceIte, ← ENNReal.mul_iSup, Q.transProbENN_eq_iSup_transProbStep]
      _ = ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
            (ENNReal.ofReal (Q x z) * Q.transProbENN (t - u.toNNReal) z y) :=
          tsum_eq_iSup_sum.symm
  have hshift_sup :
      Q.transProbENN t x y = ⨆ n : ℕ, Q.transProbStep (n + 1) t x y := by
    rw [Q.transProbENN_eq_iSup_transProbStep]
    refine le_antisymm
      (iSup_le fun n ↦ le_iSup_of_le n (Q.transProbStep_mono t x y (Nat.le_succ n)))
      (iSup_le fun n ↦ le_iSup (fun m ↦ Q.transProbStep m t x y) (n + 1))
  rw [hshift_sup]
  simp_rw [transProbStep_succ]
  rw [← ENNReal.add_iSup, ← lintegral_iSup hmeas_sum hmono_int]
  simp_rw [hiSup_term]

/-- Backward minimality: any `P : ℝ≥0 → S → S → ℝ≥0∞` satisfying the backward Volterra integral
inequality dominates `Q.transProbENN`. -/
theorem transProbENN_minimal_backward (P : ℝ≥0 → S → S → ℝ≥0∞)
    (hP : ∀ (t : ℝ≥0) (x y : S),
      @ite _ (x = y) (Classical.propDecidable _)
          (ENNReal.ofReal (Real.exp (-Q.totalRate x * t))) 0 +
        ∫⁻ u in Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
            ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
              (ENNReal.ofReal (Q x z) * P (t - u.toNNReal) z y) ≤ P t x y) :
    ∀ t x y, Q.transProbENN t x y ≤ P t x y := by
  classical
  have hstep : ∀ n t x y, Q.transProbStep n t x y ≤ P t x y := by
    intro n
    induction n with
    | zero =>
        intro t x y
        rw [transProbStep_zero]
        exact le_trans le_self_add (hP t x y)
    | succ n ih =>
        intro t x y
        rw [transProbStep_succ]
        refine le_trans ?_ (hP t x y)
        refine add_le_add le_rfl (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u _ ↦ ?_))
        gcongr with z
        by_cases hzx : z = x
        · simp [hzx]
        · simp only [hzx, ↓reduceIte]
          gcongr
          exact ih _ _ _
  intro t x y
  rw [Q.transProbENN_eq_iSup_transProbStep]
  exact iSup_le fun n ↦ hstep n t x y

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Each backward step iterate `t ↦ Q.transProbStep n t x y` is measurable on `ℝ≥0`. -/
lemma measurable_transProbStep (n : ℕ) (x y : S) :
    Measurable (fun t : ℝ≥0 ↦ Q.transProbStep n t x y) := by
  have heq : (fun t : ℝ≥0 ↦ Q.transProbStep n t x y) =
      (fun r : ℝ ↦ Q.transProbStep n r.toNNReal x y) ∘ (fun t : ℝ≥0 ↦ (t : ℝ)) := by
    funext t
    exact congrArg (fun u ↦ Q.transProbStep n u x y) (Real.toNNReal_coe (r := t)).symm
  rw [heq]
  exact (Q.measurable_transProbStep_sub n x y).comp NNReal.continuous_coe.measurable

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Each backward step iterate `r ↦ Q.transProbStep n r.toNNReal x y` is measurable on `ℝ`. -/
lemma measurable_transProbStep_real (n : ℕ) (x y : S) :
    Measurable (fun r : ℝ ↦ Q.transProbStep n r.toNNReal x y) :=
  Q.measurable_transProbStep_sub n x y

/-- The extended transition probability `t ↦ Q.transProbENN t x y` is measurable on `ℝ≥0`. -/
lemma measurable_transProbENN (x y : S) :
    Measurable (fun t : ℝ≥0 ↦ Q.transProbENN t x y) := by
  simp_rw [Q.transProbENN_eq_iSup_transProbStep]
  exact Measurable.iSup fun n ↦ Q.measurable_transProbStep n x y

/-- The real-time extended transition probability `r ↦ Q.transProbENN r.toNNReal x y` is
measurable on `ℝ`. -/
lemma measurable_transProbENN_real (x y : S) :
    Measurable (fun r : ℝ ↦ Q.transProbENN r.toNNReal x y) := by
  simp_rw [Q.transProbENN_eq_iSup_transProbStep]
  exact Measurable.iSup fun n ↦ Q.measurable_transProbStep_sub n x y

/-- The shifted extended transition probability `u ↦ Q.transProbENN (t - u.toNNReal) x y` is
measurable on `ℝ`. -/
lemma measurable_transProbENN_sub_real (t : ℝ≥0) (x y : S) :
    Measurable (fun u : ℝ ↦ Q.transProbENN (t - u.toNNReal) x y) := by
  simp_rw [Q.transProbENN_eq_iSup_transProbStep]
  exact Measurable.iSup fun n ↦ Q.measurable_transProbStep_sub_real n t x y

/-- The real transition probability `t ↦ Q.transProb t x y` is measurable on `ℝ≥0`. -/
lemma measurable_transProb (x y : S) :
    Measurable (fun t : ℝ≥0 ↦ Q.transProb t x y) :=
  (Q.measurable_transProbENN x y).ennreal_toReal

/-- The real-time transition probability `r ↦ Q.transProb r.toNNReal x y` is measurable on `ℝ`. -/
lemma measurable_transProb_real (x y : S) :
    Measurable (fun r : ℝ ↦ Q.transProb r.toNNReal x y) :=
  (Q.measurable_transProbENN_real x y).ennreal_toReal

/-- The shifted transition probability `u ↦ Q.transProb (t - u.toNNReal) x y` is measurable on
`ℝ`. -/
lemma measurable_transProb_sub_real (t : ℝ≥0) (x y : S) :
    Measurable (fun u : ℝ ↦ Q.transProb (t - u.toNNReal) x y) :=
  (Q.measurable_transProbENN_sub_real t x y).ennreal_toReal

end MinimalBackward

end QMatrix

end ProbabilityTheory

