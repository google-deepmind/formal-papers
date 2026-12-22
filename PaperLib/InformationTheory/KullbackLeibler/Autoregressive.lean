module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sequential Autoregressive Laws and Divergence Chain Rules

Causal finite-horizon autoregressive probability laws on finite alphabets `α`, their joint
sequence probability mass functions `AutoregressiveLaw.seqPMF`, prefix marginal masses
`AutoregressiveLaw.prefixMass`, product and memoryless specializations (`AutoregressiveLaw.pi`,
`AutoregressiveLaw.const`), sequential disintegration `AutoregressiveLaw.ofPMF` of arbitrary
joint sequence laws, exact Kullback–Leibler divergence and Shannon entropy chain rules, and
two-step binary parity Markov witnesses on `Bool`. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.InformationTheory.prefixTake`: prefix `(x 0, ..., x (t.1 - 1))` of length `t.1`.
* `PaperLib.InformationTheory.AutoregressiveLaw`: causal finite-horizon transition kernel family.
* `PaperLib.InformationTheory.AutoregressiveLaw.init`: length-`n` prefix truncation.
* `PaperLib.InformationTheory.AutoregressiveLaw.seqPMF`: joint sequence `PMF` on `Fin n → α`.
* `PaperLib.InformationTheory.AutoregressiveLaw.prefixMass`: prefix marginal mass of `w`.
* `PaperLib.InformationTheory.AutoregressiveLaw.pi`,
  `PaperLib.InformationTheory.AutoregressiveLaw.const`: independent and stationary memoryless laws.
* `PaperLib.InformationTheory.AutoregressiveLaw.ofPMF`: canonical sequential disintegration of a
  joint sequence `PMF`.
* `PaperLib.InformationTheory.uniformBoolLaw`, `PaperLib.InformationTheory.parityBoolLaw`: binary
  uniform and two-step parity Markov laws.

## Main results

* `PaperLib.InformationTheory.AutoregressiveLaw.sum_seqPMF_filter_prefixTake_eq`: fiber sum of
  `P.seqPMF` over a fixed prefix recovers `P.prefixMass`.
* `PaperLib.InformationTheory.AutoregressiveLaw.sum_prefixMass_eq_one`: prefix marginals sum to
  `1` at every step.
* `PaperLib.InformationTheory.AutoregressiveLaw.seqPMF_ofPMF`,
  `PaperLib.InformationTheory.AutoregressiveLaw.ofPMF_seqPMF_step_eq`: reconstruction and
  uniqueness of sequential disintegration on positive-mass prefixes.
* `PaperLib.InformationTheory.pmfShannonEntropyReal_seqPMF_eq_sum`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_seqPMF_le_mul_log_card`: Shannon entropy
  chain rule and cardinality bound.
* `PaperLib.InformationTheory.klDiv_seqPMF_eq_sum`,
  `PaperLib.InformationTheory.klDiv_seqPMF_le_sum_of_forall`,
  `PaperLib.InformationTheory.klDiv_seqPMF_ne_top_of_forall`,
  `PaperLib.InformationTheory.toReal_klDiv_seqPMF_eq_sum`,
  `PaperLib.InformationTheory.toReal_klDiv_seqPMF_eq_sum_of_forall`,
  `PaperLib.InformationTheory.klDiv_seqPMF_pi`,
  `PaperLib.InformationTheory.klDiv_seqPMF_const`: Kullback–Leibler divergence chain rules,
  uniform step-budget bound, and tensorization.
* `PaperLib.InformationTheory.klDiv_parityBoolLaw_uniformBoolLaw`,
  `PaperLib.InformationTheory.toReal_klDiv_parityBoolLaw_uniformBoolLaw`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_parityBoolLaw`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_uniformBoolLaw`,
  `PaperLib.InformationTheory.mix_parityBoolLaw_eq_uniformBoolLaw`: exact binary parity Markov
  divergence, entropy, and equal-weight mixture evaluations.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, Theorems 2.5.1 and 2.5.3, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Xiaoyu Li, Zheng Gao, Xiaoyan Feng, Jiaojiao Jiang, Yulei Sui, et al., *Watermark Forensics
  for Generative Models: An Information-Theoretic Perspective*, arXiv:2607.13003 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset _root_.InformationTheory

namespace PaperLib.InformationTheory

section PrefixAndLaw

/-- The prefix `(x 0, ..., x (t.1 - 1))` of length `t.1` extracted from `x : Fin n → α`. -/
@[expose]
def prefixTake {α : Type*} {n : ℕ} (t : Fin n) (x : Fin n → α) : Fin t.val → α :=
  fun i ↦ x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩

/-- Definitional unfolding of `prefixTake`. -/
theorem prefixTake_def {α : Type*} {n : ℕ} (t : Fin n) (x : Fin n → α) :
    prefixTake t x = fun i ↦ x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ := rfl

/-- Pointwise evaluation of `prefixTake t x` at index `i : Fin t.1`. -/
@[simp, grind =]
theorem prefixTake_apply {α : Type*} {n : ℕ} (t : Fin n) (x : Fin n → α) (i : Fin t.val) :
    prefixTake t x i = x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ := rfl

private lemma prefixTake_castSucc {α : Type*} {n : ℕ} (j : Fin n) (x : Fin (n + 1) → α) :
    prefixTake j.castSucc x = prefixTake j (prefixTake (Fin.last n) x) := rfl

private lemma prefixTake_last_snoc {α : Type*} {n : ℕ} (w : Fin n → α) (a : α) :
    prefixTake (Fin.last n) (Fin.snoc w a) = w := by
  ext i; rw [prefixTake_apply]
  exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ α) a w i

private lemma prefixTake_castSucc_snoc {α : Type*} {n : ℕ} (j : Fin n) (w : Fin n → α) (a : α) :
    prefixTake j.castSucc (Fin.snoc w a) = prefixTake j w := by
  rw [prefixTake_castSucc, prefixTake_last_snoc]

private lemma snoc_prefixTake_last {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) :
    Fin.snoc (prefixTake (Fin.last n) x) (x (Fin.last n)) = x :=
  Fin.snoc_init_self x

private lemma snoc_last_const {α : Type*} {n : ℕ} (w : Fin n → α) (a : α) :
    Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) w a (Fin.last n) = a :=
  @Fin.snoc_last n (fun _ : Fin (n + 1) ↦ α) a w

/-- A causal sequential autoregressive law of horizon `n` over an alphabet `α`, specified by
conditional next-symbol transition kernels `step t w : PMF α` for each position `t : Fin n` and
prefix `w : Fin t.1 → α`. -/
@[ext]
structure AutoregressiveLaw (n : ℕ) (α : Type*) where
  /-- Conditional next-symbol probability mass function at step `t` given prefix `w`. -/
  step : (t : Fin n) → (Fin t.val → α) → PMF α

/-- Restriction of a length-`(n + 1)` autoregressive law to its first `n` steps. -/
@[expose]
def AutoregressiveLaw.init {n : ℕ} {α : Type*} (P : AutoregressiveLaw (n + 1) α) :
    AutoregressiveLaw n α where
  step t w := P.step t.castSucc w

/-- Definitional unfolding of `AutoregressiveLaw.init`. -/
theorem AutoregressiveLaw.init_def {n : ℕ} {α : Type*} (P : AutoregressiveLaw (n + 1) α) :
    P.init = ⟨fun t w ↦ P.step t.castSucc w⟩ := rfl

/-- Pointwise evaluation of `P.init.step` at step `t` and prefix `w`. -/
@[simp, grind =]
theorem AutoregressiveLaw.init_step {n : ℕ} {α : Type*} (P : AutoregressiveLaw (n + 1) α)
    (t : Fin n) (w : Fin t.val → α) :
    P.init.step t w = P.step t.castSucc w := rfl

end PrefixAndLaw

section SequentialPMF

private lemma prod_step_snoc {n : ℕ} {α : Type*} (P : AutoregressiveLaw (n + 1) α)
    (w : Fin n → α) (a : α) :
    (∏ t : Fin (n + 1),
      P.step t (prefixTake t (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) w a))
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ α) w a t)) =
      (∏ j : Fin n, P.init.step j (prefixTake j w) (w j)) * P.step (Fin.last n) w a := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [prefixTake_castSucc_snoc, AutoregressiveLaw.init_step]
    exact congrArg (P.init.step j (prefixTake j w))
      (Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ α) a w j)
  · rw [prefixTake_last_snoc, snoc_last_const]

private lemma sum_prod_step_eq_one {α : Type*} [Fintype α] :
    ∀ (m : ℕ) (Q : AutoregressiveLaw m α),
      (∑ x : Fin m → α, ∏ t : Fin m, Q.step t (prefixTake t x) (x t)) = 1
  | 0, _ => by
    rw [Finset.univ_unique, Finset.sum_singleton]; exact Fin.prod_univ_zero _
  | m + 1, Q => by
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (a : α) (w : Fin m → α),
        (∏ t : Fin (m + 1), Q.step t (prefixTake t (e (a, w))) (e (a, w) t)) =
          (∏ j : Fin m, Q.init.step j (prefixTake j w) (w j)) *
            Q.step (Fin.last m) w a := fun a w ↦ prod_step_snoc Q w a
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hstep : ∀ w : Fin m → α, (∑ a : α, Q.step (Fin.last m) w a) = 1 := fun w ↦
      (tsum_fintype _).symm.trans (Q.step (Fin.last m) w).tsum_coe
    simp_rw [hstep, mul_one]
    exact sum_prod_step_eq_one m Q.init

/-- The joint sequence probability mass function on `Fin n → α` induced by `P`. -/
@[expose]
noncomputable def AutoregressiveLaw.seqPMF {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw n α) : PMF (Fin n → α) :=
  ⟨fun x ↦ ∏ t : Fin n, P.step t (prefixTake t x) (x t),
    by exact CompleteLattice.summable.hasSum_iff.2 <|
      (tsum_fintype _).trans (sum_prod_step_eq_one n P)⟩

/-- Definitional unfolding of `AutoregressiveLaw.seqPMF`. -/
theorem AutoregressiveLaw.seqPMF_def {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw n α) :
    (P.seqPMF : (Fin n → α) → ℝ≥0∞) =
      fun x ↦ ∏ t : Fin n, P.step t (prefixTake t x) (x t) := rfl

/-- Pointwise evaluation of `P.seqPMF` at `x : Fin n → α`. -/
@[simp, grind =]
theorem AutoregressiveLaw.seqPMF_apply {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw n α) (x : Fin n → α) :
    P.seqPMF x = ∏ t : Fin n, P.step t (prefixTake t x) (x t) := rfl

private lemma seqPMF_snoc {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw (n + 1) α) (w : Fin n → α) (a : α) :
    P.seqPMF (Fin.snoc w a) = P.init.seqPMF w * P.step (Fin.last n) w a := by
  rw [AutoregressiveLaw.seqPMF_apply, AutoregressiveLaw.seqPMF_apply]
  exact prod_step_snoc P w a

/-- Marginal prefix probability mass of `w : Fin t.1 → α` under `P : AutoregressiveLaw n α`. -/
@[expose]
noncomputable def AutoregressiveLaw.prefixMass {n : ℕ} {α : Type*} (P : AutoregressiveLaw n α)
    (t : Fin n) (w : Fin t.val → α) : ℝ≥0∞ :=
  ∏ j : Fin t.val, P.step ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ (prefixTake j w) (w j)

/-- Definitional unfolding of `AutoregressiveLaw.prefixMass`. -/
theorem AutoregressiveLaw.prefixMass_def {n : ℕ} {α : Type*} (P : AutoregressiveLaw n α)
    (t : Fin n) (w : Fin t.val → α) :
    P.prefixMass t w =
      ∏ j : Fin t.val, P.step ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ (prefixTake j w) (w j) := rfl

/-- At step `0`, the empty prefix has probability mass `1`. -/
@[simp, grind =]
theorem AutoregressiveLaw.prefixMass_zero {n : ℕ} {α : Type*}
    (P : AutoregressiveLaw (n + 1) α) (w : Fin (0 : Fin (n + 1)).val → α) :
    P.prefixMass 0 w = 1 := by
  rw [prefixMass_def]; exact Finset.prod_empty

/-- Step-by-step recurrence for `prefixMass` at successor index `t.succ`. -/
theorem AutoregressiveLaw.prefixMass_succ {n : ℕ} {α : Type*}
    (P : AutoregressiveLaw (n + 1) α) (t : Fin n) (w : Fin (t.val + 1) → α) :
    P.prefixMass t.succ w =
      P.prefixMass t.castSucc (Fin.init w) *
        P.step t.castSucc (Fin.init w) (w (Fin.last t.val)) :=
  Fin.prod_univ_castSucc _

private lemma prefixMass_castSucc {n : ℕ} {α : Type*}
    (P : AutoregressiveLaw (n + 1) α) (t : Fin n) (w : Fin t.val → α) :
    P.prefixMass t.castSucc w = P.init.prefixMass t w := rfl

private lemma prefixMass_last {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw (n + 1) α) (w : Fin n → α) :
    P.prefixMass (Fin.last n) w = P.init.seqPMF w := rfl

private lemma prefixMass_le_one {n : ℕ} {α : Type*}
    (P : AutoregressiveLaw n α) (t : Fin n) (w : Fin t.val → α) :
    P.prefixMass t w ≤ 1 := by
  rw [AutoregressiveLaw.prefixMass_def]
  exact Finset.prod_le_one fun j _ ↦ PMF.coe_le_one _ _

private lemma prefixMass_ne_top {n : ℕ} {α : Type*}
    (P : AutoregressiveLaw n α) (t : Fin n) (w : Fin t.val → α) :
    P.prefixMass t w ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prefixMass_le_one P t w)

/-- Summing `P.seqPMF x` over all sequences `x` extending `w : Fin t.1 → α` recovers
`P.prefixMass t w`. -/
theorem AutoregressiveLaw.sum_seqPMF_filter_prefixTake_eq {n : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (P : AutoregressiveLaw n α) (t : Fin n) (w : Fin t.val → α) :
    (∑ x : Fin n → α with prefixTake t x = w, P.seqPMF x) = P.prefixMass t w := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    refine Fin.lastCases (motive := fun t : Fin (n + 1) ↦ ∀ w : Fin t.val → α,
      (∑ x : Fin (n + 1) → α with prefixTake t x = w, P.seqPMF x) = P.prefixMass t w)
      ?_ ?_ t w
    · intro w
      have hfilt : (Finset.univ.filter fun x : Fin (n + 1) → α ↦
          prefixTake (Fin.last n) x = w) =
          Finset.image (fun a : α ↦ Fin.snoc w a) Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hx ↦ ⟨x (Fin.last n), ?_⟩, fun ⟨a, ha⟩ ↦ ha ▸ prefixTake_last_snoc w a⟩
        rw [← hx]; exact snoc_prefixTake_last x
      rw [hfilt, Finset.sum_image fun a₁ _ a₂ _ h ↦ by
        have hlast := congrArg (fun f : Fin (n + 1) → α ↦ f (Fin.last n)) h
        rwa [snoc_last_const, snoc_last_const] at hlast]
      simp_rw [seqPMF_snoc, ← Finset.mul_sum]
      have hstep : (∑ a : α, P.step (Fin.last n) w a) = 1 :=
        (tsum_fintype _).symm.trans (P.step (Fin.last n) w).tsum_coe
      rw [hstep, mul_one, prefixMass_last]
    · intro j w
      have hsum : (∑ x : Fin (n + 1) → α with prefixTake j.castSucc x = w, P.seqPMF x) =
          ∑ p ∈ (Finset.univ.filter fun u : Fin n → α ↦ prefixTake j u = w) ×ˢ
            (Finset.univ : Finset α), P.seqPMF (Fin.snoc p.1 p.2) := by
        refine Finset.sum_nbij' (fun x ↦ (prefixTake (Fin.last n) x, x (Fin.last n)))
          (fun p ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
            at hx ⊢
          rw [← prefixTake_castSucc, hx]
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            at hp ⊢
          rw [prefixTake_castSucc_snoc, hp]
        · exact fun x _ ↦ snoc_prefixTake_last x
        · exact fun p _ ↦ Prod.ext (prefixTake_last_snoc p.1 p.2) (snoc_last_const p.1 p.2)
        · intro x _; rw [snoc_prefixTake_last]
      rw [hsum, Finset.sum_product]
      simp_rw [seqPMF_snoc, ← Finset.mul_sum]
      have hstep : ∀ u : Fin n → α, (∑ a : α, P.step (Fin.last n) u a) = 1 :=
        fun u ↦ (tsum_fintype _).symm.trans (P.step (Fin.last n) u).tsum_coe
      simp_rw [hstep, mul_one, prefixMass_castSucc]
      exact ih P.init j w

/-- For every step `t : Fin n`, the prefix marginal masses `P.prefixMass t w` sum to `1`. -/
theorem AutoregressiveLaw.sum_prefixMass_eq_one {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw n α) (t : Fin n) :
    (∑ w : Fin t.val → α, P.prefixMass t w) = 1 := by
  classical
  simp_rw [← P.sum_seqPMF_filter_prefixTake_eq t]
  rw [Finset.sum_fiberwise (Finset.univ : Finset (Fin n → α)) (prefixTake t) P.seqPMF]
  exact (tsum_fintype _).symm.trans P.seqPMF.tsum_coe

/-- Independent (non-stationary) product autoregressive law with step marginals `p t`. -/
@[expose]
def AutoregressiveLaw.pi {n : ℕ} {α : Type*} (p : Fin n → PMF α) : AutoregressiveLaw n α where
  step t _ := p t

/-- Stationary memoryless autoregressive law with constant step marginal `p`. -/
@[expose]
def AutoregressiveLaw.const {n : ℕ} {α : Type*} (p : PMF α) : AutoregressiveLaw n α where
  step _ _ := p

/-- Step kernel evaluation for `AutoregressiveLaw.pi`. -/
@[simp, grind =]
theorem AutoregressiveLaw.pi_step {n : ℕ} {α : Type*} (p : Fin n → PMF α)
    (t : Fin n) (w : Fin t.val → α) :
    (AutoregressiveLaw.pi p).step t w = p t := rfl

/-- Step kernel evaluation for `AutoregressiveLaw.const`. -/
@[simp, grind =]
theorem AutoregressiveLaw.const_step {n : ℕ} {α : Type*} (p : PMF α)
    (t : Fin n) (w : Fin t.val → α) :
    (AutoregressiveLaw.const p).step t w = p := rfl

/-- The sequence law of `AutoregressiveLaw.pi p` is the independent product `PMF.pi p`. -/
@[simp]
theorem AutoregressiveLaw.seqPMF_pi {n : ℕ} {α : Type*} [Fintype α] (p : Fin n → PMF α) :
    (AutoregressiveLaw.pi p).seqPMF = PMF.pi p := by ext x; simp

/-- The sequence law of `AutoregressiveLaw.const p` is the product `PMF.pi (fun _ ↦ p)`. -/
@[simp]
theorem AutoregressiveLaw.seqPMF_const {n : ℕ} {α : Type*} [Fintype α] (p : PMF α) :
    (AutoregressiveLaw.const p).seqPMF = PMF.pi (fun _ : Fin n ↦ p) := by ext x; simp

private lemma sum_outerMeasure_prefixTake_and {n : ℕ} {α : Type*} [Fintype α]
    (μ : PMF (Fin n → α)) (t : Fin n) (w : Fin t.val → α) :
    (∑ a : α, μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w ∧ y t = a}) =
      μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w} := by
  classical
  simp_rw [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : prefixTake t x = w <;> simp [Set.indicator, hx]

private lemma outerMeasure_prefixTake_ne_top {n : ℕ} {α : Type*}
    (μ : PMF (Fin n → α)) (t : Fin n) (w : Fin t.val → α) :
    μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w} ≠ ∞ := by
  have hle : μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w} ≤
      μ.toOuterMeasure Set.univ := OuterMeasure.mono _ (Set.subset_univ _)
  have huniv : μ.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]; simp [μ.tsum_coe]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq huniv)

/-- Sequential disintegration of any joint probability mass function `μ : PMF (Fin n → α)` into
causal conditional transition kernels, defaulting to `PMF.uniformFintype α` on zero-mass
prefixes. -/
@[expose]
noncomputable def AutoregressiveLaw.ofPMF {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF (Fin n → α)) : AutoregressiveLaw n α where
  step t w :=
    if h : μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w} = 0 then
      PMF.uniformFintype α
    else
      PMF.ofFintype
        (fun a : α ↦
          μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w ∧ y t = a} *
            (μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w})⁻¹)
        (by
          rw [← Finset.sum_mul, sum_outerMeasure_prefixTake_and]
          exact ENNReal.mul_inv_cancel h (outerMeasure_prefixTake_ne_top μ t w))

/-- Definitional unfolding of `AutoregressiveLaw.ofPMF`. -/
theorem AutoregressiveLaw.ofPMF_def {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF (Fin n → α)) :
    AutoregressiveLaw.ofPMF μ =
      ⟨fun t w ↦
        if h : μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w} = 0 then
          PMF.uniformFintype α
        else
          PMF.ofFintype
            (fun a : α ↦
              μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w ∧ y t = a} *
                (μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w})⁻¹)
            (by
              rw [← Finset.sum_mul, sum_outerMeasure_prefixTake_and]
              exact ENNReal.mul_inv_cancel h (outerMeasure_prefixTake_ne_top μ t w))⟩ :=
  rfl

private lemma mul_ofPMF_step {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF (Fin n → α)) (t : Fin n) (w : Fin t.val → α) (a : α) :
    μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w} *
        (AutoregressiveLaw.ofPMF μ).step t w a =
      μ.toOuterMeasure {y : Fin n → α | prefixTake t y = w ∧ y t = a} := by
  classical
  rw [AutoregressiveLaw.ofPMF_def]; dsimp only
  split_ifs with h
  · rw [h, zero_mul, eq_comm, ← nonpos_iff_eq_zero, ← h]
    exact OuterMeasure.mono _ fun _ hy ↦ hy.1
  · rw [PMF.ofFintype_apply, mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel h (outerMeasure_prefixTake_ne_top μ t w), mul_one]

private lemma outerMeasure_prefixTake_init {n : ℕ} {α : Type*}
    (μ : PMF (Fin (n + 1) → α)) (t : Fin n) (w : Fin t.val → α) :
    (μ.map (prefixTake (Fin.last n))).toOuterMeasure {y : Fin n → α | prefixTake t y = w} =
      μ.toOuterMeasure {y : Fin (n + 1) → α | prefixTake t.castSucc y = w} := by
  rw [PMF.toOuterMeasure_map_apply]; congr 1

private lemma outerMeasure_prefixTake_and_init {n : ℕ} {α : Type*}
    (μ : PMF (Fin (n + 1) → α)) (t : Fin n) (w : Fin t.val → α) (a : α) :
    (μ.map (prefixTake (Fin.last n))).toOuterMeasure
        {y : Fin n → α | prefixTake t y = w ∧ y t = a} =
      μ.toOuterMeasure
        {y : Fin (n + 1) → α | prefixTake t.castSucc y = w ∧ y t.castSucc = a} := by
  rw [PMF.toOuterMeasure_map_apply]; congr 1

private lemma ofPMF_init {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF (Fin (n + 1) → α)) :
    (AutoregressiveLaw.ofPMF μ).init =
      AutoregressiveLaw.ofPMF (μ.map (prefixTake (Fin.last n))) := by
  ext t w a
  rw [AutoregressiveLaw.init_step, AutoregressiveLaw.ofPMF_def, AutoregressiveLaw.ofPMF_def]
  dsimp only
  have h1 := outerMeasure_prefixTake_init μ t w
  have h2 := outerMeasure_prefixTake_and_init μ t w a
  split_ifs
  · rfl
  · exact absurd (h1.trans ‹_›) ‹_›
  · exact absurd (h1.symm.trans ‹_›) ‹_›
  · simp only [PMF.ofFintype_apply]; exact congrArg₂ (· * ·⁻¹) h2.symm h1.symm

private lemma set_prefixTake_last_and_eq_singleton {n : ℕ} {α : Type*}
    (w : Fin n → α) (a : α) :
    {y : Fin (n + 1) → α | prefixTake (Fin.last n) y = w ∧ y (Fin.last n) = a} =
      {Fin.snoc w a} := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyw, hya⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨prefixTake_last_snoc w a, snoc_last_const w a⟩⟩
  rw [← hyw, ← hya]; exact (snoc_prefixTake_last y).symm

/-- Reconstructing the joint sequence `PMF` from `AutoregressiveLaw.ofPMF μ` recovers `μ`. -/
theorem AutoregressiveLaw.seqPMF_ofPMF :
    ∀ {n : ℕ} {α : Type*} [Fintype α] [Nonempty α] (μ : PMF (Fin n → α)),
      (AutoregressiveLaw.ofPMF μ).seqPMF = μ
  | 0, α, _, _, μ => by
    ext x; obtain rfl : x = default := Unique.eq_default x
    have h1 : μ default = 1 := by
      have hsum := (tsum_fintype (fun y : Fin 0 → α ↦ μ y)).symm.trans μ.tsum_coe
      rwa [Finset.univ_unique, Finset.sum_singleton] at hsum
    rw [seqPMF_apply, Fin.prod_univ_zero, h1]
  | n + 1, α, _, _, μ => by
    classical
    ext x; rw [← snoc_prefixTake_last x, seqPMF_snoc, ofPMF_init,
      seqPMF_ofPMF (μ.map (prefixTake (Fin.last n)))]
    have hmap : (PMF.map (prefixTake (Fin.last n)) μ) (prefixTake (Fin.last n) x) =
        μ.toOuterMeasure
          {y : Fin (n + 1) → α | prefixTake (Fin.last n) y = prefixTake (Fin.last n) x} := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]; refine tsum_congr fun y ↦ ?_
      split_ifs with hy <;> [simp [Set.indicator, hy.symm]; simp [Set.indicator, Ne.symm hy]]
    rw [hmap, mul_ofPMF_step, PMF.toOuterMeasure_apply, set_prefixTake_last_and_eq_singleton,
      tsum_eq_single (Fin.snoc (prefixTake (Fin.last n) x) (x (Fin.last n)))]
    · simp
    · intro y hy; simp [Set.indicator, hy]

private lemma map_prefixTake_last_seqPMF {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw (n + 1) α) :
    P.seqPMF.map (prefixTake (Fin.last n)) = P.init.seqPMF := by
  classical
  ext w; rw [PMF.map_apply, tsum_fintype, ← prefixMass_last,
    ← P.sum_seqPMF_filter_prefixTake_eq (Fin.last n) w, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : prefixTake (Fin.last n) x = w <;> [simp [hx]; simp [hx, Ne.symm hx]]

/-- Canonical sequential disintegration `AutoregressiveLaw.ofPMF P.seqPMF` agrees with
`P.step t w` at every step `t` and prefix `w` of nonzero mass `P.prefixMass t w ≠ 0`. -/
theorem AutoregressiveLaw.ofPMF_seqPMF_step_eq :
    ∀ {n : ℕ} {α : Type*} [Fintype α] [Nonempty α] (P : AutoregressiveLaw n α)
      (t : Fin n) (w : Fin t.val → α),
      P.prefixMass t w ≠ 0 → (AutoregressiveLaw.ofPMF P.seqPMF).step t w = P.step t w
  | 0, _, _, _, _, t, _, _ => Fin.elim0 t
  | n + 1, α, _, _, P, t, w, hw => by
    classical
    refine Fin.lastCases (motive := fun t : Fin (n + 1) ↦ ∀ w : Fin t.val → α,
      P.prefixMass t w ≠ 0 → (AutoregressiveLaw.ofPMF P.seqPMF).step t w = P.step t w)
      ?_ ?_ t w hw
    · intro u hu; ext a
      have hout : P.seqPMF.toOuterMeasure {y : Fin (n + 1) → α | prefixTake (Fin.last n) y = u} =
          P.prefixMass (Fin.last n) u := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ← P.sum_seqPMF_filter_prefixTake_eq (Fin.last n) u, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : prefixTake (Fin.last n) x = u <;> simp [Set.indicator, hx]
      have hand : P.seqPMF.toOuterMeasure
          {y : Fin (n + 1) → α | prefixTake (Fin.last n) y = u ∧ y (Fin.last n) = a} =
          P.prefixMass (Fin.last n) u * P.step (Fin.last n) u a := by
        rw [set_prefixTake_last_and_eq_singleton, PMF.toOuterMeasure_apply,
          tsum_eq_single (Fin.snoc u a) (fun y hy ↦ by simp [Set.indicator, hy]),
          Set.indicator_of_mem (Set.mem_singleton _), seqPMF_snoc, prefixMass_last]
      have hmul := mul_ofPMF_step P.seqPMF (Fin.last n) u a
      rw [hout, hand] at hmul
      exact (ENNReal.mul_right_inj hu (prefixMass_ne_top P (Fin.last n) u)).1 hmul
    · intro j u hu
      rw [← init_step, ofPMF_init, map_prefixTake_last_seqPMF,
        ofPMF_seqPMF_step_eq P.init j u (by rwa [← prefixMass_castSucc]), init_step]

end SequentialPMF

section ChainRules

/-- **Shannon entropy chain rule** for autoregressive laws: the joint Shannon entropy equals the
sum over steps `t : Fin n` of the prefix-averaged conditional step entropies. -/
theorem pmfShannonEntropyReal_seqPMF_eq_sum :
    ∀ {n : ℕ} {α : Type*} [Fintype α] (P : AutoregressiveLaw n α),
      pmfShannonEntropyReal P.seqPMF =
        ∑ t : Fin n, ∑ w : Fin t.val → α,
          (P.prefixMass t w).toReal * pmfShannonEntropyReal (P.step t w)
  | 0, α, _, P => by
    rw [pmfShannonEntropyReal_def, Finset.univ_unique, Finset.sum_singleton,
      AutoregressiveLaw.seqPMF_apply, Fin.prod_univ_zero, ENNReal.toReal_one, Real.negMulLog_one,
      Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, α, _, P => by
    let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
      Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α)
    rw [pmfShannonEntropyReal_def, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have he_apply : ∀ (a : α) (w : Fin n → α), e (a, w) = Fin.snoc w a := fun _ _ ↦ rfl
    have hterm : ∀ (w : Fin n → α) (a : α),
        Real.negMulLog (P.seqPMF (e (a, w))).toReal =
          (P.init.seqPMF w).toReal * Real.negMulLog (P.step (Fin.last n) w a).toReal +
            (P.step (Fin.last n) w a).toReal * Real.negMulLog (P.init.seqPMF w).toReal :=
      fun w a ↦ by
        rw [he_apply, seqPMF_snoc, ENNReal.toReal_mul, Real.negMulLog_mul, add_comm]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
    have hinit : (∑ w : Fin n → α, Real.negMulLog (P.init.seqPMF w).toReal) =
        pmfShannonEntropyReal P.init.seqPMF := (pmfShannonEntropyReal_def P.init.seqPMF).symm
    have hlast : (∑ w : Fin n → α, (P.init.seqPMF w).toReal *
        ∑ a : α, Real.negMulLog (P.step (Fin.last n) w a).toReal) =
        ∑ w : Fin n → α, (P.prefixMass (Fin.last n) w).toReal *
          pmfShannonEntropyReal (P.step (Fin.last n) w) :=
      Finset.sum_congr rfl fun w _ ↦ by rw [prefixMass_last, pmfShannonEntropyReal_def]
    rw [hinit, hlast, pmfShannonEntropyReal_seqPMF_eq_sum P.init, Fin.sum_univ_castSucc, add_comm]
    rfl

/-- Cardinality upper bound on the joint Shannon entropy of an autoregressive sequence law:
`pmfShannonEntropyReal P.seqPMF ≤ n * Real.log (Fintype.card α)` (for `n ≥ 1`, `P.step 0`
witnesses `Nonempty α` so `1 ≤ Fintype.card α`, while for `n = 0` both sides vanish). -/
theorem pmfShannonEntropyReal_seqPMF_le_mul_log_card {n : ℕ} {α : Type*} [Fintype α]
    (P : AutoregressiveLaw n α) :
    pmfShannonEntropyReal P.seqPMF ≤ (n : ℝ) * Real.log (Fintype.card α) := by
  rw [pmfShannonEntropyReal_seqPMF_eq_sum]
  calc ∑ t : Fin n, ∑ w : Fin t.val → α,
        (P.prefixMass t w).toReal * pmfShannonEntropyReal (P.step t w)
      ≤ ∑ _t : Fin n, Real.log (Fintype.card α) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        calc ∑ w : Fin t.val → α,
              (P.prefixMass t w).toReal * pmfShannonEntropyReal (P.step t w)
            ≤ ∑ w : Fin t.val → α, (P.prefixMass t w).toReal * Real.log (Fintype.card α) :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                (pmfShannonEntropyReal_le_log_card (P.step t w)) ENNReal.toReal_nonneg
          _ = (∑ w : Fin t.val → α, (P.prefixMass t w).toReal) * Real.log (Fintype.card α) :=
              (Finset.sum_mul _ _ _).symm
          _ = Real.log (Fintype.card α) := by
              rw [← ENNReal.toReal_sum fun w _ ↦ prefixMass_ne_top P t w,
                P.sum_prefixMass_eq_one t, ENNReal.toReal_one, one_mul]
    _ = (n : ℝ) * Real.log (Fintype.card α) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

section KullbackLeibler

private noncomputable def lastStepKernel {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : AutoregressiveLaw (n + 1) α) :
    Kernel (Fin n → α) α :=
  Kernel.ofFunOfCountable fun w ↦ (P.step (Fin.last n) w).toMeasure

private instance instIsMarkovKernelLastStepKernel {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : AutoregressiveLaw (n + 1) α) :
    IsMarkovKernel (lastStepKernel P) :=
  ⟨fun w ↦ PMF.toMeasure.isProbabilityMeasure (P.step (Fin.last n) w)⟩

private noncomputable def snocMeasurableEquiv (n : ℕ) (α : Type*) [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (Fin n → α) × α ≃ᵐ (Fin (n + 1) → α) where
  toEquiv := (Equiv.prodComm (Fin n → α) α).trans (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α))
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma seqPMF_toMeasure_map_snoc_symm {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : AutoregressiveLaw (n + 1) α) :
    P.seqPMF.toMeasure.map (snocMeasurableEquiv n α).symm =
      P.init.seqPMF.toMeasure ⊗ₘ lastStepKernel P := by
  refine Measure.ext_of_singleton fun ⟨w, a⟩ ↦ ?_
  have hpre : (snocMeasurableEquiv n α).symm ⁻¹' ({(w, a)} : Set ((Fin n → α) × α)) =
      {Fin.snoc w a} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [(snocMeasurableEquiv n α).symm_apply_eq]; rfl
  rw [Measure.map_apply (snocMeasurableEquiv n α).symm.measurable (measurableSet_singleton _),
    hpre, P.seqPMF.toMeasure_apply_singleton _ (measurableSet_singleton _), seqPMF_snoc,
    Measure.compProd_apply (measurableSet_singleton (w, a))]
  have hint : (fun u : Fin n → α ↦ lastStepKernel P u (Prod.mk u ⁻¹' {(w, a)})) =
      Set.indicator {w} (fun _ ↦ P.step (Fin.last n) w a) := by
    ext u; by_cases hu : u = w
    · subst hu
      have hset : Prod.mk u ⁻¹' ({(u, a)} : Set ((Fin n → α) × α)) = {a} := by ext b; simp
      rw [Set.indicator_of_mem (Set.mem_singleton u), hset]
      exact PMF.toMeasure_apply_singleton (P.step (Fin.last n) u) a (measurableSet_singleton a)
    · have hset : Prod.mk u ⁻¹' ({(w, a)} : Set ((Fin n → α) × α)) = ∅ := by ext b; simp [hu]
      simp [hu, hset]
  rw [hint, lintegral_indicator_const (measurableSet_singleton w),
    P.init.seqPMF.toMeasure_apply_singleton _ (measurableSet_singleton w), mul_comm]

/-- **Kullback–Leibler divergence chain rule** in `ℝ≥0∞` for autoregressive laws:
`klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure` equals
`∑ t, ∑ w, P.prefixMass t w * klDiv (P.step t w).toMeasure (Q.step t w).toMeasure`. -/
theorem klDiv_seqPMF_eq_sum :
    ∀ {n : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (P Q : AutoregressiveLaw n α),
      klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure =
        ∑ t : Fin n, ∑ w : Fin t.val → α,
          P.prefixMass t w * klDiv (P.step t w).toMeasure (Q.step t w).toMeasure
  | 0, α, _, _, _, P, Q => by
    have heq : P.seqPMF.toMeasure = Q.seqPMF.toMeasure := by
      ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [heq, klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, α, _, _, _, P, Q => by
    let e := snocMeasurableEquiv n α
    rw [← klDiv_map_measurableEquiv P.seqPMF.toMeasure Q.seqPMF.toMeasure e.symm,
      seqPMF_toMeasure_map_snoc_symm P, seqPMF_toMeasure_map_snoc_symm Q,
      TauCeti.klDiv_compProd_eq_add_lintegral, klDiv_seqPMF_eq_sum P.init Q.init]
    have hint : (∫⁻ w, klDiv (lastStepKernel P w) (lastStepKernel Q w) ∂P.init.seqPMF.toMeasure) =
        ∑ w : Fin n → α,
          P.prefixMass (Fin.last n) w *
            klDiv (P.step (Fin.last n) w).toMeasure (Q.step (Fin.last n) w).toMeasure := by
      rw [lintegral_fintype]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [P.init.seqPMF.toMeasure_apply_singleton _ (measurableSet_singleton w), prefixMass_last,
        mul_comm]
      rfl
    rw [hint, Fin.sum_univ_castSucc]; rfl

/-- Uniform per-step Kullback–Leibler divergence bound: if at every step `t` and positive-mass
prefix `w` (`P.prefixMass t w ≠ 0`) the step divergence is bounded by `Δ t`, then the joint
sequence divergence is bounded by `∑ t, Δ t`. -/
theorem klDiv_seqPMF_le_sum_of_forall {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P Q : AutoregressiveLaw n α)
    {Δ : Fin n → ℝ≥0∞}
    (hΔ : ∀ (t : Fin n) (w : Fin t.val → α),
      P.prefixMass t w ≠ 0 →
        klDiv (P.step t w).toMeasure (Q.step t w).toMeasure ≤ Δ t) :
    klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure ≤ ∑ t : Fin n, Δ t := by
  rw [klDiv_seqPMF_eq_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  calc ∑ w : Fin t.val → α,
        P.prefixMass t w * klDiv (P.step t w).toMeasure (Q.step t w).toMeasure
      ≤ ∑ w : Fin t.val → α, P.prefixMass t w * Δ t := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hw : P.prefixMass t w = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left (hΔ t w hw) bot_le
    _ = (∑ w : Fin t.val → α, P.prefixMass t w) * Δ t := (Finset.sum_mul _ _ _).symm
    _ = Δ t := by rw [P.sum_prefixMass_eq_one t, one_mul]

/-- If every conditional step Kullback–Leibler divergence `klDiv (P.step t w) (Q.step t w)` is
finite, then the sequence Kullback–Leibler divergence
`klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure` is finite. -/
theorem klDiv_seqPMF_ne_top_of_forall {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P Q : AutoregressiveLaw n α)
    (hfin : ∀ (t : Fin n) (w : Fin t.val → α),
      klDiv (P.step t w).toMeasure (Q.step t w).toMeasure ≠ ∞) :
    klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure ≠ ∞ := by
  rw [klDiv_seqPMF_eq_sum, ENNReal.sum_ne_top]; intro t _
  rw [ENNReal.sum_ne_top]; intro w _
  exact ENNReal.mul_ne_top (prefixMass_ne_top P t w) (hfin t w)

/-- **Real-valued Kullback–Leibler divergence chain rule** when the sequence divergence is
finite. -/
theorem toReal_klDiv_seqPMF_eq_sum {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P Q : AutoregressiveLaw n α)
    (hfin : klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure ≠ ∞) :
    (klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure).toReal =
      ∑ t : Fin n, ∑ w : Fin t.val → α,
        (P.prefixMass t w).toReal *
          (klDiv (P.step t w).toMeasure (Q.step t w).toMeasure).toReal := by
  rw [klDiv_seqPMF_eq_sum] at hfin ⊢
  have ht_ne : ∀ t ∈ (Finset.univ : Finset (Fin n)),
      (∑ w : Fin t.val → α,
        P.prefixMass t w * klDiv (P.step t w).toMeasure (Q.step t w).toMeasure) ≠ ∞ :=
    fun t _ ↦ ENNReal.sum_ne_top.1 hfin t (Finset.mem_univ t)
  rw [ENNReal.toReal_sum ht_ne]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hw_ne : ∀ w ∈ (Finset.univ : Finset (Fin t.val → α)),
      P.prefixMass t w * klDiv (P.step t w).toMeasure (Q.step t w).toMeasure ≠ ∞ :=
    fun w _ ↦ ENNReal.sum_ne_top.1 (ht_ne t ht) w (Finset.mem_univ w)
  rw [ENNReal.toReal_sum hw_ne]; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- **Real-valued Kullback–Leibler divergence chain rule** when every conditional step divergence
is finite. -/
theorem toReal_klDiv_seqPMF_eq_sum_of_forall {n : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P Q : AutoregressiveLaw n α)
    (hfin : ∀ (t : Fin n) (w : Fin t.val → α),
      klDiv (P.step t w).toMeasure (Q.step t w).toMeasure ≠ ∞) :
    (klDiv P.seqPMF.toMeasure Q.seqPMF.toMeasure).toReal =
      ∑ t : Fin n, ∑ w : Fin t.val → α,
        (P.prefixMass t w).toReal *
          (klDiv (P.step t w).toMeasure (Q.step t w).toMeasure).toReal :=
  toReal_klDiv_seqPMF_eq_sum P Q (klDiv_seqPMF_ne_top_of_forall P Q hfin)

/-- Chain-rule tensorization of Kullback–Leibler divergence for independent product
autoregressive laws `AutoregressiveLaw.pi p` and `AutoregressiveLaw.pi q`. -/
theorem klDiv_seqPMF_pi {n : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : Fin n → PMF α) :
    klDiv (AutoregressiveLaw.pi p).seqPMF.toMeasure (AutoregressiveLaw.pi q).seqPMF.toMeasure =
      ∑ t : Fin n, klDiv (p t).toMeasure (q t).toMeasure := by
  rw [klDiv_seqPMF_eq_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [AutoregressiveLaw.pi_step, ← Finset.sum_mul,
    (AutoregressiveLaw.pi p).sum_prefixMass_eq_one t, one_mul]

/-- Chain-rule tensorization of Kullback–Leibler divergence for stationary memoryless
autoregressive laws `AutoregressiveLaw.const p` and `AutoregressiveLaw.const q`. -/
theorem klDiv_seqPMF_const {n : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    klDiv (AutoregressiveLaw.const (n := n) p).seqPMF.toMeasure
        (AutoregressiveLaw.const (n := n) q).seqPMF.toMeasure =
      (n : ℝ≥0∞) * klDiv p.toMeasure q.toMeasure := by
  rw [show AutoregressiveLaw.const (n := n) p = AutoregressiveLaw.pi (fun _ : Fin n ↦ p) from rfl,
    show AutoregressiveLaw.const (n := n) q = AutoregressiveLaw.pi (fun _ : Fin n ↦ q) from rfl,
    klDiv_seqPMF_pi]
  simp

end KullbackLeibler
end ChainRules

section BoolWitnesses

/-- Stationary memoryless uniform autoregressive law on `Bool` of horizon `n`. -/
@[expose]
noncomputable def uniformBoolLaw (n : ℕ) : AutoregressiveLaw n Bool :=
  AutoregressiveLaw.const (PMF.uniformFintype Bool)

/-- Definitional unfolding of `uniformBoolLaw`. -/
theorem uniformBoolLaw_def (n : ℕ) :
    uniformBoolLaw n = AutoregressiveLaw.const (PMF.uniformFintype Bool) := rfl

/-- Step kernel evaluation for `uniformBoolLaw`. -/
@[simp, grind =]
theorem uniformBoolLaw_step (n : ℕ) (t : Fin n) (w : Fin t.val → Bool) :
    (uniformBoolLaw n).step t w = PMF.uniformFintype Bool := rfl

/-- Two-step binary parity Markov autoregressive law with parity bit `b : Bool`: step `0` is
uniform on `Bool`, and step `1` outputs `xor (w 0) b` deterministically. -/
@[expose]
noncomputable def parityBoolLaw (b : Bool) : AutoregressiveLaw 2 Bool where
  step t w :=
    if h : t.val = 0 then PMF.uniformFintype Bool
    else PMF.pure (xor (w ⟨0, Nat.pos_of_ne_zero h⟩) b)

/-- Definitional unfolding of `parityBoolLaw`. -/
theorem parityBoolLaw_def (b : Bool) :
    parityBoolLaw b =
      ⟨fun t w ↦
        if h : t.val = 0 then PMF.uniformFintype Bool
        else PMF.pure (xor (w ⟨0, Nat.pos_of_ne_zero h⟩) b)⟩ := rfl

/-- Step-`0` kernel evaluation for `parityBoolLaw`. -/
@[simp, grind =]
theorem parityBoolLaw_step_zero (b : Bool) (w : Fin 0 → Bool) :
    (parityBoolLaw b).step 0 w = PMF.uniformFintype Bool := rfl

/-- Step-`1` kernel evaluation for `parityBoolLaw`. -/
@[simp, grind =]
theorem parityBoolLaw_step_one (b : Bool) (w : Fin 1 → Bool) :
    (parityBoolLaw b).step 1 w = PMF.pure (xor (w 0) b) := rfl

private lemma klDiv_pure_uniformBool (b : Bool) :
    klDiv (PMF.pure b).toMeasure (PMF.uniformFintype Bool).toMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hne : ∀ x : Bool, (PMF.uniformFintype Bool).toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
    simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1; rw [Fintype.sum_bool]
  cases b <;>
    simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.pure_apply]

/-- Exact chain-rule Kullback–Leibler divergence of `parityBoolLaw b` against `uniformBoolLaw 2`,
evaluating to `ENNReal.ofReal (Real.log 2)`. -/
theorem klDiv_parityBoolLaw_uniformBoolLaw (b : Bool) :
    klDiv (parityBoolLaw b).seqPMF.toMeasure (uniformBoolLaw 2).seqPMF.toMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [klDiv_seqPMF_eq_sum, Fin.sum_univ_two]
  -- Step 1: Step `0` has identical uniform kernels, so its KL summand vanishes.
  have h0 : (∑ w : Fin (0 : Fin 2).val → Bool,
      (parityBoolLaw b).prefixMass 0 w *
        klDiv ((parityBoolLaw b).step 0 w).toMeasure
          ((uniformBoolLaw 2).step 0 w).toMeasure) = 0 := by simp
  -- Step 2: At step `1`, each 1-bit prefix has mass `1/2` and conditional divergence `log 2`.
  have h1 : (∑ w : Fin (1 : Fin 2).val → Bool,
      (parityBoolLaw b).prefixMass 1 w *
        klDiv ((parityBoolLaw b).step 1 w).toMeasure
          ((uniformBoolLaw 2).step 1 w).toMeasure) = ENNReal.ofReal (Real.log 2) := by
    have hpref : ∀ w : Fin 1 → Bool, (parityBoolLaw b).prefixMass 1 w = (2 : ℝ≥0∞)⁻¹ := fun w ↦ by
      rw [AutoregressiveLaw.prefixMass_def]
      change (∏ j : Fin 1,
        (parityBoolLaw b).step ⟨j.val, Nat.lt_trans j.isLt (1 : Fin 2).isLt⟩
          (prefixTake j w) (w j)) = (2 : ℝ≥0∞)⁻¹
      rw [Fin.prod_univ_one]
      change (parityBoolLaw b).step 0 (prefixTake (0 : Fin 1) w) (w 0) = (2 : ℝ≥0∞)⁻¹
      rw [parityBoolLaw_step_zero, PMF.uniformFintype_apply]; norm_num
    have hstep : ∀ w : Fin 1 → Bool,
        klDiv ((parityBoolLaw b).step 1 w).toMeasure ((uniformBoolLaw 2).step 1 w).toMeasure =
          ENNReal.ofReal (Real.log 2) := fun w ↦ by
      rw [parityBoolLaw_step_one, uniformBoolLaw_step]; exact klDiv_pure_uniformBool (xor (w 0) b)
    have hcard : (∑ _w : Fin 1 → Bool, (2 : ℝ≥0∞)⁻¹) = 1 :=
      (Finset.sum_congr rfl fun w _ ↦ (hpref w).symm).trans
        ((parityBoolLaw b).sum_prefixMass_eq_one 1)
    change (∑ w : Fin 1 → Bool,
      (parityBoolLaw b).prefixMass 1 w *
        klDiv ((parityBoolLaw b).step 1 w).toMeasure
          ((uniformBoolLaw 2).step 1 w).toMeasure) = _
    simp_rw [hpref, hstep, ← Finset.sum_mul, hcard, one_mul]
  change (∑ w : Fin (0 : Fin 2).val → Bool, _) + (∑ w : Fin (1 : Fin 2).val → Bool, _) = _
  rw [h0, h1, zero_add]

/-- Real-valued Kullback–Leibler divergence of `parityBoolLaw b` against `uniformBoolLaw 2`. -/
theorem toReal_klDiv_parityBoolLaw_uniformBoolLaw (b : Bool) :
    (klDiv (parityBoolLaw b).seqPMF.toMeasure (uniformBoolLaw 2).seqPMF.toMeasure).toReal =
      Real.log 2 := by
  rw [klDiv_parityBoolLaw_uniformBoolLaw, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

/-- Exact Shannon entropy of `parityBoolLaw b` via the autoregressive chain rule. -/
theorem pmfShannonEntropyReal_parityBoolLaw (b : Bool) :
    pmfShannonEntropyReal (parityBoolLaw b).seqPMF = Real.log 2 := by
  rw [pmfShannonEntropyReal_seqPMF_eq_sum, Fin.sum_univ_two]
  have h0 : (∑ w : Fin (0 : Fin 2).val → Bool,
      ((parityBoolLaw b).prefixMass 0 w).toReal *
        pmfShannonEntropyReal ((parityBoolLaw b).step 0 w)) = Real.log 2 := by
    let _ : Unique (Fin (0 : Fin 2).val → Bool) := inferInstanceAs (Unique (Fin 0 → Bool))
    rw [Finset.univ_unique, Finset.sum_singleton, AutoregressiveLaw.prefixMass_zero,
      ENNReal.toReal_one, one_mul, parityBoolLaw_step_zero,
      (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
    simp
  have h1 : (∑ w : Fin (1 : Fin 2).val → Bool,
      ((parityBoolLaw b).prefixMass 1 w).toReal *
        pmfShannonEntropyReal ((parityBoolLaw b).step 1 w)) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by
      rw [parityBoolLaw_step_one, pmfShannonEntropyReal_pure, mul_zero]
  change (∑ w : Fin (0 : Fin 2).val → Bool, _) + (∑ w : Fin (1 : Fin 2).val → Bool, _) = _
  rw [h0, h1, add_zero]

/-- Exact Shannon entropy of `uniformBoolLaw n` via the autoregressive chain rule. -/
theorem pmfShannonEntropyReal_uniformBoolLaw (n : ℕ) :
    pmfShannonEntropyReal (uniformBoolLaw n).seqPMF = (n : ℝ) * Real.log 2 := by
  rw [pmfShannonEntropyReal_seqPMF_eq_sum]
  have hstep : ∀ t : Fin n,
      (∑ w : Fin t.val → Bool,
        ((uniformBoolLaw n).prefixMass t w).toReal *
          pmfShannonEntropyReal ((uniformBoolLaw n).step t w)) = Real.log 2 := fun t ↦ by
    have hent : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
      simpa using (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl
    simp_rw [uniformBoolLaw_step, hent, ← Finset.sum_mul,
      ← ENNReal.toReal_sum fun w _ ↦ prefixMass_ne_top (uniformBoolLaw n) t w,
      (uniformBoolLaw n).sum_prefixMass_eq_one t, ENNReal.toReal_one, one_mul]
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The equal-weight convex mixture of `parityBoolLaw false` and `parityBoolLaw true` equals
`uniformBoolLaw 2`, so the mixture's Kullback–Leibler divergence against `uniformBoolLaw 2`
vanishes while each component Markov law has joint divergence `Real.log 2`. -/
theorem mix_parityBoolLaw_eq_uniformBoolLaw :
    (parityBoolLaw false).seqPMF.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num)
      (parityBoolLaw true).seqPMF = (uniformBoolLaw 2).seqPMF := by
  ext x; rw [PMF.mix_apply, AutoregressiveLaw.seqPMF_apply, AutoregressiveLaw.seqPMF_apply,
    AutoregressiveLaw.seqPMF_apply, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  have hp0f : prefixTake (0 : Fin 2) x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  have hp1f : ∀ i : Fin (1 : Fin 2).val, prefixTake (1 : Fin 2) x i = x 0 := fun ⟨k, hk⟩ ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rfl
  simp only [hp0f, parityBoolLaw_step_zero]
  change (2⁻¹ : ℝ≥0) * ((PMF.uniformFintype Bool) (x 0) *
      (parityBoolLaw false).step 1 (prefixTake (1 : Fin 2) x) (x 1)) +
    (2⁻¹ : ℝ≥0) * ((PMF.uniformFintype Bool) (x 0) *
      (parityBoolLaw true).step 1 (prefixTake (1 : Fin 2) x) (x 1)) =
    (uniformBoolLaw 2).step 0 (prefixTake (0 : Fin 2) x) (x 0) *
      (uniformBoolLaw 2).step 1 (prefixTake (1 : Fin 2) x) (x 1)
  rw [parityBoolLaw_step_one, parityBoolLaw_step_one, uniformBoolLaw_step, uniformBoolLaw_step]
  simp only [hp1f, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.xor_false,
    Bool.xor_true, PMF.pure_apply]
  cases x 0 <;> cases x 1 <;> norm_num

end BoolWitnesses
end PaperLib.InformationTheory
