module

public import PaperLib.MeasureTheory.Function.BoundedBorelKernel
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.Probability.Kernel.PMF

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Measurable-Space Discounted Markov Decision Processes and Kernel Bellman Operators

Operator-theoretic foundations for infinite-horizon discounted Markov decision processes
(`ProbabilityTheory.MeasurableMDP`) on general measurable state and action spaces `(S, A)` with
Markov transition kernel `transition : Kernel (S × A) S` and uniformly bounded Borel reward
`reward : BoundedBorelMap (S × A) ℝ`, developed on `MeasureTheory.BoundedBorelMap` and
`Mathlib.Probability.Kernel` under standard Lean axioms.

## References

* Jongmin Lee, Ernest K. Ryu, *Accelerating Value Iteration with Anchoring*, arXiv:2305.16569
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Discounted Markov decision process on measurable spaces `(S, A)` with Markov transition
kernel `transition : Kernel (S × A) S` and bounded Borel reward `BoundedBorelMap (S × A) ℝ`. -/
@[ext]
structure MeasurableMDP (S : Type*) (A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Markov transition kernel from state-action pairs `(s, a)` to next states `s'`. -/
  transition : Kernel (S × A) S
  /-- Every state-action transition measure is a probability measure. -/
  transition_markov : IsMarkovKernel transition
  /-- Uniformly bounded Borel one-step reward function on `S × A`. -/
  reward : BoundedBorelMap (S × A) ℝ

namespace MeasurableMDP

section Helpers

private lemma integral_kernel_id_prod {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (π : Kernel S A) [IsMarkovKernel π] (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    ∫ p, f p ∂((Kernel.id ×ₖ π) s) = ∫ a, f (s, a) ∂(π s) := by
  rw [Kernel.prod_apply, MeasureTheory.integral_prod _ (f.integrable _), Kernel.id_apply,
    MeasureTheory.integral_dirac' _ _]
  exact f.measurable.stronglyMeasurable.integral_prod_right'

private lemma integrable_comp_prodMk_left {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (F : BoundedBorelMap (S × A) ℝ) (s : S) (μ : Measure A) [IsFiniteMeasure μ] :
    Integrable (fun a ↦ F (s, a)) μ :=
  .of_bound (F.measurable.comp measurable_prodMk_left).aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun a ↦ F.norm_coe_le_norm (s, a))

private lemma bddAbove_prodMk {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (F : BoundedBorelMap (S × A) ℝ) (s : S) : BddAbove (Set.range fun a ↦ F (s, a)) :=
  ⟨‖F‖, fun _ ⟨a, ha⟩ ↦ ha ▸ (le_abs_self _).trans (by simpa using F.norm_coe_le_norm (s, a))⟩

private lemma bddBelow_prodMk {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (F : BoundedBorelMap (S × A) ℝ) (s : S) : BddBelow (Set.range fun a ↦ F (s, a)) :=
  ⟨-‖F‖, fun _ ⟨a, ha⟩ ↦ ha ▸ neg_le_of_abs_le (by simpa using F.norm_coe_le_norm (s, a))⟩

private lemma abs_iSup_le {α : Type*} [Nonempty α] {f : α → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) : |⨆ a, f a| ≤ B := by
  have hb : BddAbove (Set.range f) := ⟨B, fun _ ⟨a, ha⟩ ↦ ha ▸ (le_abs_self _).trans (hf a)⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact abs_le.2 ⟨(neg_le_of_abs_le (hf a₀)).trans (le_ciSup hb a₀),
    ciSup_le fun a ↦ (le_abs_self _).trans (hf a)⟩

private lemma abs_iInf_le {α : Type*} [Nonempty α] {f : α → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) : |⨅ a, f a| ≤ B := by
  have hb : BddBelow (Set.range f) := ⟨-B, fun _ ⟨a, ha⟩ ↦ ha ▸ neg_le_of_abs_le (hf a)⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact abs_le.2 ⟨le_ciInf fun a ↦ neg_le_of_abs_le (hf a),
    (ciInf_le hb a₀).trans ((le_abs_self _).trans (hf a₀))⟩

private lemma abs_iSup_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) {B : ℝ}
    (hfg : ∀ a, |f a - g a| ≤ B) : |(⨆ a, f a) - (⨆ a, g a)| ≤ B := by
  have h₁ : (⨆ a, f a) ≤ (⨆ a, g a) + B := ciSup_le fun a ↦ by
    have := (abs_le.1 (hfg a)).2; linarith [le_ciSup hg a]
  have h₂ : (⨆ a, g a) ≤ (⨆ a, f a) + B := ciSup_le fun a ↦ by
    have := (abs_le.1 (hfg a)).1; linarith [le_ciSup hf a]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma abs_iInf_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g)) {B : ℝ}
    (hfg : ∀ a, |f a - g a| ≤ B) : |(⨅ a, f a) - (⨅ a, g a)| ≤ B := by
  have h₁ : (⨅ a, g a) - B ≤ ⨅ a, f a := le_ciInf fun a ↦ by
    have := (abs_le.1 (hfg a)).1; linarith [ciInf_le hg a]
  have h₂ : (⨅ a, f a) - B ≤ ⨅ a, g a := le_ciInf fun a ↦ by
    have := (abs_le.1 (hfg a)).2; linarith [ciInf_le hf a]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma iSup_add_const {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : BddAbove (Set.range f)) (c : ℝ) : (⨆ a, (f a + c)) = (⨆ a, f a) + c := by
  have ⟨M, hM⟩ := hf
  have hfc : BddAbove (Set.range fun a ↦ f a + c) :=
    ⟨M + c, fun _ ⟨a, ha⟩ ↦ ha ▸ add_le_add (hM ⟨a, rfl⟩) le_rfl⟩
  refine le_antisymm (ciSup_le fun a ↦ add_le_add (le_ciSup hf a) le_rfl) ?_
  linarith [ciSup_le fun a ↦ show f a ≤ (⨆ b, f b + c) - c by linarith [le_ciSup hfc a]]

private lemma iInf_add_const {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : BddBelow (Set.range f)) (c : ℝ) : (⨅ a, (f a + c)) = (⨅ a, f a) + c := by
  have ⟨m, hm⟩ := hf
  have hfc : BddBelow (Set.range fun a ↦ f a + c) :=
    ⟨m + c, fun _ ⟨a, ha⟩ ↦ ha ▸ add_le_add (hm ⟨a, rfl⟩) le_rfl⟩
  refine le_antisymm ?_ (le_ciInf fun a ↦ add_le_add (ciInf_le hf a) le_rfl)
  linarith [le_ciInf fun a ↦ show (⨅ b, f b + c) - c ≤ f a by linarith [ciInf_le hfc a]]

private lemma contractingWith_of_sub_le {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hle : ∀ f g, ‖T f - T g‖ ≤ |γ| * ‖f - g‖) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨NNReal.coe_lt_coe.mp hγ₁, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  change dist (T f) (T g) ≤ γ * dist f g
  rw [dist_eq_norm, dist_eq_norm]
  exact (hle f g).trans_eq (by rw [abs_of_nonneg hγ₀])

private lemma contractingWith_bb_pointwise {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hsub : ∀ f g x, |T f x - T g x| ≤ |γ| * ‖f - g‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T :=
  contractingWith_of_sub_le hγ₀ hγ₁ fun f g ↦
    (BoundedBorelMap.norm_le (mul_nonneg (abs_nonneg γ) (norm_nonneg (f - g)))).2 fun x ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]; exact hsub f g x

private lemma tendsto_eval_fp {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {K : ℝ≥0} (hT : ContractingWith K T)
    (U : BoundedBorelMap X ℝ) (x : X) :
    Tendsto (fun n ↦ (T^[n] U) x) atTop (𝓝 (hT.fixedPoint T x)) := by
  simpa only [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
    ((BoundedBorelMap.evalCLM (X := X) (E := ℝ) x).continuous.tendsto _).comp
      (hT.tendsto_iterate_fixedPoint U)

private lemma fixedPoint_le_of_op_le_bb {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {K : ℝ≥0} (hT : ContractingWith K T)
    (hm : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    {U : BoundedBorelMap X ℝ} (hU : ∀ x, T U x ≤ U x) (x : X) : hT.fixedPoint T x ≤ U x := by
  have hi : ∀ n : ℕ, ∀ y, (T^[n] U) y ≤ U y := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun y ↦ (Function.iterate_succ_apply' T n U ▸ hm _ _ ih y).trans (hU y)
  exact le_of_tendsto' (tendsto_eval_fp hT U x) fun n ↦ hi n x

private lemma le_fixedPoint_of_le_op_bb {X : Type*} [MeasurableSpace X]
    {T : BoundedBorelMap X ℝ → BoundedBorelMap X ℝ} {K : ℝ≥0} (hT : ContractingWith K T)
    (hm : ∀ f g : BoundedBorelMap X ℝ, (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    {U : BoundedBorelMap X ℝ} (hU : ∀ x, U x ≤ T U x) (x : X) : U x ≤ hT.fixedPoint T x := by
  have hi : ∀ n : ℕ, ∀ y, U y ≤ (T^[n] U) y := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun y ↦ (hU y).trans (Function.iterate_succ_apply' T n U ▸ hm _ _ ih y)
  exact ge_of_tendsto' (tendsto_eval_fp hT U x) fun n ↦ hi n x

private lemma const_smul_bb {X : Type*} [MeasurableSpace X] (γ c : ℝ) :
    γ • (BoundedBorelMap.const c : BoundedBorelMap X ℝ) = BoundedBorelMap.const (γ * c) := by
  ext x; simp

end Helpers

section PolicyKernels

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- State-to-state one-step transition kernel induced by a policy kernel `π`. -/
def policyVKernel (M : MeasurableMDP S A) (π : Kernel S A) : Kernel S S :=
  M.transition ∘ₖ (Kernel.id ×ₖ π)

theorem policyVKernel_def (M : MeasurableMDP S A) (π : Kernel S A) :
    M.policyVKernel π = M.transition ∘ₖ (Kernel.id ×ₖ π) := by rfl

theorem isMarkovKernel_policyVKernel (M : MeasurableMDP S A) (π : Kernel S A)
    [IsMarkovKernel π] : IsMarkovKernel (M.policyVKernel π) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  rw [policyVKernel_def]; infer_instance

/-- State-action-to-state-action one-step transition kernel induced by a policy kernel `π`. -/
def policyQKernel (M : MeasurableMDP S A) (π : Kernel S A) : Kernel (S × A) (S × A) :=
  (Kernel.id ×ₖ π) ∘ₖ M.transition

theorem policyQKernel_def (M : MeasurableMDP S A) (π : Kernel S A) :
    M.policyQKernel π = (Kernel.id ×ₖ π) ∘ₖ M.transition := by rfl

theorem isMarkovKernel_policyQKernel (M : MeasurableMDP S A) (π : Kernel S A)
    [IsMarkovKernel π] : IsMarkovKernel (M.policyQKernel π) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  rw [policyQKernel_def]; infer_instance

end PolicyKernels

section PolicyBellman

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Expected immediate reward `s ↦ ∫ a, M.reward (s, a) ∂(π s)` under `π`. -/
def policyReward (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    BoundedBorelMap S ℝ := BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) M.reward

theorem policyReward_def (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    M.policyReward π = BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) M.reward := by rfl

@[simp, grind =]
theorem policyReward_apply (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    M.policyReward π s = ∫ a, M.reward (s, a) ∂(π s) := by
  rw [policyReward_def, BoundedBorelMap.kernelCLM_apply, integral_kernel_id_prod]

/-- Contractive linear state-value transition operator induced by a policy kernel `π`. -/
def policyVTransition (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    BoundedBorelMap S ℝ →L[ℝ] BoundedBorelMap S ℝ :=
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  BoundedBorelMap.kernelCLM (M.policyVKernel π)

@[simp, grind =]
theorem policyVTransition_apply (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (V : BoundedBorelMap S ℝ) (s : S) :
    M.policyVTransition π V s = ∫ a, (∫ s', V s' ∂(M.transition (s, a))) ∂(π s) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  change BoundedBorelMap.kernelCLM (M.policyVKernel π) V s = _
  rw [BoundedBorelMap.kernelCLM_apply, policyVKernel_def,
    ProbabilityTheory.Kernel.integral_comp (V.integrable _)]
  have hrew : (fun p : S × A ↦ ∫ s', V s' ∂(M.transition p)) =
      ⇑(BoundedBorelMap.kernelCLM M.transition V) := by
    ext p; rw [BoundedBorelMap.kernelCLM_apply]
  rw [hrew, integral_kernel_id_prod]
  exact integral_congr_ae (Eventually.of_forall fun a ↦ BoundedBorelMap.kernelCLM_apply _ V (s, a))

theorem norm_policyVTransition_le (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    ‖M.policyVTransition π‖ ≤ 1 :=
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  BoundedBorelMap.norm_kernelCLM_le (M.policyVKernel π)

theorem norm_policyVTransition_apply_le (M : MeasurableMDP S A) (π : Kernel S A)
    [IsMarkovKernel π] (V : BoundedBorelMap S ℝ) : ‖M.policyVTransition π V‖ ≤ ‖V‖ :=
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  BoundedBorelMap.norm_kernelCLM_apply_le (M.policyVKernel π) V

theorem policyVTransition_mono (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {V₁ V₂ : BoundedBorelMap S ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    M.policyVTransition π V₁ s ≤ M.policyVTransition π V₂ s :=
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  BoundedBorelMap.kernelCLM_mono (M.policyVKernel π) hV s

theorem policyVTransition_nonneg (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {V : BoundedBorelMap S ℝ} (hV : ∀ s', 0 ≤ V s') (s : S) : 0 ≤ M.policyVTransition π V s :=
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  BoundedBorelMap.kernelCLM_nonneg (M.policyVKernel π) hV s

@[simp, grind =]
theorem policyVTransition_const (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (c : ℝ) : M.policyVTransition π (BoundedBorelMap.const c) = BoundedBorelMap.const c :=
  let : IsMarkovKernel (M.policyVKernel π) := M.isMarkovKernel_policyVKernel π
  BoundedBorelMap.kernelCLM_const (M.policyVKernel π) c

/-- Contractive linear state-action transition operator induced by a policy kernel `π`. -/
def policyQTransition (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    BoundedBorelMap (S × A) ℝ →L[ℝ] BoundedBorelMap (S × A) ℝ :=
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  BoundedBorelMap.kernelCLM (M.policyQKernel π)

@[simp, grind =]
theorem policyQTransition_apply (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (Q : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    M.policyQTransition π Q (s, a) =
      ∫ s', (∫ a', Q (s', a') ∂(π s')) ∂(M.transition (s, a)) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  change BoundedBorelMap.kernelCLM (M.policyQKernel π) Q (s, a) = _
  rw [BoundedBorelMap.kernelCLM_apply, policyQKernel_def,
    ProbabilityTheory.Kernel.integral_comp (Q.integrable _)]
  exact integral_congr_ae (Eventually.of_forall fun s' ↦ integral_kernel_id_prod π Q s')

theorem norm_policyQTransition_le (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π] :
    ‖M.policyQTransition π‖ ≤ 1 :=
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  BoundedBorelMap.norm_kernelCLM_le (M.policyQKernel π)

theorem norm_policyQTransition_apply_le (M : MeasurableMDP S A) (π : Kernel S A)
    [IsMarkovKernel π] (Q : BoundedBorelMap (S × A) ℝ) : ‖M.policyQTransition π Q‖ ≤ ‖Q‖ :=
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  BoundedBorelMap.norm_kernelCLM_apply_le (M.policyQKernel π) Q

theorem policyQTransition_mono (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ} (hQ : ∀ sa, Q₁ sa ≤ Q₂ sa) (sa : S × A) :
    M.policyQTransition π Q₁ sa ≤ M.policyQTransition π Q₂ sa :=
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  BoundedBorelMap.kernelCLM_mono (M.policyQKernel π) hQ sa

theorem policyQTransition_nonneg (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    {Q : BoundedBorelMap (S × A) ℝ} (hQ : ∀ sa, 0 ≤ Q sa) (sa : S × A) :
    0 ≤ M.policyQTransition π Q sa :=
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  BoundedBorelMap.kernelCLM_nonneg (M.policyQKernel π) hQ sa

@[simp, grind =]
theorem policyQTransition_const (M : MeasurableMDP S A) (π : Kernel S A) [IsMarkovKernel π]
    (c : ℝ) : M.policyQTransition π (BoundedBorelMap.const c) = BoundedBorelMap.const c :=
  let : IsMarkovKernel (M.policyQKernel π) := M.isMarkovKernel_policyQKernel π
  BoundedBorelMap.kernelCLM_const (M.policyQKernel π) c

/-- Policy state-value Bellman consistency operator
`M.policyReward π + γ • M.policyVTransition π`. -/
def policyVBellmanOp (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  M.policyReward π + γ • M.policyVTransition π V

theorem policyVBellmanOp_def (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (V : BoundedBorelMap S ℝ) :
    M.policyVBellmanOp γ π V = M.policyReward π + γ • M.policyVTransition π V := by rfl

@[simp, grind =]
theorem policyVBellmanOp_apply (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (V : BoundedBorelMap S ℝ) (s : S) : M.policyVBellmanOp γ π V s =
      ∫ a, (M.reward (s, a) + γ * ∫ s', V s' ∂(M.transition (s, a))) ∂(π s) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  rw [policyVBellmanOp_def, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
    policyReward_apply, policyVTransition_apply]
  have hr := integrable_comp_prodMk_left M.reward s (π s)
  have hv := integrable_comp_prodMk_left (BoundedBorelMap.kernelCLM M.transition V) s (π s)
  simp_rw [BoundedBorelMap.kernelCLM_apply] at hv
  rw [← integral_const_mul, ← integral_add hr (hv.const_mul γ)]

theorem policyVBellmanOp_sub (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (V V' : BoundedBorelMap S ℝ) :
    M.policyVBellmanOp γ π V - M.policyVBellmanOp γ π V' = γ • M.policyVTransition π (V - V') := by
  simp only [policyVBellmanOp_def, map_sub, smul_sub]; abel

theorem policyVBellmanOp_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ) (π : Kernel S A)
    [IsMarkovKernel π] {V₁ V₂ : BoundedBorelMap S ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    M.policyVBellmanOp γ π V₁ s ≤ M.policyVBellmanOp γ π V₂ s := by
  simp only [policyVBellmanOp_def, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
    smul_eq_mul]
  have hmono := M.policyVTransition_mono π hV s; gcongr

theorem policyVBellmanOp_add_const (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (V : BoundedBorelMap S ℝ) (c : ℝ) :
    M.policyVBellmanOp γ π (V + BoundedBorelMap.const c) =
      M.policyVBellmanOp γ π V + BoundedBorelMap.const (γ * c) := by
  simp only [policyVBellmanOp_def, map_add, policyVTransition_const, smul_add, const_smul_bb,
    add_assoc]

theorem norm_policyVBellmanOp_sub_le (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (V V' : BoundedBorelMap S ℝ) :
    ‖M.policyVBellmanOp γ π V - M.policyVBellmanOp γ π V'‖ ≤ |γ| * ‖V - V'‖ := by
  rw [policyVBellmanOp_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (M.norm_policyVTransition_apply_le π (V - V')) (abs_nonneg γ)

/-- Contraction certificate for `MeasurableMDP.policyVBellmanOp` when `γ ∈ [0, 1)`. -/
theorem contractingWith_policyVBellmanOp (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Kernel S A) [IsMarkovKernel π] :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (M.policyVBellmanOp γ π) :=
  contractingWith_of_sub_le hγ₀ hγ₁ (M.norm_policyVBellmanOp_sub_le γ π)

/-- Unique fixed-point state-value function `V^π ∈ BoundedBorelMap S ℝ` for `γ ∈ [0, 1)`. -/
def policyVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] : BoundedBorelMap S ℝ :=
  (M.contractingWith_policyVBellmanOp hγ₀ hγ₁ π).fixedPoint (M.policyVBellmanOp γ π)

theorem policyVValue_def (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] : M.policyVValue hγ₀ hγ₁ π =
      (M.contractingWith_policyVBellmanOp hγ₀ hγ₁ π).fixedPoint (M.policyVBellmanOp γ π) := by
  rfl

@[simp, grind =]
theorem policyVBellmanOp_policyVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] :
    M.policyVBellmanOp γ π (M.policyVValue hγ₀ hγ₁ π) = M.policyVValue hγ₀ hγ₁ π :=
  (M.contractingWith_policyVBellmanOp hγ₀ hγ₁ π).fixedPoint_isFixedPt

theorem policyVValue_unique (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {V : BoundedBorelMap S ℝ}
    (hV : M.policyVBellmanOp γ π V = V) : V = M.policyVValue hγ₀ hγ₁ π :=
  (M.contractingWith_policyVBellmanOp hγ₀ hγ₁ π).fixedPoint_unique hV

/-- Policy action-value Bellman consistency operator `M.reward + γ • M.policyQTransition π`. -/
def policyQBellmanOp (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (Q : BoundedBorelMap (S × A) ℝ) : BoundedBorelMap (S × A) ℝ :=
  M.reward + γ • M.policyQTransition π Q

theorem policyQBellmanOp_def (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (Q : BoundedBorelMap (S × A) ℝ) :
    M.policyQBellmanOp γ π Q = M.reward + γ • M.policyQTransition π Q := by rfl

@[simp, grind =]
theorem policyQBellmanOp_apply (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (Q : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) : M.policyQBellmanOp γ π Q (s, a) =
      M.reward (s, a) + γ * ∫ s', (∫ a', Q (s', a') ∂(π s')) ∂(M.transition (s, a)) := by
  rw [policyQBellmanOp_def, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
    policyQTransition_apply]

theorem policyQBellmanOp_sub (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A) [IsMarkovKernel π]
    (Q Q' : BoundedBorelMap (S × A) ℝ) :
    M.policyQBellmanOp γ π Q - M.policyQBellmanOp γ π Q' = γ • M.policyQTransition π (Q - Q') := by
  simp only [policyQBellmanOp_def, map_sub, smul_sub]; abel

theorem policyQBellmanOp_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ) (π : Kernel S A)
    [IsMarkovKernel π] {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ} (hQ : ∀ sa, Q₁ sa ≤ Q₂ sa)
    (sa : S × A) : M.policyQBellmanOp γ π Q₁ sa ≤ M.policyQBellmanOp γ π Q₂ sa := by
  simp only [policyQBellmanOp_def, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
    smul_eq_mul]
  have hmono := M.policyQTransition_mono π hQ sa; gcongr

theorem policyQBellmanOp_add_const (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (Q : BoundedBorelMap (S × A) ℝ) (c : ℝ) :
    M.policyQBellmanOp γ π (Q + BoundedBorelMap.const c) =
      M.policyQBellmanOp γ π Q + BoundedBorelMap.const (γ * c) := by
  simp only [policyQBellmanOp_def, map_add, policyQTransition_const, smul_add, const_smul_bb,
    add_assoc]

theorem norm_policyQBellmanOp_sub_le (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (Q Q' : BoundedBorelMap (S × A) ℝ) :
    ‖M.policyQBellmanOp γ π Q - M.policyQBellmanOp γ π Q'‖ ≤ |γ| * ‖Q - Q'‖ := by
  rw [policyQBellmanOp_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (M.norm_policyQTransition_apply_le π (Q - Q')) (abs_nonneg γ)

/-- Contraction certificate for `MeasurableMDP.policyQBellmanOp` when `γ ∈ [0, 1)`. -/
theorem contractingWith_policyQBellmanOp (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Kernel S A) [IsMarkovKernel π] :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (M.policyQBellmanOp γ π) :=
  contractingWith_of_sub_le hγ₀ hγ₁ (M.norm_policyQBellmanOp_sub_le γ π)

/-- Unique fixed-point action-value function `Q^π ∈ BoundedBorelMap (S × A) ℝ` for `γ ∈ [0, 1)`. -/
def policyQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] : BoundedBorelMap (S × A) ℝ :=
  (M.contractingWith_policyQBellmanOp hγ₀ hγ₁ π).fixedPoint (M.policyQBellmanOp γ π)

theorem policyQValue_def (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] : M.policyQValue hγ₀ hγ₁ π =
      (M.contractingWith_policyQBellmanOp hγ₀ hγ₁ π).fixedPoint (M.policyQBellmanOp γ π) := by
  rfl

@[simp, grind =]
theorem policyQBellmanOp_policyQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] :
    M.policyQBellmanOp γ π (M.policyQValue hγ₀ hγ₁ π) = M.policyQValue hγ₀ hγ₁ π :=
  (M.contractingWith_policyQBellmanOp hγ₀ hγ₁ π).fixedPoint_isFixedPt

theorem policyQValue_unique (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] {Q : BoundedBorelMap (S × A) ℝ}
    (hQ : M.policyQBellmanOp γ π Q = Q) : Q = M.policyQValue hγ₀ hγ₁ π :=
  (M.contractingWith_policyQBellmanOp hγ₀ hγ₁ π).fixedPoint_unique hQ

end PolicyBellman

section OptAndAntiOpt

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- State-action Bellman evaluation `sa ↦ M.reward sa + γ * ∫ s', V s' ∂(M.transition sa)`. -/
def optActionVal (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    BoundedBorelMap (S × A) ℝ :=
  let : IsMarkovKernel M.transition := M.transition_markov
  M.reward + γ • BoundedBorelMap.kernelCLM M.transition V

theorem optActionVal_def (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    M.optActionVal γ V = (have : IsMarkovKernel M.transition := M.transition_markov
      M.reward + γ • BoundedBorelMap.kernelCLM M.transition V) := by rfl

@[simp, grind =]
theorem optActionVal_apply (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (sa : S × A) : M.optActionVal γ V sa = M.reward sa + γ * ∫ s', V s' ∂(M.transition sa) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  rw [optActionVal_def, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
    BoundedBorelMap.kernelCLM_apply]

theorem optActionVal_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : BoundedBorelMap S ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (sa : S × A) :
    M.optActionVal γ V₁ sa ≤ M.optActionVal γ V₂ sa := by
  have : IsMarkovKernel M.transition := M.transition_markov
  rw [optActionVal_apply, optActionVal_apply]
  have hint := integral_mono (V₁.integrable (M.transition sa)) (V₂.integrable (M.transition sa)) hV
  gcongr

theorem optActionVal_add_const (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (c : ℝ) : M.optActionVal γ (V + BoundedBorelMap.const c) =
      M.optActionVal γ V + BoundedBorelMap.const (γ * c) := by
  have : IsMarkovKernel M.transition := M.transition_markov
  simp only [optActionVal_def, map_add, BoundedBorelMap.kernelCLM_const, smul_add, const_smul_bb,
    add_assoc]

theorem abs_optActionVal_le (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (sa : S × A) : |M.optActionVal γ V sa| ≤ ‖M.reward‖ + |γ| * ‖V‖ := by
  have : IsMarkovKernel M.transition := M.transition_markov
  have hr : |M.reward sa| ≤ ‖M.reward‖ := by simpa using M.reward.norm_coe_le_norm sa
  have hv : |∫ s', V s' ∂(M.transition sa)| ≤ ‖V‖ := by
    have hcoe := (BoundedBorelMap.kernelCLM M.transition V).norm_coe_le_norm sa
    rw [BoundedBorelMap.kernelCLM_apply, Real.norm_eq_abs] at hcoe
    exact hcoe.trans (BoundedBorelMap.norm_kernelCLM_apply_le M.transition V)
  rw [optActionVal_apply]
  exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)

theorem abs_optActionVal_sub_le (M : MeasurableMDP S A) (γ : ℝ) (V₁ V₂ : BoundedBorelMap S ℝ)
    (sa : S × A) : |M.optActionVal γ V₁ sa - M.optActionVal γ V₂ sa| ≤ |γ| * ‖V₁ - V₂‖ := by
  have : IsMarkovKernel M.transition := M.transition_markov
  have hdiff : M.optActionVal γ V₁ - M.optActionVal γ V₂ =
      γ • BoundedBorelMap.kernelCLM M.transition (V₁ - V₂) := by
    simp only [optActionVal_def, map_sub, smul_sub]; abel
  have hcoe := (M.optActionVal γ V₁ - M.optActionVal γ V₂).norm_coe_le_norm sa
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, hdiff, norm_smul, Real.norm_eq_abs] at hcoe
  exact hcoe.trans (mul_le_mul_of_nonneg_left
    (BoundedBorelMap.norm_kernelCLM_apply_le M.transition (V₁ - V₂)) (abs_nonneg γ))

/-- Pointwise optimal state-value Bellman function `s ↦ ⨆ a : A, M.optActionVal γ V (s, a)`. -/
def optBellmanVFun (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) : ℝ :=
  ⨆ a : A, M.optActionVal γ V (s, a)

theorem optBellmanVFun_def (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    M.optBellmanVFun γ V s = ⨆ a : A, M.optActionVal γ V (s, a) := by rfl

/-- Pointwise anti-optimal state-value Bellman function. -/
def antiOptBellmanVFun (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) : ℝ :=
  ⨅ a : A, M.optActionVal γ V (s, a)

theorem antiOptBellmanVFun_def (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (s : S) : M.antiOptBellmanVFun γ V s = ⨅ a : A, M.optActionVal γ V (s, a) := by rfl

/-- Pointwise optimal action-value Bellman function. -/
def optBellmanQFun (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (sa : S × A) : ℝ := M.reward sa + γ * ∫ s', (⨆ a' : A, Q (s', a')) ∂(M.transition sa)

theorem optBellmanQFun_def (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (sa : S × A) : M.optBellmanQFun γ Q sa =
      M.reward sa + γ * ∫ s', (⨆ a' : A, Q (s', a')) ∂(M.transition sa) := by rfl

/-- Pointwise anti-optimal action-value Bellman function. -/
def antiOptBellmanQFun (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (sa : S × A) : ℝ := M.reward sa + γ * ∫ s', (⨅ a' : A, Q (s', a')) ∂(M.transition sa)

theorem antiOptBellmanQFun_def (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (sa : S × A) : M.antiOptBellmanQFun γ Q sa =
      M.reward sa + γ * ∫ s', (⨅ a' : A, Q (s', a')) ∂(M.transition sa) := by rfl

theorem measurable_iSup_action_of_countable [Countable A] (Q : BoundedBorelMap (S × A) ℝ) :
    Measurable (fun s ↦ ⨆ a : A, Q (s, a)) :=
  Measurable.iSup fun _ ↦ Q.measurable.comp measurable_prodMk_right

theorem measurable_iInf_action_of_countable [Countable A] (Q : BoundedBorelMap (S × A) ℝ) :
    Measurable (fun s ↦ ⨅ a : A, Q (s, a)) :=
  Measurable.iInf fun _ ↦ Q.measurable.comp measurable_prodMk_right

theorem measurable_optBellmanVFun_of_countable [Countable A] (M : MeasurableMDP S A) (γ : ℝ)
    (V : BoundedBorelMap S ℝ) : Measurable (M.optBellmanVFun γ V) :=
  measurable_iSup_action_of_countable (M.optActionVal γ V)

theorem measurable_antiOptBellmanVFun_of_countable [Countable A] (M : MeasurableMDP S A)
    (γ : ℝ) (V : BoundedBorelMap S ℝ) : Measurable (M.antiOptBellmanVFun γ V) :=
  measurable_iInf_action_of_countable (M.optActionVal γ V)

theorem antiOptBellmanVFun_le_policyVBellmanOp (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (V : BoundedBorelMap S ℝ) (s : S) :
    M.antiOptBellmanVFun γ V s ≤ M.policyVBellmanOp γ π V s := by
  rw [policyVBellmanOp_apply, antiOptBellmanVFun_def]
  have hle := integral_mono (integrable_const (⨅ b : A, M.optActionVal γ V (s, b)))
    (integrable_comp_prodMk_left (M.optActionVal γ V) s (π s))
    fun a ↦ ciInf_le (bddBelow_prodMk (M.optActionVal γ V) s) a
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] at hle
  exact hle.trans_eq
    (integral_congr_ae (Eventually.of_forall fun a ↦ optActionVal_apply M γ V (s, a)))

theorem policyVBellmanOp_le_optBellmanVFun (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (V : BoundedBorelMap S ℝ) (s : S) :
    M.policyVBellmanOp γ π V s ≤ M.optBellmanVFun γ V s := by
  rw [policyVBellmanOp_apply, optBellmanVFun_def]
  have hle := integral_mono (integrable_comp_prodMk_left (M.optActionVal γ V) s (π s))
    (integrable_const (⨆ b : A, M.optActionVal γ V (s, b)))
    fun a ↦ le_ciSup (bddAbove_prodMk (M.optActionVal γ V) s) a
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] at hle
  exact (integral_congr_ae
    (Eventually.of_forall fun a ↦ (optActionVal_apply M γ V (s, a)).symm)).trans_le hle

private lemma policyQBellmanOp_eq_optActionVal (M : MeasurableMDP S A) (γ : ℝ) (π : Kernel S A)
    [IsMarkovKernel π] (Q : BoundedBorelMap (S × A) ℝ) (s : S) (a : A) :
    M.policyQBellmanOp γ π Q (s, a) =
      M.optActionVal γ (BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) Q) (s, a) := by
  rw [policyQBellmanOp_apply, optActionVal_apply]; congr 2
  exact integral_congr_ae (Eventually.of_forall fun s' ↦ by
    rw [BoundedBorelMap.kernelCLM_apply, integral_kernel_id_prod])

private lemma abs_bellmanQFun_aux (M : MeasurableMDP S A) (γ : ℝ) (sa : S × A) {f : S → ℝ}
    {C : ℝ} (hf : ∀ s', |f s'| ≤ C) :
    |M.reward sa + γ * ∫ s', f s' ∂(M.transition sa)| ≤ ‖M.reward‖ + |γ| * C := by
  have : IsMarkovKernel M.transition := M.transition_markov
  have hr : |M.reward sa| ≤ ‖M.reward‖ := by simpa using M.reward.norm_coe_le_norm sa
  have hint : |∫ s', f s' ∂(M.transition sa)| ≤ C := by
    have hn := norm_integral_le_of_norm_le_const (μ := M.transition sa) (f := f) (C := C)
      (Eventually.of_forall fun s' ↦ by simpa using hf s')
    simpa [Real.norm_eq_abs, Measure.real] using hn
  exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)

section PointwiseExtrema

variable [Nonempty A]

private def supActionMap (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofPointwiseBdd (fun s' ↦ ⨆ a' : A, Q (s', a')) hm
    ⟨‖Q‖, fun s ↦ abs_iSup_le fun a ↦ by simpa using Q.norm_coe_le_norm (s, a)⟩

private def infActionMap (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofPointwiseBdd (fun s' ↦ ⨅ a' : A, Q (s', a')) hm
    ⟨‖Q‖, fun s ↦ abs_iInf_le fun a ↦ by simpa using Q.norm_coe_le_norm (s, a)⟩

theorem abs_optBellmanVFun_le (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    |M.optBellmanVFun γ V s| ≤ ‖M.reward‖ + |γ| * ‖V‖ :=
  abs_iSup_le fun a ↦ M.abs_optActionVal_le γ V (s, a)

theorem exists_bound_optBellmanVFun (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ) :
    ∃ B : ℝ, ∀ s : S, |M.optBellmanVFun γ V s| ≤ B :=
  ⟨‖M.reward‖ + |γ| * ‖V‖, M.abs_optBellmanVFun_le γ V⟩

theorem abs_antiOptBellmanVFun_le (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (s : S) : |M.antiOptBellmanVFun γ V s| ≤ ‖M.reward‖ + |γ| * ‖V‖ :=
  abs_iInf_le fun a ↦ M.abs_optActionVal_le γ V (s, a)

theorem exists_bound_antiOptBellmanVFun (M : MeasurableMDP S A) (γ : ℝ)
    (V : BoundedBorelMap S ℝ) : ∃ B : ℝ, ∀ s : S, |M.antiOptBellmanVFun γ V s| ≤ B :=
  ⟨‖M.reward‖ + |γ| * ‖V‖, M.abs_antiOptBellmanVFun_le γ V⟩

theorem abs_optBellmanQFun_le (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (sa : S × A) : |M.optBellmanQFun γ Q sa| ≤ ‖M.reward‖ + |γ| * ‖Q‖ :=
  M.abs_bellmanQFun_aux γ sa fun s' ↦ abs_iSup_le fun a' ↦ by
    simpa using Q.norm_coe_le_norm (s', a')

theorem exists_bound_optBellmanQFun (M : MeasurableMDP S A) (γ : ℝ)
    (Q : BoundedBorelMap (S × A) ℝ) : ∃ B : ℝ, ∀ sa : S × A, |M.optBellmanQFun γ Q sa| ≤ B :=
  ⟨‖M.reward‖ + |γ| * ‖Q‖, M.abs_optBellmanQFun_le γ Q⟩

theorem abs_antiOptBellmanQFun_le (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (sa : S × A) : |M.antiOptBellmanQFun γ Q sa| ≤ ‖M.reward‖ + |γ| * ‖Q‖ :=
  M.abs_bellmanQFun_aux γ sa fun s' ↦ abs_iInf_le fun a' ↦ by
    simpa using Q.norm_coe_le_norm (s', a')

theorem exists_bound_antiOptBellmanQFun (M : MeasurableMDP S A) (γ : ℝ)
    (Q : BoundedBorelMap (S × A) ℝ) :
    ∃ B : ℝ, ∀ sa : S × A, |M.antiOptBellmanQFun γ Q sa| ≤ B :=
  ⟨‖M.reward‖ + |γ| * ‖Q‖, M.abs_antiOptBellmanQFun_le γ Q⟩

theorem optBellmanVFun_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : BoundedBorelMap S ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    M.optBellmanVFun γ V₁ s ≤ M.optBellmanVFun γ V₂ s :=
  ciSup_le fun a ↦ (M.optActionVal_mono hγ hV (s, a)).trans
    (le_ciSup (bddAbove_prodMk (M.optActionVal γ V₂) s) a)

theorem antiOptBellmanVFun_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : BoundedBorelMap S ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    M.antiOptBellmanVFun γ V₁ s ≤ M.antiOptBellmanVFun γ V₂ s :=
  le_ciInf fun a ↦ (ciInf_le (bddBelow_prodMk (M.optActionVal γ V₁) s) a).trans
    (M.optActionVal_mono hγ hV (s, a))

theorem abs_optBellmanVFun_sub_le (M : MeasurableMDP S A) (γ : ℝ) (V₁ V₂ : BoundedBorelMap S ℝ)
    (s : S) : |M.optBellmanVFun γ V₁ s - M.optBellmanVFun γ V₂ s| ≤ |γ| * ‖V₁ - V₂‖ :=
  abs_iSup_sub_le (bddAbove_prodMk (M.optActionVal γ V₁) s)
    (bddAbove_prodMk (M.optActionVal γ V₂) s) fun a ↦ M.abs_optActionVal_sub_le γ V₁ V₂ (s, a)

theorem abs_antiOptBellmanVFun_sub_le (M : MeasurableMDP S A) (γ : ℝ)
    (V₁ V₂ : BoundedBorelMap S ℝ) (s : S) :
    |M.antiOptBellmanVFun γ V₁ s - M.antiOptBellmanVFun γ V₂ s| ≤ |γ| * ‖V₁ - V₂‖ :=
  abs_iInf_sub_le (bddBelow_prodMk (M.optActionVal γ V₁) s)
    (bddBelow_prodMk (M.optActionVal γ V₂) s) fun a ↦ M.abs_optActionVal_sub_le γ V₁ V₂ (s, a)

theorem optBellmanVFun_add_const (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (c : ℝ) (s : S) :
    M.optBellmanVFun γ (V + BoundedBorelMap.const c) s = M.optBellmanVFun γ V s + γ * c := by
  simp only [optBellmanVFun_def, optActionVal_add_const, BoundedBorelMap.add_apply,
    BoundedBorelMap.const_apply]
  exact iSup_add_const (bddAbove_prodMk (M.optActionVal γ V) s) (γ * c)

theorem antiOptBellmanVFun_add_const (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (c : ℝ) (s : S) : M.antiOptBellmanVFun γ (V + BoundedBorelMap.const c) s =
      M.antiOptBellmanVFun γ V s + γ * c := by
  simp only [antiOptBellmanVFun_def, optActionVal_add_const, BoundedBorelMap.add_apply,
    BoundedBorelMap.const_apply]
  exact iInf_add_const (bddBelow_prodMk (M.optActionVal γ V) s) (γ * c)

theorem antiOptBellmanVFun_le_optBellmanVFun (M : MeasurableMDP S A) (γ : ℝ)
    (V : BoundedBorelMap S ℝ) (s : S) : M.antiOptBellmanVFun γ V s ≤ M.optBellmanVFun γ V s := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (ciInf_le (bddBelow_prodMk (M.optActionVal γ V) s) a₀).trans
    (le_ciSup (bddAbove_prodMk (M.optActionVal γ V) s) a₀)

/-- Bundled optimal state-value Bellman operator on `BoundedBorelMap S ℝ`. -/
def optBellmanVOp (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (hm : Measurable (M.optBellmanVFun γ V)) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofPointwiseBdd (M.optBellmanVFun γ V) hm (M.exists_bound_optBellmanVFun γ V)

@[simp, grind =]
theorem optBellmanVOp_apply (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (hm : Measurable (M.optBellmanVFun γ V)) (s : S) :
    M.optBellmanVOp γ V hm s = M.optBellmanVFun γ V s :=
  BoundedBorelMap.ofPointwiseBdd_apply _ _ _ s

/-- Bundled anti-optimal state-value Bellman operator on `BoundedBorelMap S ℝ`. -/
def antiOptBellmanVOp (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (hm : Measurable (M.antiOptBellmanVFun γ V)) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofPointwiseBdd (M.antiOptBellmanVFun γ V) hm
    (M.exists_bound_antiOptBellmanVFun γ V)

@[simp, grind =]
theorem antiOptBellmanVOp_apply (M : MeasurableMDP S A) (γ : ℝ) (V : BoundedBorelMap S ℝ)
    (hm : Measurable (M.antiOptBellmanVFun γ V)) (s : S) :
    M.antiOptBellmanVOp γ V hm s = M.antiOptBellmanVFun γ V s :=
  BoundedBorelMap.ofPointwiseBdd_apply _ _ _ s

/-- Bundled optimal action-value Bellman operator on `BoundedBorelMap (S × A) ℝ`. -/
def optBellmanQOp (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) : BoundedBorelMap (S × A) ℝ :=
  M.optActionVal γ (supActionMap Q hm)

@[simp, grind =]
theorem optBellmanQOp_apply (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) (sa : S × A) :
    M.optBellmanQOp γ Q hm sa =
      M.reward sa + γ * ∫ s', (⨆ a' : A, Q (s', a')) ∂(M.transition sa) := by
  change M.optActionVal γ (supActionMap Q hm) sa = _
  rw [optActionVal_apply]; simp only [supActionMap, BoundedBorelMap.ofPointwiseBdd_apply]

theorem optBellmanQOp_eq_fun (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) (sa : S × A) :
    M.optBellmanQOp γ Q hm sa = M.optBellmanQFun γ Q sa := by
  rw [optBellmanQOp_apply, optBellmanQFun_def]

/-- Bundled anti-optimal action-value Bellman operator on `BoundedBorelMap (S × A) ℝ`. -/
def antiOptBellmanQOp (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) : BoundedBorelMap (S × A) ℝ :=
  M.optActionVal γ (infActionMap Q hm)

@[simp, grind =]
theorem antiOptBellmanQOp_apply (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) (sa : S × A) :
    M.antiOptBellmanQOp γ Q hm sa =
      M.reward sa + γ * ∫ s', (⨅ a' : A, Q (s', a')) ∂(M.transition sa) := by
  change M.optActionVal γ (infActionMap Q hm) sa = _
  rw [optActionVal_apply]; simp only [infActionMap, BoundedBorelMap.ofPointwiseBdd_apply]

theorem antiOptBellmanQOp_eq_fun (M : MeasurableMDP S A) (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) (sa : S × A) :
    M.antiOptBellmanQOp γ Q hm sa = M.antiOptBellmanQFun γ Q sa := by
  rw [antiOptBellmanQOp_apply, antiOptBellmanQFun_def]

theorem optBellmanQFun_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ} (hm₁ : Measurable (fun s' ↦ ⨆ a' : A, Q₁ (s', a')))
    (hm₂ : Measurable (fun s' ↦ ⨆ a' : A, Q₂ (s', a'))) (hQ : ∀ sa, Q₁ sa ≤ Q₂ sa)
    (sa : S × A) : M.optBellmanQFun γ Q₁ sa ≤ M.optBellmanQFun γ Q₂ sa := by
  rw [← optBellmanQOp_eq_fun _ _ _ hm₁, ← optBellmanQOp_eq_fun _ _ _ hm₂]
  exact M.optActionVal_mono hγ (fun s' ↦ by
    simp only [supActionMap, BoundedBorelMap.ofPointwiseBdd_apply]
    exact ciSup_le fun a' ↦ (hQ (s', a')).trans (le_ciSup (bddAbove_prodMk Q₂ s') a')) sa

theorem antiOptBellmanQFun_mono (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ} (hm₁ : Measurable (fun s' ↦ ⨅ a' : A, Q₁ (s', a')))
    (hm₂ : Measurable (fun s' ↦ ⨅ a' : A, Q₂ (s', a'))) (hQ : ∀ sa, Q₁ sa ≤ Q₂ sa)
    (sa : S × A) : M.antiOptBellmanQFun γ Q₁ sa ≤ M.antiOptBellmanQFun γ Q₂ sa := by
  rw [← antiOptBellmanQOp_eq_fun _ _ _ hm₁, ← antiOptBellmanQOp_eq_fun _ _ _ hm₂]
  exact M.optActionVal_mono hγ (fun s' ↦ by
    simp only [infActionMap, BoundedBorelMap.ofPointwiseBdd_apply]
    exact le_ciInf fun a' ↦ (ciInf_le (bddBelow_prodMk Q₁ s') a').trans (hQ (s', a'))) sa

theorem abs_optBellmanQFun_sub_le (M : MeasurableMDP S A) (γ : ℝ)
    {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ} (hm₁ : Measurable (fun s' ↦ ⨆ a' : A, Q₁ (s', a')))
    (hm₂ : Measurable (fun s' ↦ ⨆ a' : A, Q₂ (s', a'))) (sa : S × A) :
    |M.optBellmanQFun γ Q₁ sa - M.optBellmanQFun γ Q₂ sa| ≤ |γ| * ‖Q₁ - Q₂‖ := by
  have hU : ‖supActionMap Q₁ hm₁ - supActionMap Q₂ hm₂‖ ≤ ‖Q₁ - Q₂‖ :=
    (BoundedBorelMap.norm_le (norm_nonneg _)).2 fun s' ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
      simp only [supActionMap, BoundedBorelMap.ofPointwiseBdd_apply]
      exact abs_iSup_sub_le (bddAbove_prodMk Q₁ s') (bddAbove_prodMk Q₂ s') fun a' ↦ by
        simpa using (Q₁ - Q₂).norm_coe_le_norm (s', a')
  rw [← optBellmanQOp_eq_fun _ _ _ hm₁, ← optBellmanQOp_eq_fun _ _ _ hm₂]
  exact (M.abs_optActionVal_sub_le γ _ _ sa).trans (mul_le_mul_of_nonneg_left hU (abs_nonneg γ))

theorem abs_antiOptBellmanQFun_sub_le (M : MeasurableMDP S A) (γ : ℝ)
    {Q₁ Q₂ : BoundedBorelMap (S × A) ℝ} (hm₁ : Measurable (fun s' ↦ ⨅ a' : A, Q₁ (s', a')))
    (hm₂ : Measurable (fun s' ↦ ⨅ a' : A, Q₂ (s', a'))) (sa : S × A) :
    |M.antiOptBellmanQFun γ Q₁ sa - M.antiOptBellmanQFun γ Q₂ sa| ≤ |γ| * ‖Q₁ - Q₂‖ := by
  have hU : ‖infActionMap Q₁ hm₁ - infActionMap Q₂ hm₂‖ ≤ ‖Q₁ - Q₂‖ :=
    (BoundedBorelMap.norm_le (norm_nonneg _)).2 fun s' ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
      simp only [infActionMap, BoundedBorelMap.ofPointwiseBdd_apply]
      exact abs_iInf_sub_le (bddBelow_prodMk Q₁ s') (bddBelow_prodMk Q₂ s') fun a' ↦ by
        simpa using (Q₁ - Q₂).norm_coe_le_norm (s', a')
  rw [← antiOptBellmanQOp_eq_fun _ _ _ hm₁, ← antiOptBellmanQOp_eq_fun _ _ _ hm₂]
  exact (M.abs_optActionVal_sub_le γ _ _ sa).trans (mul_le_mul_of_nonneg_left hU (abs_nonneg γ))

theorem optBellmanQFun_add_const (M : MeasurableMDP S A) (γ : ℝ)
    (Q : BoundedBorelMap (S × A) ℝ) (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (c : ℝ) (sa : S × A) : M.optBellmanQFun γ
      (Q + (BoundedBorelMap.const c : BoundedBorelMap (S × A) ℝ)) sa =
      M.optBellmanQFun γ Q sa + γ * c := by
  have h1 : M.optBellmanQFun γ (Q + (BoundedBorelMap.const c : BoundedBorelMap (S × A) ℝ)) sa =
      M.optActionVal γ (supActionMap Q hm + BoundedBorelMap.const c) sa := by
    rw [optBellmanQFun_def, optActionVal_apply]; congr 2
    exact integral_congr_ae (Eventually.of_forall fun s' ↦ by
      simp only [BoundedBorelMap.add_apply, BoundedBorelMap.const_apply, supActionMap,
        BoundedBorelMap.ofPointwiseBdd_apply]; exact iSup_add_const (bddAbove_prodMk Q s') c)
  rw [h1, optActionVal_add_const, BoundedBorelMap.add_apply, BoundedBorelMap.const_apply]
  change M.optBellmanQOp γ Q hm sa + γ * c = _; rw [optBellmanQOp_eq_fun]

theorem antiOptBellmanQFun_add_const (M : MeasurableMDP S A) (γ : ℝ)
    (Q : BoundedBorelMap (S × A) ℝ) (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (c : ℝ) (sa : S × A) : M.antiOptBellmanQFun γ
      (Q + (BoundedBorelMap.const c : BoundedBorelMap (S × A) ℝ)) sa =
      M.antiOptBellmanQFun γ Q sa + γ * c := by
  have h1 : M.antiOptBellmanQFun γ (Q + (BoundedBorelMap.const c : BoundedBorelMap (S × A) ℝ)) sa =
      M.optActionVal γ (infActionMap Q hm + BoundedBorelMap.const c) sa := by
    rw [antiOptBellmanQFun_def, optActionVal_apply]; congr 2
    exact integral_congr_ae (Eventually.of_forall fun s' ↦ by
      simp only [BoundedBorelMap.add_apply, BoundedBorelMap.const_apply, infActionMap,
        BoundedBorelMap.ofPointwiseBdd_apply]; exact iInf_add_const (bddBelow_prodMk Q s') c)
  rw [h1, optActionVal_add_const, BoundedBorelMap.add_apply, BoundedBorelMap.const_apply]
  change M.antiOptBellmanQOp γ Q hm sa + γ * c = _; rw [antiOptBellmanQOp_eq_fun]

theorem antiOptBellmanQFun_le_policyQBellmanOp (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : Kernel S A) [IsMarkovKernel π] (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) (s : S) (a : A) :
    M.antiOptBellmanQFun γ Q (s, a) ≤ M.policyQBellmanOp γ π Q (s, a) := by
  rw [← antiOptBellmanQOp_eq_fun _ _ _ hm, policyQBellmanOp_eq_optActionVal]
  refine M.optActionVal_mono hγ (fun s' ↦ ?_) (s, a)
  rw [BoundedBorelMap.kernelCLM_apply, integral_kernel_id_prod]
  simpa [infActionMap, integral_const, Measure.real] using
    integral_mono (integrable_const (⨅ a' : A, Q (s', a')))
      (integrable_comp_prodMk_left Q s' (π s')) fun a' ↦ ciInf_le (bddBelow_prodMk Q s') a'

theorem policyQBellmanOp_le_optBellmanQFun (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    (π : Kernel S A) [IsMarkovKernel π] (Q : BoundedBorelMap (S × A) ℝ)
    (hm : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) (s : S) (a : A) :
    M.policyQBellmanOp γ π Q (s, a) ≤ M.optBellmanQFun γ Q (s, a) := by
  rw [policyQBellmanOp_eq_optActionVal, ← optBellmanQOp_eq_fun _ _ _ hm]
  refine M.optActionVal_mono hγ (fun s' ↦ ?_) (s, a)
  rw [BoundedBorelMap.kernelCLM_apply, integral_kernel_id_prod]
  simpa [supActionMap, integral_const, Measure.real] using
    integral_mono (integrable_comp_prodMk_left Q s' (π s'))
      (integrable_const (⨆ a' : A, Q (s', a'))) fun a' ↦ le_ciSup (bddAbove_prodMk Q s') a'

theorem antiOptBellmanQFun_le_optBellmanQFun (M : MeasurableMDP S A) {γ : ℝ} (hγ : 0 ≤ γ)
    (Q : BoundedBorelMap (S × A) ℝ) (hm₁ : Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hm₂ : Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) (sa : S × A) :
    M.antiOptBellmanQFun γ Q sa ≤ M.optBellmanQFun γ Q sa := by
  rw [← antiOptBellmanQOp_eq_fun _ _ _ hm₁, ← optBellmanQOp_eq_fun _ _ _ hm₂]
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine M.optActionVal_mono hγ (fun s' ↦ ?_) sa
  simp only [infActionMap, supActionMap, BoundedBorelMap.ofPointwiseBdd_apply]
  exact (ciInf_le (bddBelow_prodMk Q s') a₀).trans (le_ciSup (bddAbove_prodMk Q s') a₀)

end PointwiseExtrema

section FixedPoints

variable [Nonempty A]

theorem contractingWith_optBellmanVOp (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V)) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (fun V ↦ M.optBellmanVOp γ V (hT V)) :=
  contractingWith_bb_pointwise hγ₀ hγ₁ fun V₁ V₂ s ↦ by
    rw [optBellmanVOp_apply, optBellmanVOp_apply]; exact M.abs_optBellmanVFun_sub_le γ V₁ V₂ s

/-- Unique optimal state-value function `V^* ∈ BoundedBorelMap S ℝ` for `γ ∈ [0, 1)`. -/
def optVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V)) :
    BoundedBorelMap S ℝ :=
  (M.contractingWith_optBellmanVOp hγ₀ hγ₁ hT).fixedPoint (fun V ↦ M.optBellmanVOp γ V (hT V))

theorem optVValue_def (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V)) :
    M.optVValue hγ₀ hγ₁ hT = (M.contractingWith_optBellmanVOp hγ₀ hγ₁ hT).fixedPoint
      (fun V ↦ M.optBellmanVOp γ V (hT V)) := by rfl

@[simp, grind =]
theorem optBellmanVOp_optVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V)) :
    M.optBellmanVOp γ (M.optVValue hγ₀ hγ₁ hT) (hT (M.optVValue hγ₀ hγ₁ hT)) =
      M.optVValue hγ₀ hγ₁ hT :=
  (M.contractingWith_optBellmanVOp hγ₀ hγ₁ hT).fixedPoint_isFixedPt

theorem optVValue_unique (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    {V : BoundedBorelMap S ℝ} (hV : M.optBellmanVOp γ V (hT V) = V) :
    V = M.optVValue hγ₀ hγ₁ hT :=
  (M.contractingWith_optBellmanVOp hγ₀ hγ₁ hT).fixedPoint_unique hV

theorem contractingWith_antiOptBellmanVOp (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V)) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (fun V ↦ M.antiOptBellmanVOp γ V (hT V)) :=
  contractingWith_bb_pointwise hγ₀ hγ₁ fun V₁ V₂ s ↦ by
    rw [antiOptBellmanVOp_apply, antiOptBellmanVOp_apply]
    exact M.abs_antiOptBellmanVFun_sub_le γ V₁ V₂ s

/-- Unique anti-optimal state-value function `V_* ∈ BoundedBorelMap S ℝ` for `γ ∈ [0, 1)`. -/
def antiOptVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V)) :
    BoundedBorelMap S ℝ :=
  (M.contractingWith_antiOptBellmanVOp hγ₀ hγ₁ hT).fixedPoint
    (fun V ↦ M.antiOptBellmanVOp γ V (hT V))

theorem antiOptVValue_def (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V)) :
    M.antiOptVValue hγ₀ hγ₁ hT = (M.contractingWith_antiOptBellmanVOp hγ₀ hγ₁ hT).fixedPoint
      (fun V ↦ M.antiOptBellmanVOp γ V (hT V)) := by rfl

@[simp, grind =]
theorem antiOptBellmanVOp_antiOptVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V)) :
    M.antiOptBellmanVOp γ (M.antiOptVValue hγ₀ hγ₁ hT) (hT (M.antiOptVValue hγ₀ hγ₁ hT)) =
      M.antiOptVValue hγ₀ hγ₁ hT :=
  (M.contractingWith_antiOptBellmanVOp hγ₀ hγ₁ hT).fixedPoint_isFixedPt

theorem antiOptVValue_unique (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    {V : BoundedBorelMap S ℝ} (hV : M.antiOptBellmanVOp γ V (hT V) = V) :
    V = M.antiOptVValue hγ₀ hγ₁ hT :=
  (M.contractingWith_antiOptBellmanVOp hγ₀ hγ₁ hT).fixedPoint_unique hV

theorem antiOptVValue_le_policyVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    M.antiOptVValue hγ₀ hγ₁ hT s ≤ M.policyVValue hγ₀ hγ₁ π s := by
  refine fixedPoint_le_of_op_le_bb (M.contractingWith_antiOptBellmanVOp hγ₀ hγ₁ hT)
    (fun _ _ hV s' ↦ by
      simp only [antiOptBellmanVOp_apply]; exact M.antiOptBellmanVFun_mono hγ₀ hV s')
    (fun s' ↦ ?_) s
  rw [antiOptBellmanVOp_apply]
  exact (M.antiOptBellmanVFun_le_policyVBellmanOp γ π (M.policyVValue hγ₀ hγ₁ π) s').trans_eq
    (DFunLike.congr_fun (M.policyVBellmanOp_policyVValue hγ₀ hγ₁ π) s')

theorem policyVValue_le_optVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V))
    (π : Kernel S A) [IsMarkovKernel π] (s : S) :
    M.policyVValue hγ₀ hγ₁ π s ≤ M.optVValue hγ₀ hγ₁ hT s := by
  refine le_fixedPoint_of_le_op_bb (M.contractingWith_optBellmanVOp hγ₀ hγ₁ hT)
    (fun _ _ hV s' ↦ by simp only [optBellmanVOp_apply]; exact M.optBellmanVFun_mono hγ₀ hV s')
    (fun s' ↦ ?_) s
  rw [optBellmanVOp_apply]
  exact (DFunLike.congr_fun (M.policyVBellmanOp_policyVValue hγ₀ hγ₁ π) s').symm.trans_le
    (M.policyVBellmanOp_le_optBellmanVFun γ π (M.policyVValue hγ₀ hγ₁ π) s')

theorem antiOptVValue_le_optVValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT_inf : ∀ V : BoundedBorelMap S ℝ, Measurable (M.antiOptBellmanVFun γ V))
    (hT_sup : ∀ V : BoundedBorelMap S ℝ, Measurable (M.optBellmanVFun γ V)) (s : S) :
    M.antiOptVValue hγ₀ hγ₁ hT_inf s ≤ M.optVValue hγ₀ hγ₁ hT_sup s := by
  refine fixedPoint_le_of_op_le_bb (M.contractingWith_antiOptBellmanVOp hγ₀ hγ₁ hT_inf)
    (fun _ _ hV s' ↦ by
      simp only [antiOptBellmanVOp_apply]; exact M.antiOptBellmanVFun_mono hγ₀ hV s')
    (fun s' ↦ ?_) s
  rw [antiOptBellmanVOp_apply]
  refine (M.antiOptBellmanVFun_le_optBellmanVFun γ (M.optVValue hγ₀ hγ₁ hT_sup) s').trans_eq ?_
  have hfix := DFunLike.congr_fun (M.optBellmanVOp_optVValue hγ₀ hγ₁ hT_sup) s'
  rwa [optBellmanVOp_apply] at hfix

theorem contractingWith_optBellmanQOp (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ,
      Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (fun Q ↦ M.optBellmanQOp γ Q (hQ Q)) :=
  contractingWith_bb_pointwise hγ₀ hγ₁ fun Q₁ Q₂ sa ↦ by
    rw [optBellmanQOp_eq_fun, optBellmanQOp_eq_fun]
    exact M.abs_optBellmanQFun_sub_le γ (hQ Q₁) (hQ Q₂) sa

/-- Unique optimal action-value function `Q^* ∈ BoundedBorelMap (S × A) ℝ` for `γ ∈ [0, 1)`. -/
def optQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) :
    BoundedBorelMap (S × A) ℝ :=
  (M.contractingWith_optBellmanQOp hγ₀ hγ₁ hQ).fixedPoint (fun Q ↦ M.optBellmanQOp γ Q (hQ Q))

theorem optQValue_def (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) :
    M.optQValue hγ₀ hγ₁ hQ = (M.contractingWith_optBellmanQOp hγ₀ hγ₁ hQ).fixedPoint
      (fun Q ↦ M.optBellmanQOp γ Q (hQ Q)) := by rfl

@[simp, grind =]
theorem optBellmanQOp_optQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a'))) :
    M.optBellmanQOp γ (M.optQValue hγ₀ hγ₁ hQ) (hQ (M.optQValue hγ₀ hγ₁ hQ)) =
      M.optQValue hγ₀ hγ₁ hQ :=
  (M.contractingWith_optBellmanQOp hγ₀ hγ₁ hQ).fixedPoint_isFixedPt

theorem optQValue_unique (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    {Q : BoundedBorelMap (S × A) ℝ} (hfix : M.optBellmanQOp γ Q (hQ Q) = Q) :
    Q = M.optQValue hγ₀ hγ₁ hQ :=
  (M.contractingWith_optBellmanQOp hγ₀ hγ₁ hQ).fixedPoint_unique hfix

theorem contractingWith_antiOptBellmanQOp (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ,
      Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (fun Q ↦ M.antiOptBellmanQOp γ Q (hQ Q)) :=
  contractingWith_bb_pointwise hγ₀ hγ₁ fun Q₁ Q₂ sa ↦ by
    rw [antiOptBellmanQOp_eq_fun, antiOptBellmanQOp_eq_fun]
    exact M.abs_antiOptBellmanQFun_sub_le γ (hQ Q₁) (hQ Q₂) sa

/-- Unique anti-optimal action-value function `Q_* ∈ BoundedBorelMap (S × A) ℝ`. -/
def antiOptQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) :
    BoundedBorelMap (S × A) ℝ :=
  (M.contractingWith_antiOptBellmanQOp hγ₀ hγ₁ hQ).fixedPoint
    (fun Q ↦ M.antiOptBellmanQOp γ Q (hQ Q))

theorem antiOptQValue_def (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) :
    M.antiOptQValue hγ₀ hγ₁ hQ = (M.contractingWith_antiOptBellmanQOp hγ₀ hγ₁ hQ).fixedPoint
      (fun Q ↦ M.antiOptBellmanQOp γ Q (hQ Q)) := by rfl

@[simp, grind =]
theorem antiOptBellmanQOp_antiOptQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ,
      Measurable (fun s' ↦ ⨅ a' : A, Q (s', a'))) :
    M.antiOptBellmanQOp γ (M.antiOptQValue hγ₀ hγ₁ hQ) (hQ (M.antiOptQValue hγ₀ hγ₁ hQ)) =
      M.antiOptQValue hγ₀ hγ₁ hQ :=
  (M.contractingWith_antiOptBellmanQOp hγ₀ hγ₁ hQ).fixedPoint_isFixedPt

theorem antiOptQValue_unique (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    {Q : BoundedBorelMap (S × A) ℝ} (hfix : M.antiOptBellmanQOp γ Q (hQ Q) = Q) :
    Q = M.antiOptQValue hγ₀ hγ₁ hQ :=
  (M.contractingWith_antiOptBellmanQOp hγ₀ hγ₁ hQ).fixedPoint_unique hfix

theorem antiOptQValue_le_policyQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ,
      Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (π : Kernel S A) [IsMarkovKernel π] (sa : S × A) :
    M.antiOptQValue hγ₀ hγ₁ hQ sa ≤ M.policyQValue hγ₀ hγ₁ π sa := by
  refine fixedPoint_le_of_op_le_bb (M.contractingWith_antiOptBellmanQOp hγ₀ hγ₁ hQ)
    (fun Q₁ Q₂ hle x ↦ by
      rw [antiOptBellmanQOp_eq_fun, antiOptBellmanQOp_eq_fun]
      exact M.antiOptBellmanQFun_mono hγ₀ (hQ Q₁) (hQ Q₂) hle x) (fun x ↦ ?_) sa
  rw [antiOptBellmanQOp_eq_fun]
  exact (M.antiOptBellmanQFun_le_policyQBellmanOp hγ₀ π (M.policyQValue hγ₀ hγ₁ π)
    (hQ (M.policyQValue hγ₀ hγ₁ π)) x.1 x.2).trans_eq
    (DFunLike.congr_fun (M.policyQBellmanOp_policyQValue hγ₀ hγ₁ π) x)

theorem policyQValue_le_optQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (π : Kernel S A) [IsMarkovKernel π] (sa : S × A) :
    M.policyQValue hγ₀ hγ₁ π sa ≤ M.optQValue hγ₀ hγ₁ hQ sa := by
  refine le_fixedPoint_of_le_op_bb (M.contractingWith_optBellmanQOp hγ₀ hγ₁ hQ)
    (fun Q₁ Q₂ hle x ↦ by
      rw [optBellmanQOp_eq_fun, optBellmanQOp_eq_fun]
      exact M.optBellmanQFun_mono hγ₀ (hQ Q₁) (hQ Q₂) hle x) (fun x ↦ ?_) sa
  rw [optBellmanQOp_eq_fun]
  exact (DFunLike.congr_fun (M.policyQBellmanOp_policyQValue hγ₀ hγ₁ π) x).symm.trans_le
    (M.policyQBellmanOp_le_optBellmanQFun hγ₀ π (M.policyQValue hγ₀ hγ₁ π)
      (hQ (M.policyQValue hγ₀ hγ₁ π)) x.1 x.2)

theorem antiOptQValue_le_optQValue (M : MeasurableMDP S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hQ_inf : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨅ a' : A, Q (s', a')))
    (hQ_sup : ∀ Q : BoundedBorelMap (S × A) ℝ, Measurable (fun s' ↦ ⨆ a' : A, Q (s', a')))
    (sa : S × A) : M.antiOptQValue hγ₀ hγ₁ hQ_inf sa ≤ M.optQValue hγ₀ hγ₁ hQ_sup sa := by
  refine fixedPoint_le_of_op_le_bb (M.contractingWith_antiOptBellmanQOp hγ₀ hγ₁ hQ_inf)
    (fun Q₁ Q₂ hle x ↦ by
      rw [antiOptBellmanQOp_eq_fun, antiOptBellmanQOp_eq_fun]
      exact M.antiOptBellmanQFun_mono hγ₀ (hQ_inf Q₁) (hQ_inf Q₂) hle x) (fun x ↦ ?_) sa
  rw [antiOptBellmanQOp_eq_fun]
  refine (M.antiOptBellmanQFun_le_optBellmanQFun hγ₀ (M.optQValue hγ₀ hγ₁ hQ_sup)
    (hQ_inf (M.optQValue hγ₀ hγ₁ hQ_sup)) (hQ_sup (M.optQValue hγ₀ hγ₁ hQ_sup)) x).trans_eq ?_
  have hfix := DFunLike.congr_fun (M.optBellmanQOp_optQValue hγ₀ hγ₁ hQ_sup) x
  rwa [optBellmanQOp_eq_fun] at hfix

end FixedPoints

end OptAndAntiOpt

section FiniteBridge

private lemma iSup_eq_sup'_univ {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (⨆ a : A, f a) = Finset.univ.sup' Finset.univ_nonempty f :=
  le_antisymm (ciSup_le fun a ↦ Finset.le_sup' f (Finset.mem_univ a))
    (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ le_ciSup (Finite.bddAbove_range f) a)

private def ofFiniteMap {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (f : X → ℝ) : BoundedBorelMap X ℝ :=
  BoundedBorelMap.ofPointwiseBdd f Measurable.of_discrete
    ⟨∑ x : X, |f x|, fun x ↦
      Finset.single_le_sum (f := fun y : X ↦ |f y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)⟩

private lemma ofFiniteMap_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (f : X → ℝ) (x : X) : ofFiniteMap f x = f x :=
  BoundedBorelMap.ofPointwiseBdd_apply f Measurable.of_discrete _ x

section FiniteMDPBridge

variable {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Canonical embedding of a finite-state `PMF`-based MDP `(P, r)` into `MeasurableMDP S A`. -/
def ofFinite : MeasurableMDP S A where
  transition := Kernel.ofPMF (fun sa ↦ P sa.1 sa.2)
  transition_markov := inferInstance
  reward := ofFiniteMap (fun sa ↦ r sa.1 sa.2)

@[simp]
theorem ofFinite_transition_apply (sa : S × A) :
    (ofFinite P r).transition sa = (P sa.1 sa.2).toMeasure :=
  Kernel.ofPMF_apply _ sa

@[simp]
theorem ofFinite_reward_apply (sa : S × A) : (ofFinite P r).reward sa = r sa.1 sa.2 :=
  ofFiniteMap_apply _ sa

theorem ofFinite_policyVBellmanOp (γ : ℝ) (π : S → PMF A) (V : BoundedBorelMap S ℝ) (s : S) :
    (ofFinite P r).policyVBellmanOp γ (Kernel.ofPMF π) V s =
      randPolicyBellmanOp P r γ π V s := by
  rw [policyVBellmanOp_apply, randPolicyBellmanOp_apply]
  simp only [ofFinite_transition_apply, ofFinite_reward_apply, Kernel.ofPMF_apply,
    PMF.integral_eq_sum, smul_eq_mul, bellmanActionVal_def]

theorem ofFinite_policyQBellmanOp (γ : ℝ) (π : S → PMF A) (Q : BoundedBorelMap (S × A) ℝ)
    (s : S) (a : A) :
    (ofFinite P r).policyQBellmanOp γ (Kernel.ofPMF π) Q (s, a) =
      randPolicyQBellmanOp P r γ π Q (s, a) := by
  rw [policyQBellmanOp_apply, randPolicyQBellmanOp_apply]
  simp only [ofFinite_transition_apply, ofFinite_reward_apply, Kernel.ofPMF_apply,
    PMF.integral_eq_sum, smul_eq_mul, bellmanActionVal_def]

theorem ofFinite_optBellmanVFun [Nonempty A] (γ : ℝ) (V : BoundedBorelMap S ℝ) (s : S) :
    (ofFinite P r).optBellmanVFun γ V s = optBellmanOp P r γ V s := by
  rw [optBellmanVFun_def, optBellmanOp_apply, iSup_eq_sup'_univ]
  congr 1; ext a
  simp only [optActionVal_apply, ofFinite_transition_apply, ofFinite_reward_apply,
    PMF.integral_eq_sum, smul_eq_mul, bellmanActionVal_def]

theorem ofFinite_optBellmanQFun [Nonempty A] (γ : ℝ) (Q : BoundedBorelMap (S × A) ℝ)
    (s : S) (a : A) : (ofFinite P r).optBellmanQFun γ Q (s, a) = optQBellmanOp P r γ Q (s, a) := by
  rw [optBellmanQFun_def, optQBellmanOp_apply]
  simp only [ofFinite_transition_apply, ofFinite_reward_apply, PMF.integral_eq_sum, smul_eq_mul,
    bellmanActionVal_def, iSup_eq_sup'_univ]

theorem ofFinite_policyVValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    (ofFinite P r).policyVValue hγ₀ hγ₁ (Kernel.ofPMF π) s =
      randPolicyValue P r hγ₀ hγ₁ π s := by
  let V := ofFiniteMap (randPolicyValue P r hγ₀ hγ₁ π)
  have hfix : (ofFinite P r).policyVBellmanOp γ (Kernel.ofPMF π) V = V := by
    ext x; rw [ofFinite_policyVBellmanOp]
    have hcoe : (⇑V : S → ℝ) = randPolicyValue P r hγ₀ hγ₁ π := funext (ofFiniteMap_apply _)
    rw [hcoe]; exact congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) x
  simpa [V, ofFiniteMap_apply] using
    (DFunLike.congr_fun ((ofFinite P r).policyVValue_unique hγ₀ hγ₁ (Kernel.ofPMF π) hfix) s).symm

theorem ofFinite_policyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    (ofFinite P r).policyQValue hγ₀ hγ₁ (Kernel.ofPMF π) (s, a) =
      randPolicyQValue P r hγ₀ hγ₁ π (s, a) := by
  let Q := ofFiniteMap (randPolicyQValue P r hγ₀ hγ₁ π)
  have hfix : (ofFinite P r).policyQBellmanOp γ (Kernel.ofPMF π) Q = Q := by
    ext ⟨x, b⟩; rw [ofFinite_policyQBellmanOp]
    have hcoe : (⇑Q : S × A → ℝ) = randPolicyQValue P r hγ₀ hγ₁ π := funext (ofFiniteMap_apply _)
    rw [hcoe]; exact congr_fun (randPolicyQBellmanOp_randPolicyQValue P r hγ₀ hγ₁ π) (x, b)
  simpa [Q, ofFiniteMap_apply] using
    (DFunLike.congr_fun
      ((ofFinite P r).policyQValue_unique hγ₀ hγ₁ (Kernel.ofPMF π) hfix) (s, a)).symm

theorem ofFinite_optVValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (ofFinite P r).optVValue hγ₀ hγ₁ (fun _ ↦ Measurable.of_discrete) s =
      optValue P r hγ₀ hγ₁ s := by
  let V := ofFiniteMap (optValue P r hγ₀ hγ₁)
  have hfix : (ofFinite P r).optBellmanVOp γ V Measurable.of_discrete = V := by
    ext x; rw [optBellmanVOp_apply, ofFinite_optBellmanVFun]
    have hcoe : (⇑V : S → ℝ) = optValue P r hγ₀ hγ₁ := funext (ofFiniteMap_apply _)
    rw [hcoe]; exact congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁) x
  simpa [V, ofFiniteMap_apply] using (DFunLike.congr_fun
    ((ofFinite P r).optVValue_unique hγ₀ hγ₁ (fun _ ↦ Measurable.of_discrete) hfix) s).symm

theorem ofFinite_optQValue [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    (ofFinite P r).optQValue hγ₀ hγ₁ (fun _ ↦ Measurable.of_discrete) (s, a) =
      _root_.ProbabilityTheory.optQValue P r hγ₀ hγ₁ (s, a) := by
  let Q := ofFiniteMap (_root_.ProbabilityTheory.optQValue P r hγ₀ hγ₁)
  have hfix : (ofFinite P r).optBellmanQOp γ Q Measurable.of_discrete = Q := by
    ext ⟨x, b⟩; rw [optBellmanQOp_eq_fun, ofFinite_optBellmanQFun]
    have hcoe : (⇑Q : S × A → ℝ) = _root_.ProbabilityTheory.optQValue P r hγ₀ hγ₁ :=
      funext (ofFiniteMap_apply _)
    rw [hcoe]; exact congr_fun (optQBellmanOp_optQValue P r hγ₀ hγ₁) (x, b)
  simpa [Q, ofFiniteMap_apply] using (DFunLike.congr_fun
    ((ofFinite P r).optQValue_unique hγ₀ hγ₁ (fun _ ↦ Measurable.of_discrete) hfix) (s, a)).symm

end FiniteMDPBridge

end FiniteBridge

section Witnesses

private lemma bddAbove_one_sub_inv_nat : BddAbove (Set.range fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) :=
  ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ by linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ k + 1)]⟩

private lemma bddBelow_one_sub_inv_nat : BddBelow (Set.range fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) :=
  ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ by
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith⟩

/-- Infinite-action uncountable-state non-vacuity witness on `(ℝ, ℕ)` realizing distinct
`antiOptVValue`, `policyVValue`, `optVValue`, `antiOptQValue`, `policyQValue`, and `optQValue`. -/
theorem exists_measurableMDP_nat_witness :
    ∃ (M : MeasurableMDP ℝ ℕ) (π : Kernel ℝ ℕ) (hπ : IsMarkovKernel π)
      (hT_inf : ∀ V : BoundedBorelMap ℝ ℝ, Measurable (M.antiOptBellmanVFun (1 / 2) V))
      (hT_sup : ∀ V : BoundedBorelMap ℝ ℝ, Measurable (M.optBellmanVFun (1 / 2) V))
      (hQ_inf : ∀ Q : BoundedBorelMap (ℝ × ℕ) ℝ, Measurable (fun s' ↦ ⨅ a' : ℕ, Q (s', a')))
      (hQ_sup : ∀ Q : BoundedBorelMap (ℝ × ℕ) ℝ, Measurable (fun s' ↦ ⨆ a' : ℕ, Q (s', a'))),
      have : IsMarkovKernel π := hπ
      M.antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf 0 = 0 ∧
      M.policyVValue (γ := 1 / 2) (by norm_num) (by norm_num) π 0 = 1 / 2 ∧
      M.optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup 0 = 2 ∧
      M.antiOptQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_inf (0, 0) = 0 ∧
      M.policyQValue (γ := 1 / 2) (by norm_num) (by norm_num) π (0, 0) = 1 / 4 ∧
      M.optQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_sup (0, 0) = 1 := by
  have hm_rew : Measurable (fun p : ℝ × ℕ ↦ Real.sin p.1 + (1 - 1 / ((p.2 : ℝ) + 1))) :=
    (Real.continuous_sin.measurable.comp measurable_fst).add
      (measurable_const.sub (measurable_const.div ((measurable_from_top.comp
        measurable_snd).add measurable_const)))
  have hrew_bdd : ∃ B : ℝ, ∀ p : ℝ × ℕ,
      |Real.sin p.1 + (1 - 1 / ((p.2 : ℝ) + 1))| ≤ B := ⟨2, fun p ↦ by
    have h1 := Real.abs_sin_le_one p.1; have h0 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg p.2
    have hd₀ : 0 ≤ 1 / ((p.2 : ℝ) + 1) := by positivity
    have hd₁ : 1 / ((p.2 : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |1 - 1 / ((p.2 : ℝ) + 1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [abs_add_le (Real.sin p.1) (1 - 1 / ((p.2 : ℝ) + 1))]⟩
  let M : MeasurableMDP ℝ ℕ :=
    { transition := Kernel.deterministic (fun p : ℝ × ℕ ↦ p.1 / 2) (measurable_fst.div_const 2)
      transition_markov := inferInstance
      reward := BoundedBorelMap.ofPointwiseBdd _ hm_rew hrew_bdd }
  let μ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  let π : Kernel ℝ ℕ := Kernel.const ℝ μ
  have hπ : IsMarkovKernel π := ⟨fun _ ↦ hμ⟩
  let hT_inf := fun V ↦ M.measurable_antiOptBellmanVFun_of_countable (1 / 2) V
  let hT_sup := fun V ↦ M.measurable_optBellmanVFun_of_countable (1 / 2) V
  let hQ_inf := fun Q : BoundedBorelMap (ℝ × ℕ) ℝ ↦ measurable_iInf_action_of_countable Q
  let hQ_sup := fun Q : BoundedBorelMap (ℝ × ℕ) ℝ ↦ measurable_iSup_action_of_countable Q
  refine ⟨M, π, hπ, hT_inf, hT_sup, hQ_inf, hQ_sup, ?_⟩
  have htrans0 : ∀ n : ℕ, M.transition (0, n) = Measure.dirac 0 := fun n ↦ by
    simp [M, Kernel.deterministic_apply]
  have hrew0 : ∀ n : ℕ, M.reward (0, n) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
    simp [M, BoundedBorelMap.ofPointwiseBdd_apply]
  have hsup_frac : (⨆ n : ℕ, (1 - 1 / ((n : ℝ) + 1))) = 1 :=
    le_antisymm
      (ciSup_le fun n ↦ by linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < n + 1)])
      (le_of_forall_pos_lt_add fun ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hlt : 1 - ε < 1 - 1 / ((n : ℝ) + 1) := by linarith
        linarith [hlt.trans_le (le_ciSup bddAbove_one_sub_inv_nat n)])
  have hinf_frac : (⨅ n : ℕ, (1 - 1 / ((n : ℝ) + 1))) = 0 :=
    le_antisymm ((ciInf_le bddBelow_one_sub_inv_nat 0).trans_eq (by norm_num))
      (le_ciInf fun n ↦ by
        have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)
  have hint_μ : ∀ f : BoundedBorelMap (ℝ × ℕ) ℝ,
      ∫ a, f (0, a) ∂μ = 1 / 2 * f (0, 0) + 1 / 2 * f (0, 1) := fun f ↦ by
    have hf0 := integrable_comp_prodMk_left f 0 (Measure.dirac 0)
    have hf1 := integrable_comp_prodMk_left f 0 (Measure.dirac 1)
    have hm : StronglyMeasurable (fun a : ℕ ↦ f (0, a)) :=
      (f.measurable.comp measurable_prodMk_left).stronglyMeasurable
    rw [integral_add_measure (hf0.smul_measure (by norm_num)) (hf1.smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' (fun a ↦ f (0, a)) 0 hm, integral_dirac' (fun a ↦ f (0, a)) 1 hm]
    norm_num [ENNReal.toReal_div]
  have hstep : ∀ V : BoundedBorelMap ℝ ℝ, (fun n : ℕ ↦ M.optActionVal (1 / 2) V (0, n)) =
      fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) + 1 / 2 * V 0 := fun V ↦ funext fun n ↦ by
    rw [optActionVal_apply, hrew0, htrans0,
      integral_dirac' V (0 : ℝ) V.measurable.stronglyMeasurable]
  have hv_inf : M.antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf 0 = 0 := by
    let V := M.antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf
    have hfix := DFunLike.congr_fun
      (M.antiOptBellmanVOp_antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf) 0
    rw [antiOptBellmanVOp_apply, antiOptBellmanVFun_def, hstep V,
      iInf_add_const bddBelow_one_sub_inv_nat, hinf_frac, zero_add] at hfix
    change V 0 = 0; linarith
  have hv_sup : M.optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup 0 = 2 := by
    let V := M.optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup
    have hfix := DFunLike.congr_fun
      (M.optBellmanVOp_optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup) 0
    rw [optBellmanVOp_apply, optBellmanVFun_def, hstep V,
      iSup_add_const bddAbove_one_sub_inv_nat, hsup_frac] at hfix
    change V 0 = 2; linarith
  have hv_pi : M.policyVValue (γ := 1 / 2) (by norm_num) (by norm_num) π 0 = 1 / 2 := by
    let V := M.policyVValue (γ := 1 / 2) (by norm_num) (by norm_num) π
    have hfix := DFunLike.congr_fun
      (M.policyVBellmanOp_policyVValue (γ := 1 / 2) (by norm_num) (by norm_num) π) 0
    have hrew : (fun a ↦ M.reward (0, a) + 1 / 2 * ∫ s', V s' ∂(M.transition (0, a))) =
        fun a ↦ M.optActionVal (1 / 2) V (0, a) := funext fun a ↦ (optActionVal_apply _ _ _ _).symm
    rw [policyVBellmanOp_apply, hrew, show π 0 = μ from rfl, hint_μ,
      congr_fun (hstep V) 0, congr_fun (hstep V) 1] at hfix
    change V 0 = 1 / 2; norm_num at hfix; linarith
  have hq_inf : M.antiOptQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_inf (0, 0) = 0 := by
    let Q := M.antiOptQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_inf
    have hfix : ∀ n : ℕ, Q (0, n) =
        (1 - 1 / ((n : ℝ) + 1)) + 1 / 2 * ⨅ a' : ℕ, Q (0, a') := fun n ↦ by
      have h := DFunLike.congr_fun
        (M.antiOptBellmanQOp_antiOptQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_inf) (0, n)
      rw [antiOptBellmanQOp_apply, hrew0, htrans0,
        integral_dirac' _ (0 : ℝ) (hQ_inf Q).stronglyMeasurable] at h; exact h.symm
    have hinf_eq : (⨅ n : ℕ, Q (0, n)) = 1 / 2 * ⨅ a' : ℕ, Q (0, a') := by
      conv_lhs => rw [funext hfix, iInf_add_const bddBelow_one_sub_inv_nat, hinf_frac, zero_add]
    have hm0 : (⨅ a' : ℕ, Q (0, a')) = 0 := by linarith
    have h0 := hfix 0; rw [hm0] at h0; norm_num at h0; exact h0
  have hq_sup : M.optQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_sup (0, 0) = 1 := by
    let Q := M.optQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_sup
    have hfix : ∀ n : ℕ, Q (0, n) =
        (1 - 1 / ((n : ℝ) + 1)) + 1 / 2 * ⨆ a' : ℕ, Q (0, a') := fun n ↦ by
      have h := DFunLike.congr_fun
        (M.optBellmanQOp_optQValue (γ := 1 / 2) (by norm_num) (by norm_num) hQ_sup) (0, n)
      rw [optBellmanQOp_apply, hrew0, htrans0,
        integral_dirac' _ (0 : ℝ) (hQ_sup Q).stronglyMeasurable] at h; exact h.symm
    have hsup_eq : (⨆ n : ℕ, Q (0, n)) = 1 + 1 / 2 * ⨆ a' : ℕ, Q (0, a') := by
      conv_lhs => rw [funext hfix, iSup_add_const bddAbove_one_sub_inv_nat, hsup_frac]
    have hm2 : (⨆ a' : ℕ, Q (0, a')) = 2 := by linarith
    have h0 := hfix 0; rw [hm2] at h0; norm_num at h0; exact h0
  have hq_pi : M.policyQValue (γ := 1 / 2) (by norm_num) (by norm_num) π (0, 0) = 1 / 4 := by
    let Q := M.policyQValue (γ := 1 / 2) (by norm_num) (by norm_num) π
    have hfix : ∀ n : ℕ, Q (0, n) =
        (1 - 1 / ((n : ℝ) + 1)) + 1 / 2 * (1 / 2 * Q (0, 0) + 1 / 2 * Q (0, 1)) := fun n ↦ by
      have h := DFunLike.congr_fun
        (M.policyQBellmanOp_policyQValue (γ := 1 / 2) (by norm_num) (by norm_num) π) (0, n)
      rw [policyQBellmanOp_apply, hrew0, htrans0] at h
      have heq : (fun s' ↦ ∫ a', Q (s', a') ∂(π s')) =
          ⇑(BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) Q) := by
        ext s'; rw [BoundedBorelMap.kernelCLM_apply, integral_kernel_id_prod]
      have hm := (BoundedBorelMap.kernelCLM (Kernel.id ×ₖ π) Q).measurable.stronglyMeasurable
      rw [heq, integral_dirac' _ (0 : ℝ) hm, BoundedBorelMap.kernelCLM_apply,
        integral_kernel_id_prod, show π 0 = μ from rfl, hint_μ Q] at h; exact h.symm
    have h0 := hfix 0; have h1 := hfix 1; norm_num at h0 h1; linarith
  exact ⟨hv_inf, hv_pi, hv_sup, hq_inf, hq_pi, hq_sup⟩

/-- Uncountable-state and uncountable-action non-vacuity witness on `(ℝ, ℝ)` with global
measurability of `optBellmanVFun` and `antiOptBellmanVFun` and distinct fixed points at `0`. -/
theorem exists_measurableMDP_real_witness :
    ∃ (M : MeasurableMDP ℝ ℝ)
      (hT_inf : ∀ V : BoundedBorelMap ℝ ℝ, Measurable (M.antiOptBellmanVFun (1 / 2) V))
      (hT_sup : ∀ V : BoundedBorelMap ℝ ℝ, Measurable (M.optBellmanVFun (1 / 2) V)),
      M.antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf 0 = -2 ∧
      M.optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup 0 = 2 := by
  have hm_rew : Measurable (fun p : ℝ × ℝ ↦ Real.sin p.1 + Real.cos p.2) :=
    (Real.continuous_sin.measurable.comp measurable_fst).add
      (Real.continuous_cos.measurable.comp measurable_snd)
  have hrew_bdd : ∃ B : ℝ, ∀ p : ℝ × ℝ, |Real.sin p.1 + Real.cos p.2| ≤ B := ⟨2, fun p ↦ by
    have h1 := Real.abs_sin_le_one p.1; have h2 := Real.abs_cos_le_one p.2
    linarith [abs_add_le (Real.sin p.1) (Real.cos p.2)]⟩
  let M : MeasurableMDP ℝ ℝ :=
    { transition := Kernel.deterministic (fun p : ℝ × ℝ ↦ p.1 / 2) (measurable_fst.div_const 2)
      transition_markov := inferInstance
      reward := BoundedBorelMap.ofPointwiseBdd _ hm_rew hrew_bdd }
  have hcos_sup : (⨆ a : ℝ, Real.cos a) = 1 :=
    le_antisymm (ciSup_le Real.cos_le_one)
      (Real.cos_zero ▸ le_ciSup ⟨1, fun _ ⟨a, ha⟩ ↦ ha ▸ Real.cos_le_one a⟩ 0)
  have hcos_inf : (⨅ a : ℝ, Real.cos a) = -1 :=
    le_antisymm (Real.cos_pi ▸ ciInf_le ⟨-1, fun _ ⟨a, ha⟩ ↦ ha ▸ Real.neg_one_le_cos a⟩ Real.pi)
      (le_ciInf Real.neg_one_le_cos)
  have hact : ∀ (V : BoundedBorelMap ℝ ℝ) (s a : ℝ),
      M.optActionVal (1 / 2) V (s, a) = Real.cos a + (Real.sin s + 1 / 2 * V (s / 2)) :=
    fun V s a ↦ by
      rw [optActionVal_apply]
      simp only [M, BoundedBorelMap.ofPointwiseBdd_apply, Kernel.deterministic_apply]
      rw [integral_dirac' V (s / 2) V.measurable.stronglyMeasurable]; ring
  have hopt_eq : ∀ V : BoundedBorelMap ℝ ℝ,
      M.optBellmanVFun (1 / 2) V = fun s ↦ 1 + (Real.sin s + 1 / 2 * V (s / 2)) := fun V ↦ by
    ext s; rw [optBellmanVFun_def]; simp_rw [hact V s]
    rw [iSup_add_const ⟨1, fun _ ⟨a, ha⟩ ↦ ha ▸ Real.cos_le_one a⟩, hcos_sup]
  have hanti_eq : ∀ V : BoundedBorelMap ℝ ℝ,
      M.antiOptBellmanVFun (1 / 2) V = fun s ↦ -1 + (Real.sin s + 1 / 2 * V (s / 2)) := fun V ↦ by
    ext s; rw [antiOptBellmanVFun_def]; simp_rw [hact V s]
    rw [iInf_add_const ⟨-1, fun _ ⟨a, ha⟩ ↦ ha ▸ Real.neg_one_le_cos a⟩, hcos_inf]
  have hT_sup : ∀ V : BoundedBorelMap ℝ ℝ, Measurable (M.optBellmanVFun (1 / 2) V) := fun V ↦ by
    rw [hopt_eq V]
    exact measurable_const.add (Real.continuous_sin.measurable.add
      (measurable_const.mul (V.measurable.comp (measurable_id.div_const 2))))
  have hT_inf : ∀ V : BoundedBorelMap ℝ ℝ, Measurable (M.antiOptBellmanVFun (1 / 2) V) :=
    fun V ↦ by
      rw [hanti_eq V]
      exact measurable_const.add (Real.continuous_sin.measurable.add
        (measurable_const.mul (V.measurable.comp (measurable_id.div_const 2))))
  refine ⟨M, hT_inf, hT_sup, ?_, ?_⟩
  · have hfix := DFunLike.congr_fun
      (M.antiOptBellmanVOp_antiOptVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_inf) 0
    rw [antiOptBellmanVOp_apply, hanti_eq] at hfix
    norm_num [Real.sin_zero] at hfix; linarith
  · have hfix := DFunLike.congr_fun
      (M.optBellmanVOp_optVValue (γ := 1 / 2) (by norm_num) (by norm_num) hT_sup) 0
    rw [optBellmanVOp_apply, hopt_eq] at hfix
    norm_num [Real.sin_zero] at hfix; linarith

end Witnesses

end MeasurableMDP

end ProbabilityTheory
