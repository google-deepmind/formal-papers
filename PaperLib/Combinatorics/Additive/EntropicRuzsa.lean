module

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.InformationTheory.Coding.SubspaceCode
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.FieldTheory.Finiteness
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropic Ruzsa Distance and Discrete Base-2 Information Calculus

Discrete base-2 Shannon entropy calculus for finite PMFs and Tao's entropic Ruzsa distance with
conditional variants on finite commutative groups (Tao, *Sumset and inverse sumset theory for
Shannon entropy*, Combin. Probab. Comput. 19 (2010), 603–639; Gowers–Green–Manners–Tao, *On a
conjecture of Marton*, Ann. of Math. 201(2) (2025), 515–549).

The core PMF convolution, uniform finset, Kullback–Leibler divergence, natural-log entropic Ruzsa
distance, and discrete base-2 conditional entropy carriers are factored onto the canonical
definitions in `PaperLib.Combinatorics.Additive.EntropicRuzsaDistance` (`PMF.uniformFinset`,
`PMF.addConv`, `PMF.subConv`, `InformationTheory.pmfKLDiv`, `InformationTheory.entropicRuzsaDist`)
and `PaperLib.InformationTheory.Entropy.DiscreteBits` (`InformationTheory.pmfCondEntropyReal`,
`InformationTheory.condMutualInfoRVBits`), exposing base-2 scaling wrappers and conditional
entropic Ruzsa distance APIs.

## Main declarations

* Base-2 information calculus: `Additive.pmfCondEnt`, `Additive.pmfMutualInfo`,
  `Additive.pmfCondMutualInfo`, `Additive.pmfEntropyBase_two_submodular`,
  `Additive.pmfEntropyBase_two_submodular_of_eq`.
* Subgroup laws & convolutions: `Additive.uniformSubgroupPMF`, `Additive.pmfConvSub`,
  `Additive.pmfConvAdd`, `Additive.pmfConvSub_uniformSubgroupPMF`.
* Entropic Ruzsa distance: `Additive.ruzsaDist`, `Additive.ruzsaDist_comm`,
  `Additive.abs_sub_entropy_div_two_le_ruzsaDist`, `Additive.ruzsaDist_nonneg`,
  `Additive.ruzsaDist_triangle`, `Additive.ruzsaDist_convAdd_sub_le`,
  `Additive.ruzsaDist_eq_zero_iff`, `Additive.ruzsaDist_uniformSubgroupPMF`,
  `Additive.ruzsaDist_uniformSubmodule_zmod_two_eq_half_subspaceDist`.
* Conditional Ruzsa distances: `Additive.condRuzsaDist`, `Additive.condRuzsaDistLeft`,
  `Additive.condRuzsaDistRight`, `Additive.sameCondRuzsaDist`, `Additive.condRuzsaDistLeft_sub_le`,
  `Additive.sum_fiberCond_condRuzsaDistLeft`.

## References

* Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, Maryna Viazovska, *Polynomial Freiman-Ruzsa,
  Reed-Muller codes and Shannon capacity*, arXiv:2411.13493 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory

namespace Additive

/-! ### 1. Base-2 PMF entropy, conditional entropy, and mutual information -/

section BaseTwoEntropy

variable {α β γ δ : Type*}

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two

private lemma pmf_map_apply_eq_of_equiv (p : PMF α) (e : α ≃ β) (y : β) :
    p.map e y = p (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)
    (fun x hx ↦ by have hne : y ≠ e x := fun h ↦ hx (by simp [h]); simp [hne])]; simp

private lemma pmf_fiberCond_map_fst_apply (ρ : PMF (α × β)) (b : β) (hb : ρ.map Prod.snd b ≠ 0)
    (a : α) : (ρ.fiberCond Prod.snd b hb).map Prod.fst a = ρ (a, b) * (ρ.map Prod.snd b)⁻¹ := by
  rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single a
    (fun _ ha' ↦ tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha']),
    tsum_eq_single b (fun _ hb' ↦ by simp [PMF.fiberCond_apply, hb'])]
  simp [PMF.fiberCond_apply]

/-- Base-2 PMF entropy equals natural-log Shannon entropy divided by $\log 2$. -/
theorem pmfEntropyBase_two_eq_div_log [Fintype α] (p : PMF α) :
    pmfEntropyBase 2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def]; norm_num

private lemma pmfEntropyBase_two_eq_pmfEntropy_div_log [Fintype α] (p : PMF α) :
    pmfEntropyBase 2 p = pmfEntropy p / Real.log 2 := by
  rw [pmfEntropyBase_two_eq_div_log, pmfEntropy_eq_pmfShannonEntropyReal]

/-- Data processing for base-2 PMF entropy: $H_2(f_\# p) \le H_2(p)$. -/
theorem pmfEntropyBase_two_map_le [Fintype α] [Fintype β] (p : PMF α) (f : α → β) :
    pmfEntropyBase 2 (p.map f) ≤ pmfEntropyBase 2 p := by
  rw [pmfEntropyBase_two_eq_div_log, pmfEntropyBase_two_eq_div_log]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p f) log_two_pos.le

/-- Pushforward preserves base-2 PMF entropy iff `f` is injective on `p.support`. -/
theorem pmfEntropyBase_two_map_eq_iff [Fintype α] [Fintype β] (p : PMF α) (f : α → β) :
    pmfEntropyBase 2 (p.map f) = pmfEntropyBase 2 p ↔ Set.InjOn f p.support := by
  rw [pmfEntropyBase_two_eq_div_log, pmfEntropyBase_two_eq_div_log,
    div_left_inj₀ log_two_pos.ne', pmfShannonEntropyReal_map_eq_iff]

/-- Injective pushforwards preserve base-2 PMF entropy. -/
theorem pmfEntropyBase_two_map_of_injective [Fintype α] [Fintype β] (p : PMF α) {f : α → β}
    (hf : Function.Injective f) : pmfEntropyBase 2 (p.map f) = pmfEntropyBase 2 p :=
  (pmfEntropyBase_two_map_eq_iff p f).2 hf.injOn

/-- Bijections preserve base-2 PMF entropy. -/
theorem pmfEntropyBase_two_map_equiv [Fintype α] [Fintype β] (p : PMF α) (e : α ≃ β) :
    pmfEntropyBase 2 (p.map e) = pmfEntropyBase 2 p :=
  pmfEntropyBase_two_map_of_injective p e.injective

/-- Product additivity of base-2 PMF entropy: $H_2(p \otimes q) = H_2(p) + H_2(q)$. -/
theorem pmfEntropyBase_two_prod [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    pmfEntropyBase 2 (p.prod q) = pmfEntropyBase 2 p + pmfEntropyBase 2 q := by
  rw [pmfEntropyBase_two_eq_pmfEntropy_div_log, pmfEntropyBase_two_eq_pmfEntropy_div_log,
    pmfEntropyBase_two_eq_pmfEntropy_div_log,
    pmfEntropy_prod (Set.toFinite p.support) (Set.toFinite q.support), add_div]

/-- Base-2 entropy of `PMF.uniformFintype α` is $\log_2 |\alpha|$. -/
theorem pmfEntropyBase_two_uniformFintype (α : Type*) [Fintype α] [Nonempty α] :
    pmfEntropyBase 2 (PMF.uniformFintype α) = Real.logb 2 (Fintype.card α) := by
  rw [pmfEntropyBase_two_eq_div_log,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).2 rfl, Real.logb]

/-- Upper bound $H_2(p) \le \log_2 |\alpha|$ for any `p : PMF α` on a finite type `α`. -/
theorem pmfEntropyBase_two_le_logb_card [Fintype α] (p : PMF α) :
    pmfEntropyBase 2 p ≤ Real.logb 2 (Fintype.card α) := by
  rw [pmfEntropyBase_two_eq_div_log, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

/-- Base-2 PMF entropy vanishes iff `p` is a Dirac point mass `PMF.pure a`. -/
theorem pmfEntropyBase_two_eq_zero_iff [Fintype α] (p : PMF α) :
    pmfEntropyBase 2 p = 0 ↔ ∃ a : α, p = PMF.pure a := by
  rw [pmfEntropyBase_two_eq_div_log, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    pmfShannonEntropyReal_eq_zero_iff]

/-- Grouping axiom for base-2 PMF entropy along `f : α → β`. -/
theorem pmfEntropyBase_two_grouping [Fintype α] [Fintype β] (p : PMF α) (f : α → β) :
    pmfEntropyBase 2 p = pmfEntropyBase 2 (p.map f) +
      ∑ b : β, if hb : p.map f b ≠ 0 then
        (p.map f b).toReal * pmfEntropyBase 2 (p.fiberCond f b hb) else 0 := by
  simp only [pmfEntropyBase_two_eq_div_log]
  rw [pmfShannonEntropyReal_grouping p f, add_div, Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs with hb <;> [ring; simp]

private lemma fiberCond_map_eq_map_fiberCond (p : PMF α) (f : α → β) (g : β → γ) (c : γ)
    (hc : p.map (g ∘ f) c ≠ 0) :
    (p.map f).fiberCond g c (by rwa [PMF.map_comp]) = (p.fiberCond (g ∘ f) c hc).map f := by
  classical
  ext b; rw [PMF.fiberCond_apply, PMF.map_comp]
  by_cases hgb : g b = c
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hgb, Set.indicator_of_mem, PMF.map_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    by_cases hfa : b = f a
    · subst hfa; simp [PMF.fiberCond_apply, hgb]
    · simp [hfa]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hgb, not_false_eq_true,
      Set.indicator_of_notMem, zero_mul, PMF.map_apply]
    symm; refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases hfa : b = f a
    · subst hfa; simp [PMF.fiberCond_apply, hgb]
    · simp [hfa]

section FiniteInfo

variable [Fintype α] [Fintype β] [Fintype γ]

private lemma pmfEntropyBase_two_fiberCond_map_fst (ρ : PMF (α × β)) (b : β)
    (hb : ρ.map Prod.snd b ≠ 0) :
    pmfEntropyBase 2 ((ρ.fiberCond Prod.snd b hb).map Prod.fst) =
      pmfEntropyBase 2 (ρ.fiberCond Prod.snd b hb) := by
  rw [pmfEntropyBase_two_map_eq_iff]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hfst; rw [PMF.support_fiberCond] at h₁ h₂
  exact Prod.ext hfst (h₁.1.trans h₂.1.symm)

/-- Conditional base-2 Shannon entropy $H_2(X \mid Y) = H_2(X, Y) - H_2(Y)$ of `ρ : PMF (α × β)`,
defined via `InformationTheory.pmfCondEntropyReal` scaled to bits. -/
@[expose] def pmfCondEnt (ρ : PMF (α × β)) : ℝ := pmfCondEntropyReal ρ / Real.log 2

/-- Bridge expressing `Additive.pmfCondEnt` via `InformationTheory.pmfCondEntropyReal` in bits. -/
lemma pmfCondEnt_eq_pmfCondEntropyReal_div_log_two (ρ : PMF (α × β)) :
    pmfCondEnt ρ = pmfCondEntropyReal ρ / Real.log 2 := rfl

private lemma pmfCondEnt_eq_condEntropyRVBits (ρ : PMF (α × β)) :
    pmfCondEnt ρ = condEntropyRVBits ρ Prod.fst Prod.snd := by
  rw [condEntropyRVBits_def, show (fun p : α × β ↦ (p.1, p.2)) = id from rfl, PMF.map_id]; rfl

/-- Definitional unfolding of `Additive.pmfCondEnt`. -/
lemma pmfCondEnt_def (ρ : PMF (α × β)) :
    pmfCondEnt ρ = pmfEntropyBase 2 ρ - pmfEntropyBase 2 (ρ.map Prod.snd) := by
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal ρ.toMeasure
  rw [Measure.snd, PMF.toMeasure_map Prod.snd ρ measurable_snd, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, condEntropyReal_toMeasure_eq_pmf] at hchain
  rw [pmfCondEnt, pmfEntropyBase_two_eq_div_log, pmfEntropyBase_two_eq_div_log, ← sub_div]
  congr 1; linarith

/-- Fiberwise expectation formula for base-2 conditional PMF entropy. -/
theorem pmfCondEnt_eq_sum_fiberCond (ρ : PMF (α × β)) :
    pmfCondEnt ρ = ∑ b : β, if hb : ρ.map Prod.snd b ≠ 0 then
      (ρ.map Prod.snd b).toReal * pmfEntropyBase 2 ((ρ.fiberCond Prod.snd b hb).map Prod.fst)
    else 0 := by
  rw [pmfCondEnt_def, pmfEntropyBase_two_grouping ρ Prod.snd, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hb <;> [rw [pmfEntropyBase_two_fiberCond_map_fst]; rfl]

/-- Bridge from `Additive.pmfCondEnt` to `InformationTheory.condEntropyReal` on `ρ.toMeasure`. -/
theorem pmfCondEnt_eq_condEntropyReal_div_log_two [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (ρ : PMF (α × β)) :
    pmfCondEnt ρ = condEntropyReal ρ.toMeasure / Real.log 2 := by
  rw [pmfCondEnt, condEntropyReal_toMeasure_eq_pmf]

/-- Base-2 conditional PMF entropy is nonnegative. -/
theorem pmfCondEnt_nonneg (ρ : PMF (α × β)) : 0 ≤ pmfCondEnt ρ :=
  div_nonneg (pmfCondEntropyReal_nonneg ρ) log_two_pos.le

/-- Chain rule for base-2 PMF entropy: $H_2(X, Y) = H_2(Y) + H_2(X \mid Y)$. -/
theorem pmfCondEnt_chain_rule (ρ : PMF (α × β)) :
    pmfEntropyBase 2 ρ = pmfEntropyBase 2 (ρ.map Prod.snd) + pmfCondEnt ρ := by
  rw [pmfCondEnt_def]; ring

/-- Conditional entropy of an independent product `μ.prod ν` equals $H_2(\mu)$. -/
@[simp, grind =]
theorem pmfCondEnt_prod (μ : PMF α) (ν : PMF β) : pmfCondEnt (μ.prod ν) = pmfEntropyBase 2 μ := by
  rw [pmfCondEnt_def, pmfEntropyBase_two_prod, PMF.prod_map_snd]; ring

/-- Conditional base-2 entropy is invariant under fiberwise injective maps in the first variable. -/
theorem pmfCondEnt_map_fiber_injective (ρ : PMF (α × β)) (f : α → β → γ)
    (hf : ∀ b, Function.Injective (f · b)) :
    pmfCondEnt (ρ.map fun p ↦ (f p.1 p.2, p.2)) = pmfCondEnt ρ := by
  have hinj : Function.Injective (fun p : α × β ↦ (f p.1 p.2, p.2)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (hf b₁ h1) rfl
  rw [pmfCondEnt_def, pmfCondEnt_def, pmfEntropyBase_two_map_of_injective ρ hinj, PMF.map_comp]; rfl

/-- Conditional base-2 entropy is invariant under bijections on the first coordinate. -/
theorem pmfCondEnt_map_equiv_left (ρ : PMF (α × β)) (e : α ≃ γ) :
    pmfCondEnt (ρ.map fun p ↦ (e p.1, p.2)) = pmfCondEnt ρ :=
  pmfCondEnt_map_fiber_injective ρ (fun a _ ↦ e a) (fun _ ↦ e.injective)

/-- Conditional base-2 entropy is invariant under bijections on the second coordinate. -/
theorem pmfCondEnt_map_equiv_right (ρ : PMF (α × β)) (e : β ≃ γ) :
    pmfCondEnt (ρ.map fun p ↦ (p.1, e p.2)) = pmfCondEnt ρ := by
  have hinj : Function.Injective (fun p : α × β ↦ (p.1, e p.2)) :=
    fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (e.injective (Prod.mk.inj h).2)
  rw [pmfCondEnt_def, pmfCondEnt_def, pmfEntropyBase_two_map_of_injective ρ hinj, PMF.map_comp,
    show Prod.snd ∘ (fun p : α × β ↦ (p.1, e p.2)) = e ∘ Prod.snd from rfl,
    ← PMF.map_comp, pmfEntropyBase_two_map_equiv]

/-- Data processing in the first argument: $H_2(f(X) \mid Y) \le H_2(X \mid Y)$. -/
theorem pmfCondEnt_map_comp_left_le (ρ : PMF (α × β)) (f : α → γ) :
    pmfCondEnt (ρ.map fun p ↦ (f p.1, p.2)) ≤ pmfCondEnt ρ := by
  rw [pmfCondEnt_def, pmfCondEnt_def, PMF.map_comp]
  change pmfEntropyBase 2 (ρ.map fun p ↦ (f p.1, p.2)) - pmfEntropyBase 2 (ρ.map Prod.snd) ≤ _
  linarith [pmfEntropyBase_two_map_le ρ (fun p ↦ (f p.1, p.2))]

/-- Mutual information $I_2(X : Y) = H_2(X) + H_2(Y) - H_2(X, Y)$ of `ρ : PMF (α × β)`,
defined via `InformationTheory.condMutualInfoRVBits` on a trivial conditioning space. -/
@[expose] def pmfMutualInfo (ρ : PMF (α × β)) : ℝ :=
  condMutualInfoRVBits ρ Prod.fst Prod.snd (fun _ ↦ ())

/-- Definitional unfolding of `Additive.pmfMutualInfo`. -/
lemma pmfMutualInfo_def (ρ : PMF (α × β)) :
    pmfMutualInfo ρ = pmfEntropyBase 2 (ρ.map Prod.fst) +
      pmfEntropyBase 2 (ρ.map Prod.snd) - pmfEntropyBase 2 ρ := by
  rw [pmfMutualInfo, condMutualInfoRVBits_of_subsingleton_cond, entropyRVBits_def,
    entropyRVBits_def, entropyRVBits_def, show (fun p : α × β ↦ (p.1, p.2)) = id from rfl,
    PMF.map_id, pmfEntropyBase_two_eq_div_log, pmfEntropyBase_two_eq_div_log,
    pmfEntropyBase_two_eq_div_log]

/-- Bridge expressing `Additive.pmfMutualInfo` via `InformationTheory.pmfKLDiv` in bits. -/
lemma pmfMutualInfo_eq_pmfKLDiv_div_log_two (ρ : PMF (α × β)) :
    pmfMutualInfo ρ = pmfKLDiv ρ ((ρ.map Prod.fst).prod (ρ.map Prod.snd)) / Real.log 2 := by
  have hsub : ρ.support ⊆ ((ρ.map Prod.fst).prod (ρ.map Prod.snd)).support := by
    rintro ⟨a, b⟩ h; rw [PMF.support_prod]
    exact ⟨(PMF.mem_support_map_iff Prod.fst ρ a).2 ⟨(a, b), h, rfl⟩,
      (PMF.mem_support_map_iff Prod.snd ρ b).2 ⟨(a, b), h, rfl⟩⟩
  have hkl : pmfKLDiv ρ ((ρ.map Prod.fst).prod (ρ.map Prod.snd)) =
      pmfEntropy (ρ.map Prod.fst) + pmfEntropy (ρ.map Prod.snd) - pmfEntropy ρ := by
    rw [pmfKLDiv_eq_sum_finset (s := Finset.univ) (by simp) hsub,
      pmfEntropy_eq_sum_finset (s := Finset.univ) (by simp),
      pmfEntropy_eq_sum_finset (s := Finset.univ) (by simp),
      pmfEntropy_eq_sum_finset (s := Finset.univ) (by simp)]
    have hsplit : ∑ x : α × β, (ρ x).toReal *
        Real.log ((ρ x).toReal / (((ρ.map Prod.fst).prod (ρ.map Prod.snd)) x).toReal) =
        ∑ x : α × β, (-Real.negMulLog (ρ x).toReal -
          (ρ x).toReal * Real.log (ρ.map Prod.fst x.1).toReal -
          (ρ x).toReal * Real.log (ρ.map Prod.snd x.2).toReal) :=
      Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
        by_cases hρ : ρ (a, b) = 0
        · simp [hρ]
        · have hmem := hsub ((ρ.mem_support_iff (a, b)).2 hρ)
          rw [PMF.support_prod] at hmem
          have hp : (ρ (a, b)).toReal ≠ 0 := (ENNReal.toReal_pos hρ (ρ.apply_ne_top _)).ne'
          have hp1 : (ρ.map Prod.fst a).toReal ≠ 0 :=
            (ENNReal.toReal_pos hmem.1 ((ρ.map Prod.fst).apply_ne_top _)).ne'
          have hp2 : (ρ.map Prod.snd b).toReal ≠ 0 :=
            (ENNReal.toReal_pos hmem.2 ((ρ.map Prod.snd).apply_ne_top _)).ne'
          rw [PMF.prod_apply, ENNReal.toReal_mul, Real.log_div hp (mul_ne_zero hp1 hp2),
            Real.log_mul hp1 hp2, Real.negMulLog]; ring
    have hfst : ∑ x : α × β, (ρ x).toReal * Real.log (ρ.map Prod.fst x.1).toReal =
        -∑ a : α, Real.negMulLog (ρ.map Prod.fst a).toReal := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, Real.negMulLog, neg_mul, neg_neg, PMF.map_fst_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ ↦ ρ.apply_ne_top _]
    have hsnd : ∑ x : α × β, (ρ x).toReal * Real.log (ρ.map Prod.snd x.2).toReal =
        -∑ b : β, Real.negMulLog (ρ.map Prod.snd b).toReal := by
      rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, Real.negMulLog, neg_mul, neg_neg, PMF.map_snd_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ ↦ ρ.apply_ne_top _]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      hfst, hsnd]; ring
  rw [pmfMutualInfo_def, hkl, pmfEntropyBase_two_eq_pmfEntropy_div_log,
    pmfEntropyBase_two_eq_pmfEntropy_div_log, pmfEntropyBase_two_eq_pmfEntropy_div_log]; ring

/-- Mutual information expressed as entropy reduction: $I_2(X : Y) = H_2(X) - H_2(X \mid Y)$. -/
theorem pmfMutualInfo_eq_sub_condEnt (ρ : PMF (α × β)) :
    pmfMutualInfo ρ = pmfEntropyBase 2 (ρ.map Prod.fst) - pmfCondEnt ρ := by
  rw [pmfMutualInfo_def, pmfCondEnt_def]; ring

/-- Symmetry of mutual information under swapping coordinates. -/
theorem pmfMutualInfo_comm (ρ : PMF (α × β)) :
    pmfMutualInfo (ρ.map Prod.swap) = pmfMutualInfo ρ := by
  rw [pmfMutualInfo_def, pmfMutualInfo_def, PMF.map_comp, PMF.map_comp,
    pmfEntropyBase_two_map_of_injective ρ Prod.swap_injective]
  change pmfEntropyBase 2 (ρ.map Prod.snd) + pmfEntropyBase 2 (ρ.map Prod.fst) - _ = _; ring

/-- Mutual information of an independent product vanishes. -/
@[simp, grind =]
theorem pmfMutualInfo_prod (μ : PMF α) (ν : PMF β) : pmfMutualInfo (μ.prod ν) = 0 := by
  rw [pmfMutualInfo_eq_sub_condEnt, PMF.prod_map_fst, pmfCondEnt_prod, sub_self]

/-- Mutual information is invariant under bijections on the first coordinate. -/
theorem pmfMutualInfo_map_equiv_left (ρ : PMF (α × β)) (e : α ≃ γ) :
    pmfMutualInfo (ρ.map fun p ↦ (e p.1, p.2)) = pmfMutualInfo ρ := by
  rw [pmfMutualInfo_eq_sub_condEnt, pmfMutualInfo_eq_sub_condEnt,
    pmfCondEnt_map_equiv_left ρ e, PMF.map_comp,
    show Prod.fst ∘ (fun p : α × β ↦ (e p.1, p.2)) = e ∘ Prod.fst from rfl,
    ← PMF.map_comp, pmfEntropyBase_two_map_equiv]

/-- Mutual information is invariant under bijections on the second coordinate. -/
theorem pmfMutualInfo_map_equiv_right (ρ : PMF (α × β)) (e : β ≃ γ) :
    pmfMutualInfo (ρ.map fun p ↦ (p.1, e p.2)) = pmfMutualInfo ρ := by
  rw [pmfMutualInfo_eq_sub_condEnt, pmfMutualInfo_eq_sub_condEnt,
    pmfCondEnt_map_equiv_right ρ e, PMF.map_comp]; rfl

/-- Nonnegativity of base-2 mutual information: $I_2(X : Y) \ge 0$. -/
theorem pmfMutualInfo_nonneg (ρ : PMF (α × β)) : 0 ≤ pmfMutualInfo ρ :=
  condMutualInfoRVBits_nonneg ρ Prod.fst Prod.snd (fun _ ↦ ())

/-- Conditioning reduces entropy: $H_2(X \mid Y) \le H_2(X)$. -/
theorem pmfCondEnt_le_fst (ρ : PMF (α × β)) : pmfCondEnt ρ ≤ pmfEntropyBase 2 (ρ.map Prod.fst) := by
  linarith [pmfMutualInfo_nonneg ρ, pmfMutualInfo_eq_sub_condEnt ρ]

/-- Mutual information vanishes iff the joint PMF is the product of its marginals. -/
theorem pmfMutualInfo_eq_zero_iff (ρ : PMF (α × β)) :
    pmfMutualInfo ρ = 0 ↔ ρ = (ρ.map Prod.fst).prod (ρ.map Prod.snd) := by
  rw [pmfMutualInfo_eq_sub_condEnt, sub_eq_zero, eq_comm, pmfCondEnt_eq_condEntropyRVBits,
    pmfEntropyBase_two_eq_div_log, ← entropyRVBits_def, condEntropyRVBits_eq_entropyRVBits_iff,
    show (fun p : α × β ↦ (p.1, p.2)) = id from rfl, PMF.map_id, PMF.ext_iff]
  exact ⟨fun h ⟨a, b⟩ ↦ h a b, fun h a b ↦ h (a, b)⟩

/-- Conditional mutual information $I_2(X : Y \mid Z) = H_2(X|Z) + H_2(Y|Z) - H_2(X,Y|Z)$,
defined via `InformationTheory.condMutualInfoRVBits`. -/
@[expose] def pmfCondMutualInfo (ρ : PMF (α × β × γ)) : ℝ :=
  condMutualInfoRVBits ρ Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2)

/-- Bridge expressing `Additive.pmfCondMutualInfo` via `InformationTheory.condMutualInfoRVBits`. -/
lemma pmfCondMutualInfo_eq_condMutualInfoRVBits (ρ : PMF (α × β × γ)) :
    pmfCondMutualInfo ρ = condMutualInfoRVBits ρ Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2) := rfl

/-- Definitional unfolding of `Additive.pmfCondMutualInfo`. -/
lemma pmfCondMutualInfo_def (ρ : PMF (α × β × γ)) :
    pmfCondMutualInfo ρ =
      pmfCondEnt (ρ.map fun x ↦ (x.1, x.2.2)) + pmfCondEnt (ρ.map fun x ↦ (x.2.1, x.2.2)) -
        pmfCondEnt (ρ.map fun x ↦ ((x.1, x.2.1), x.2.2)) := by
  rw [pmfCondMutualInfo, condMutualInfoRVBits_def, condEntropyRVBits_def, condEntropyRVBits_def,
    condEntropyRVBits_def]; rfl

/-- Four-entropy identity for conditional mutual information. -/
theorem pmfCondMutualInfo_eq_entropy (ρ : PMF (α × β × γ)) :
    pmfCondMutualInfo ρ = pmfEntropyBase 2 (ρ.map fun x ↦ (x.1, x.2.2)) +
      pmfEntropyBase 2 (ρ.map fun x ↦ (x.2.1, x.2.2)) -
      pmfEntropyBase 2 ρ - pmfEntropyBase 2 (ρ.map fun x ↦ x.2.2) := by
  have hassoc : pmfEntropyBase 2 (ρ.map fun x ↦ ((x.1, x.2.1), x.2.2)) = pmfEntropyBase 2 ρ :=
    pmfEntropyBase_two_map_equiv ρ (Equiv.prodAssoc α β γ).symm
  rw [pmfCondMutualInfo_def, pmfCondEnt_def, pmfCondEnt_def, pmfCondEnt_def,
    PMF.map_comp, PMF.map_comp, PMF.map_comp, hassoc]
  change (pmfEntropyBase 2 (ρ.map fun x ↦ (x.1, x.2.2)) - pmfEntropyBase 2 (ρ.map fun x ↦ x.2.2)) +
      (pmfEntropyBase 2 (ρ.map fun x ↦ (x.2.1, x.2.2)) - pmfEntropyBase 2 (ρ.map fun x ↦ x.2.2)) -
      (pmfEntropyBase 2 ρ - pmfEntropyBase 2 (ρ.map fun x ↦ x.2.2)) = _
  ring

/-- Symmetry of conditional mutual information in its first two variables. -/
theorem pmfCondMutualInfo_comm (ρ : PMF (α × β × γ)) :
    pmfCondMutualInfo (ρ.map fun x ↦ (x.2.1, x.1, x.2.2)) = pmfCondMutualInfo ρ := by
  rw [pmfCondMutualInfo, pmfCondMutualInfo, condMutualInfoRVBits_comm, condMutualInfoRVBits_def,
    condMutualInfoRVBits_def, condEntropyRVBits_def, condEntropyRVBits_def, condEntropyRVBits_def,
    condEntropyRVBits_def, condEntropyRVBits_def, condEntropyRVBits_def, PMF.map_comp,
    PMF.map_comp, PMF.map_comp]; rfl

/-- Fiberwise expectation formula for base-2 conditional mutual information. -/
theorem pmfCondMutualInfo_eq_sum_fiberCond (ρ : PMF (α × β × γ)) :
    pmfCondMutualInfo ρ = ∑ c : γ, if hc : ρ.map (fun x ↦ x.2.2) c ≠ 0 then
      (ρ.map (fun x ↦ x.2.2) c).toReal *
        pmfMutualInfo ((ρ.fiberCond (fun x ↦ x.2.2) c hc).map fun x ↦ (x.1, x.2.1))
    else 0 := by
  rw [pmfCondMutualInfo_def, pmfCondEnt_eq_sum_fiberCond, pmfCondEnt_eq_sum_fiberCond,
    pmfCondEnt_eq_sum_fiberCond, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : (ρ.map fun x ↦ (x.1, x.2.2)).map Prod.snd = ρ.map (fun x ↦ x.2.2) := PMF.map_comp ..
  have h2 : (ρ.map fun x ↦ (x.2.1, x.2.2)).map Prod.snd = ρ.map (fun x ↦ x.2.2) := PMF.map_comp ..
  have h3 : (ρ.map fun x ↦ ((x.1, x.2.1), x.2.2)).map Prod.snd = ρ.map (fun x ↦ x.2.2) :=
    PMF.map_comp ..
  by_cases hc : ρ.map (fun x ↦ x.2.2) c = 0
  · simp [h1, h2, h3, hc]
  · have hc1 : (ρ.map fun x ↦ (x.1, x.2.2)).map Prod.snd c ≠ 0 := by rw [h1]; exact hc
    have hc2 : (ρ.map fun x ↦ (x.2.1, x.2.2)).map Prod.snd c ≠ 0 := by rw [h2]; exact hc
    have hc3 : (ρ.map fun x ↦ ((x.1, x.2.1), x.2.2)).map Prod.snd c ≠ 0 := by rw [h3]; exact hc
    rw [dite_eq_left hc1, dite_eq_left hc2, dite_eq_left hc3, dite_eq_left hc, h1, h2, h3,
      fiberCond_map_eq_map_fiberCond ρ (fun x ↦ (x.1, x.2.2)) Prod.snd c hc,
      fiberCond_map_eq_map_fiberCond ρ (fun x ↦ (x.2.1, x.2.2)) Prod.snd c hc,
      fiberCond_map_eq_map_fiberCond ρ (fun x ↦ ((x.1, x.2.1), x.2.2)) Prod.snd c hc,
      PMF.map_comp, PMF.map_comp, PMF.map_comp, pmfMutualInfo_def, PMF.map_comp, PMF.map_comp]
    change _ * pmfEntropyBase 2 ((ρ.fiberCond _ c hc).map fun x ↦ x.1) +
        _ * pmfEntropyBase 2 ((ρ.fiberCond _ c hc).map fun x ↦ x.2.1) -
        _ * pmfEntropyBase 2 ((ρ.fiberCond _ c hc).map fun x ↦ (x.1, x.2.1)) =
      _ * (pmfEntropyBase 2 ((ρ.fiberCond _ c hc).map fun x ↦ x.1) +
        pmfEntropyBase 2 ((ρ.fiberCond _ c hc).map fun x ↦ x.2.1) -
        pmfEntropyBase 2 ((ρ.fiberCond _ c hc).map fun x ↦ (x.1, x.2.1)))
    ring

/-- **Strong subadditivity**: base-2 conditional mutual information is nonnegative. -/
theorem pmfCondMutualInfo_nonneg (ρ : PMF (α × β × γ)) : 0 ≤ pmfCondMutualInfo ρ :=
  condMutualInfoRVBits_nonneg ρ Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2)

/-- **Submodularity**: $H_2(A, B, C) + H_2(C) \le H_2(A, C) + H_2(B, C)$. -/
theorem pmfEntropyBase_two_submodular (ρ : PMF (α × β × γ)) :
    pmfEntropyBase 2 ρ + pmfEntropyBase 2 (ρ.map fun x ↦ x.2.2) ≤
      pmfEntropyBase 2 (ρ.map fun x ↦ (x.1, x.2.2)) +
        pmfEntropyBase 2 (ρ.map fun x ↦ (x.2.1, x.2.2)) := by
  simp only [pmfEntropyBase_two_eq_pmfEntropy_div_log, ← add_div]
  exact div_le_div_of_nonneg_right (pmfEntropy_submodularity (Set.toFinite ρ.support))
    log_two_pos.le

end FiniteInfo

/-- **Common-function submodularity**: if `h₁ (f₁ ω) = h₂ (f₂ ω)` on `p.support`, then
$H_2(f_1, f_2) + H_2(h_1 \circ f_1) \le H_2(f_1) + H_2(f_2)$. -/
theorem pmfEntropyBase_two_submodular_of_eq [Fintype β] [Fintype γ] [Fintype δ]
    (p : PMF α) (f₁ : α → β) (f₂ : α → γ) (h₁ : β → δ) (h₂ : γ → δ)
    (heq : ∀ ω ∈ p.support, h₁ (f₁ ω) = h₂ (f₂ ω)) :
    pmfEntropyBase 2 (p.map fun ω ↦ (f₁ ω, f₂ ω)) + pmfEntropyBase 2 (p.map (h₁ ∘ f₁)) ≤
      pmfEntropyBase 2 (p.map f₁) + pmfEntropyBase 2 (p.map f₂) := by
  simp only [pmfEntropyBase_two_eq_pmfEntropy_div_log, ← add_div]
  exact div_le_div_of_nonneg_right
    (pmfEntropy_submodularity_of_eq p f₁ f₂ h₁ h₂ (Set.toFinite _) (Set.toFinite _) heq)
    log_two_pos.le

/-- Conditioning on a coarsening increases conditional entropy:
$H_2(X \mid Y) \le H_2(X \mid f(Y))$. -/
theorem pmfCondEnt_map_comp_right_ge [Fintype α] [Fintype β] [Fintype γ] (ρ : PMF (α × β))
    (f : β → γ) : pmfCondEnt ρ ≤ pmfCondEnt (ρ.map fun p ↦ (p.1, f p.2)) := by
  have h := condEntropyRVBits_le_comp_right ρ Prod.fst Prod.snd f
  rwa [← pmfCondEnt_eq_condEntropyRVBits, condEntropyRVBits_def] at h

end BaseTwoEntropy

/-! ### 2. Measure and random-variable bridges -/

section RandomVariableBridges

variable {Ω α β γ : Type*}

/-- Bridge from `pmfEntropyBase 2 μ.toPMF` to `shannonEntropyReal μ / Real.log 2`. -/
theorem pmfEntropyBase_two_toPMF [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    pmfEntropyBase 2 μ.toPMF = shannonEntropyReal μ / Real.log 2 := by
  rw [pmfEntropyBase_two_eq_div_log, ← shannonEntropyReal_toMeasure, μ.toPMF_toMeasure]

/-- Bridge from `pmfEntropyBase 2 (P.map X).toPMF` to `shannonEntropyRVReal X P / Real.log 2`. -/
theorem pmfEntropyBase_two_map_toPMF [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure (P.map X)] :
    pmfEntropyBase 2 (P.map X).toPMF = shannonEntropyRVReal X P / Real.log 2 := by
  rw [pmfEntropyBase_two_toPMF, shannonEntropyRVReal_def]

/-- Bridge from `pmfCondEnt ρ.toPMF` to `condEntropyReal ρ / Real.log 2`. -/
theorem pmfCondEnt_toPMF [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] : pmfCondEnt ρ.toPMF = condEntropyReal ρ / Real.log 2 := by
  rw [pmfCondEnt_eq_condEntropyReal_div_log_two, ρ.toPMF_toMeasure]

/-- Bridge from `pmfCondEnt` of the law of `(X, Y)` to `condEntropyRVReal X Y P / Real.log 2`. -/
theorem pmfCondEnt_map_toPMF [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω))] :
    pmfCondEnt (P.map fun ω ↦ (X ω, Y ω)).toPMF = condEntropyRVReal X Y P / Real.log 2 := by
  rw [pmfCondEnt_toPMF, condEntropyRVReal_def]

private lemma toPMF_map_eq_map_toPMF {δ : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {P : Measure Ω} {f : Ω → α} {g : α → δ} (hf : AEMeasurable f P) (hg : Measurable g)
    [IsProbabilityMeasure (P.map f)] [IsProbabilityMeasure (P.map (g ∘ f))] :
    (P.map f).toPMF.map g = (P.map (g ∘ f)).toPMF := by
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map g _ hg, Measure.toPMF_toMeasure,
    Measure.toPMF_toMeasure, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf]

/-- Bridge from `pmfCondMutualInfo` of `(X, Y, Z)` to `condMutualInfoRVReal X Y Z P / log 2`. -/
theorem pmfCondMutualInfo_map_toPMF [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    [IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω, Z ω))] :
    pmfCondMutualInfo (P.map fun ω ↦ (X ω, Y ω, Z ω)).toPMF =
      condMutualInfoRVReal X Y Z P / Real.log 2 := by
  have hXYZ := hX.prodMk (hY.prodMk hZ)
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Z ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hZ)).2 ‹_›
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, Z ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hZ)).2 ‹_›
  have _ : IsProbabilityMeasure (P.map fun ω ↦ ((X ω, Y ω), Z ω)) :=
    (Measure.isProbabilityMeasure_map_iff ((hX.prodMk hY).prodMk hZ)).2 ‹_›
  rw [pmfCondMutualInfo_def,
    toPMF_map_eq_map_toPMF (g := fun x : α × β × γ ↦ (x.1, x.2.2)) hXYZ
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
    toPMF_map_eq_map_toPMF (g := fun x : α × β × γ ↦ (x.2.1, x.2.2)) hXYZ
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)),
    toPMF_map_eq_map_toPMF (g := fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)) hXYZ
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)),
    pmfCondEnt_toPMF, pmfCondEnt_toPMF, pmfCondEnt_toPMF,
    condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def]
  change condEntropyReal (P.map fun ω ↦ (X ω, Z ω)) / Real.log 2 +
      condEntropyReal (P.map fun ω ↦ (Y ω, Z ω)) / Real.log 2 -
      condEntropyReal (P.map fun ω ↦ ((X ω, Y ω), Z ω)) / Real.log 2 = _
  ring

end RandomVariableBridges

/-! ### 3. Uniform subgroup PMFs and group convolutions -/

section SubgroupAndConvolution

variable {G G' : Type*} [AddCommGroup G]

private lemma pmf_map_apply_add_left (p : PMF G) (a x : G) : p.map (a + ·) x = p (x - a) := by
  simpa [Equiv.addLeft, sub_eq_add_neg, add_comm] using
    pmf_map_apply_eq_of_equiv p (Equiv.addLeft a) x

private lemma pmf_map_apply_neg (p : PMF G) (x : G) : p.map Neg.neg x = p (-x) :=
  pmf_map_apply_eq_of_equiv p (Equiv.neg G) x

/-- Uniform probability mass function supported on an additive subgroup `H ≤ G`, defined via
the canonical `PMF.uniformFinset`. -/
@[expose] def uniformSubgroupPMF [Fintype G] (H : AddSubgroup G) : PMF G := by
  classical
  exact PMF.uniformFinset (Finset.univ.filter (· ∈ H))
    (show (Finset.univ.filter (· ∈ H)).Nonempty from ⟨0, by simp [H.zero_mem]⟩)

/-- Bridge expressing `Additive.uniformSubgroupPMF` via the canonical `PMF.uniformFinset`. -/
lemma uniformSubgroupPMF_eq_uniformFinset [Fintype G] (H : AddSubgroup G) :
    uniformSubgroupPMF H = by
      classical
      exact PMF.uniformFinset (Finset.univ.filter (· ∈ H))
        (show (Finset.univ.filter (· ∈ H)).Nonempty from ⟨0, by simp [H.zero_mem]⟩) :=
  rfl

/-- Definitional unfolding of `Additive.uniformSubgroupPMF`. -/
lemma uniformSubgroupPMF_def [Fintype G] (H : AddSubgroup G) :
    uniformSubgroupPMF H = by classical exact (PMF.uniformFintype H).map Subtype.val := by
  classical
  ext x; rw [uniformSubgroupPMF, PMF.map_apply]
  by_cases hx : x ∈ H
  · rw [PMF.uniformFinset_apply_of_mem _ (by simp [hx]), tsum_eq_single (⟨x, hx⟩ : H) fun y hy ↦ by
      have hne : x ≠ y.val := fun h ↦ hy (Subtype.ext h.symm); simp [hne]]
    simp [Fintype.card_subtype]
  · rw [PMF.uniformFinset_apply_of_notMem _ (by simp [hx])]
    symm; exact tsum_eq_zero_iff.mpr fun y ↦ by
      have hne : x ≠ y.val := fun h ↦ hx (h ▸ y.property); simp [hne]

/-- Mass of `uniformSubgroupPMF H` at an element `x ∈ H`. -/
lemma uniformSubgroupPMF_apply_of_mem [Fintype G] (H : AddSubgroup G) {x : G} (hx : x ∈ H) :
    uniformSubgroupPMF H x = (Nat.card H : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformSubgroupPMF, PMF.uniformFinset_apply_of_mem _ (by simp [hx]),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Mass of `uniformSubgroupPMF H` vanishes outside `H`. -/
lemma uniformSubgroupPMF_apply_of_notMem [Fintype G] (H : AddSubgroup G) {x : G} (hx : x ∉ H) :
    uniformSubgroupPMF H x = 0 := by
  classical
  rw [uniformSubgroupPMF, PMF.uniformFinset_apply_of_notMem _ (by simp [hx])]

/-- The support of `uniformSubgroupPMF H` is the underlying set of `H`. -/
@[simp]
theorem support_uniformSubgroupPMF [Fintype G] (H : AddSubgroup G) :
    (uniformSubgroupPMF H).support = (H : Set G) := by
  classical
  rw [uniformSubgroupPMF, PMF.support_uniformFinset]; ext x; simp

/-- Base-2 Shannon entropy of `uniformSubgroupPMF H` equals $\log_2 |H|$. -/
theorem pmfEntropyBase_two_uniformSubgroupPMF [Fintype G] (H : AddSubgroup G) :
    pmfEntropyBase 2 (uniformSubgroupPMF H) = Real.logb 2 (Nat.card H) := by
  classical
  rw [pmfEntropyBase_two_eq_pmfEntropy_div_log, uniformSubgroupPMF, pmfEntropy_uniformFinset,
    Real.logb, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Difference convolution `pmfConvSub μ ν`: law of $X - Y$ for independent $X \sim \mu$,
$Y \sim \nu$, defined as the canonical `PMF.subConv`. -/
@[expose] def pmfConvSub (μ ν : PMF G) : PMF G := μ.subConv ν

/-- Bridge identifying `Additive.pmfConvSub` with the canonical `PMF.subConv`. -/
lemma pmfConvSub_eq_subConv (μ ν : PMF G) : pmfConvSub μ ν = μ.subConv ν := rfl

/-- Definitional unfolding of `Additive.pmfConvSub`. -/
lemma pmfConvSub_def (μ ν : PMF G) :
    pmfConvSub μ ν = PMF.bind μ fun x ↦ ν.map fun y ↦ x - y := by
  ext z; rw [pmfConvSub, PMF.subConv_def, PMF.bind_apply, PMF.map_apply, _root_.tsum_prod']
  refine tsum_congr fun x ↦ ?_; rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by by_cases h : z = x - y <;> simp [h, PMF.prod_apply]

/-- Sum convolution `pmfConvAdd μ ν`: law of $X + Y$ for independent $X \sim \mu$, $Y \sim \nu$,
defined as the canonical `PMF.addConv`. -/
@[expose] def pmfConvAdd (μ ν : PMF G) : PMF G := μ.addConv ν

/-- Bridge identifying `Additive.pmfConvAdd` with the canonical `PMF.addConv`. -/
lemma pmfConvAdd_eq_addConv (μ ν : PMF G) : pmfConvAdd μ ν = μ.addConv ν := rfl

/-- Definitional unfolding of `Additive.pmfConvAdd`. -/
lemma pmfConvAdd_def (μ ν : PMF G) :
    pmfConvAdd μ ν = PMF.bind μ fun x ↦ ν.map fun y ↦ x + y := by
  ext z; rw [pmfConvAdd, PMF.addConv_def, PMF.bind_apply, PMF.map_apply, _root_.tsum_prod']
  refine tsum_congr fun x ↦ ?_; rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by by_cases h : z = x + y <;> simp [h, PMF.prod_apply]

/-- Product-pushforward representation of `pmfConvSub`. -/
theorem pmfConvSub_eq_map_prod (μ ν : PMF G) :
    pmfConvSub μ ν = (μ.prod ν).map fun p ↦ p.1 - p.2 := rfl

/-- Product-pushforward representation of `pmfConvAdd`. -/
theorem pmfConvAdd_eq_map_prod (μ ν : PMF G) :
    pmfConvAdd μ ν = (μ.prod ν).map fun p ↦ p.1 + p.2 := rfl

/-- Pointwise evaluation of `pmfConvSub μ ν` on a finite group `G`. -/
theorem pmfConvSub_apply [Fintype G] (μ ν : PMF G) (z : G) :
    pmfConvSub μ ν z = ∑ x : G, μ x * ν (x - z) :=
  (PMF.subConv_apply μ ν z).trans (tsum_fintype _)

/-- Pointwise evaluation of `pmfConvAdd μ ν` on a finite group `G`. -/
theorem pmfConvAdd_apply [Fintype G] (μ ν : PMF G) (z : G) :
    pmfConvAdd μ ν z = ∑ x : G, μ x * ν (z - x) :=
  (PMF.addConv_apply μ ν z).trans (tsum_fintype _)

/-- Swapping arguments in `pmfConvSub` corresponds to pushforward along negation. -/
theorem pmfConvSub_swap (μ ν : PMF G) : (pmfConvSub ν μ).map Neg.neg = pmfConvSub μ ν :=
  (PMF.subConv_comm_map_neg μ ν).symm

/-- Commutativity of sum convolution `pmfConvAdd`. -/
theorem pmfConvAdd_comm (μ ν : PMF G) : pmfConvAdd μ ν = pmfConvAdd ν μ :=
  PMF.addConv_comm μ ν

/-- Associativity of sum convolution `pmfConvAdd`. -/
theorem pmfConvAdd_assoc (μ ν ξ : PMF G) :
    pmfConvAdd (pmfConvAdd μ ν) ξ = pmfConvAdd μ (pmfConvAdd ν ξ) :=
  PMF.addConv_assoc μ ν ξ

/-- In an elementary abelian 2-group, `pmfConvAdd` coincides with `pmfConvSub`. -/
theorem pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero (h2 : ∀ x : G, x + x = 0) (μ ν : PMF G) :
    pmfConvAdd μ ν = pmfConvSub μ ν :=
  PMF.addConv_eq_subConv_of_add_self_eq_zero h2 μ ν

/-- Difference convolution of uniform distributions on subgroups `H₁, H₂` is uniform on
`H₁ ⊔ H₂`. -/
theorem pmfConvSub_uniformSubgroupPMF [Fintype G] (H₁ H₂ : AddSubgroup G) :
    pmfConvSub (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂) =
      uniformSubgroupPMF (H₁ ⊔ H₂) := by
  classical
  exact subConv_uniformFinset_subgroup H₁ H₂ _ _ _ (by ext; simp) (by ext; simp) (by ext; simp)
    ⟨0, by simp [H₁.zero_mem]⟩ ⟨0, by simp [H₂.zero_mem]⟩ ⟨0, by simp [(H₁ ⊔ H₂).zero_mem]⟩

/-- Sum convolution of uniform distributions on subgroups `H₁, H₂` is uniform on `H₁ ⊔ H₂`. -/
theorem pmfConvAdd_uniformSubgroupPMF [Fintype G] (H₁ H₂ : AddSubgroup G) :
    pmfConvAdd (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂) =
      uniformSubgroupPMF (H₁ ⊔ H₂) := by
  classical
  exact addConv_uniformFinset_subgroup H₁ H₂ _ _ _ (by ext; simp) (by ext; simp) (by ext; simp)
    ⟨0, by simp [H₁.zero_mem]⟩ ⟨0, by simp [H₂.zero_mem]⟩ ⟨0, by simp [(H₁ ⊔ H₂).zero_mem]⟩

end SubgroupAndConvolution

/-! ### 4. Entropic Ruzsa distance and semimetric axioms -/

section EntropicRuzsaDist

variable {G G' : Type*} [AddCommGroup G] [Fintype G]

/-- Tao's entropic Ruzsa distance $d(X, Y) = H_2(X' - Y') - \frac{1}{2}(H_2(X) + H_2(Y))$,
formed from `PMF.subConv` and `pmfEntropyBase 2`, equal to
`InformationTheory.entropicRuzsaDist μ ν / Real.log 2`. -/
@[expose] def ruzsaDist (μ ν : PMF G) : ℝ :=
  pmfEntropyBase 2 (μ.subConv ν) - (pmfEntropyBase 2 μ + pmfEntropyBase 2 ν) / 2

/-- Definitional unfolding of `Additive.ruzsaDist`. -/
lemma ruzsaDist_def (μ ν : PMF G) :
    ruzsaDist μ ν =
      pmfEntropyBase 2 (pmfConvSub μ ν) - (pmfEntropyBase 2 μ + pmfEntropyBase 2 ν) / 2 := rfl

/-- Bridge expressing `Additive.ruzsaDist` via `InformationTheory.entropicRuzsaDist` in bits. -/
lemma ruzsaDist_eq_entropicRuzsaDist_div_log_two (μ ν : PMF G) :
    ruzsaDist μ ν = entropicRuzsaDist μ ν / Real.log 2 := by
  rw [ruzsaDist, entropicRuzsaDist_def, pmfEntropyBase_two_eq_pmfEntropy_div_log,
    pmfEntropyBase_two_eq_pmfEntropy_div_log, pmfEntropyBase_two_eq_pmfEntropy_div_log]; ring

/-- Symmetry of entropic Ruzsa distance: $d(\mu, \nu) = d(\nu, \mu)$. -/
theorem ruzsaDist_comm (μ ν : PMF G) : ruzsaDist μ ν = ruzsaDist ν μ := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, ruzsaDist_eq_entropicRuzsaDist_div_log_two,
    entropicRuzsaDist_comm]

/-- Entropy-difference lower bound: $|H_2(\mu) - H_2(\nu)| / 2 \le d(\mu, \nu)$. -/
theorem abs_sub_entropy_div_two_le_ruzsaDist (μ ν : PMF G) :
    |pmfEntropyBase 2 μ - pmfEntropyBase 2 ν| / 2 ≤ ruzsaDist μ ν := by
  have h := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist (Set.toFinite μ.support)
    (Set.toFinite ν.support)
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, pmfEntropyBase_two_eq_pmfEntropy_div_log,
    pmfEntropyBase_two_eq_pmfEntropy_div_log, ← sub_div, abs_div, abs_of_pos log_two_pos,
    div_right_comm]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

/-- Entropic Ruzsa distance is nonnegative: $0 \le d(\mu, \nu)$. -/
theorem ruzsaDist_nonneg (μ ν : PMF G) : 0 ≤ ruzsaDist μ ν := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two]
  exact div_nonneg (entropicRuzsaDist_nonneg (Set.toFinite μ.support) (Set.toFinite ν.support))
    log_two_pos.le

/-- **Entropic Ruzsa triangle inequality**: $d(\mu, \xi) \le d(\mu, \nu) + d(\nu, \xi)$. -/
theorem ruzsaDist_triangle (μ ν ξ : PMF G) : ruzsaDist μ ξ ≤ ruzsaDist μ ν + ruzsaDist ν ξ := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, ruzsaDist_eq_entropicRuzsaDist_div_log_two,
    ruzsaDist_eq_entropicRuzsaDist_div_log_two, ← add_div]
  exact div_le_div_of_nonneg_right
    (entropicRuzsaDist_triangle (Set.toFinite μ.support) (Set.toFinite ν.support)
      (Set.toFinite ξ.support)) log_two_pos.le

/-- Entropic Ruzsa distance is invariant under additive group isomorphisms. -/
theorem ruzsaDist_map_addEquiv [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') (μ ν : PMF G) :
    ruzsaDist (μ.map e) (ν.map e) = ruzsaDist μ ν := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, ruzsaDist_eq_entropicRuzsaDist_div_log_two,
    entropicRuzsaDist_map_addEquiv]

/-- Translation invariance of entropic Ruzsa distance in the first argument. -/
theorem ruzsaDist_map_add_const_left (a : G) (μ ν : PMF G) :
    ruzsaDist (μ.map (a + ·)) ν = ruzsaDist μ ν := by
  have h := entropicRuzsaDist_map_add_right μ ν a 0
  rw [show (· + (0 : G)) = id from funext add_zero, PMF.map_id,
    show (· + a) = (a + ·) from funext fun x ↦ add_comm x a] at h
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, ruzsaDist_eq_entropicRuzsaDist_div_log_two, h]

/-- Translation invariance of entropic Ruzsa distance in the second argument. -/
theorem ruzsaDist_map_add_const_right (b : G) (μ ν : PMF G) :
    ruzsaDist μ (ν.map (b + ·)) = ruzsaDist μ ν := by
  rw [ruzsaDist_comm, ruzsaDist_map_add_const_left, ruzsaDist_comm]

/-- Simultaneous negation preserves entropic Ruzsa distance in any finite commutative group. -/
theorem ruzsaDist_map_neg_neg (μ ν : PMF G) :
    ruzsaDist (μ.map Neg.neg) (ν.map Neg.neg) = ruzsaDist μ ν := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, ruzsaDist_eq_entropicRuzsaDist_div_log_two,
    entropicRuzsaDist_map_neg]

/-- In an elementary abelian 2-group, negating the left argument preserves `ruzsaDist`. -/
theorem ruzsaDist_map_neg_left (h2 : ∀ x : G, x + x = 0) (μ ν : PMF G) :
    ruzsaDist (μ.map Neg.neg) ν = ruzsaDist μ ν := by
  rw [show (Neg.neg : G → G) = id from funext fun x ↦ neg_eq_of_add_eq_zero_left (h2 x), PMF.map_id]

/-- In an elementary abelian 2-group, negating the right argument preserves `ruzsaDist`. -/
theorem ruzsaDist_map_neg_right (h2 : ∀ x : G, x + x = 0) (μ ν : PMF G) :
    ruzsaDist μ (ν.map Neg.neg) = ruzsaDist μ ν := by
  rw [ruzsaDist_comm, ruzsaDist_map_neg_left h2, ruzsaDist_comm]

/-- Entropic Ruzsa distance between uniform distributions on subgroups `H₁, H₂ ≤ G`. -/
theorem ruzsaDist_uniformSubgroupPMF (H₁ H₂ : AddSubgroup G) :
    ruzsaDist (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂) =
      Real.logb 2 (Nat.card ↥(H₁ ⊔ H₂)) -
        (Real.logb 2 (Nat.card H₁) + Real.logb 2 (Nat.card H₂)) / 2 := by
  rw [ruzsaDist_def, pmfConvSub_uniformSubgroupPMF, pmfEntropyBase_two_uniformSubgroupPMF,
    pmfEntropyBase_two_uniformSubgroupPMF, pmfEntropyBase_two_uniformSubgroupPMF]

/-- Entropic Ruzsa self-distance of a uniform subgroup distribution vanishes. -/
@[simp, grind =]
theorem ruzsaDist_uniformSubgroupPMF_self (H : AddSubgroup G) :
    ruzsaDist (uniformSubgroupPMF H) (uniformSubgroupPMF H) = 0 := by
  rw [ruzsaDist_uniformSubgroupPMF, sup_idem]; ring

/-- Entropic Ruzsa distance between uniform distributions on $\mathbb{F}_2$-subspaces `H₁, H₂`. -/
theorem ruzsaDist_uniformSubmodule_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (H₁ H₂ : Submodule (ZMod 2) V) :
    ruzsaDist (uniformSubgroupPMF H₁.toAddSubgroup) (uniformSubgroupPMF H₂.toAddSubgroup) =
      (Module.finrank (ZMod 2) ↥(H₁ ⊔ H₂) : ℝ) -
        ((Module.finrank (ZMod 2) H₁ : ℝ) + (Module.finrank (ZMod 2) H₂ : ℝ)) / 2 := by
  have hsup : H₁.toAddSubgroup ⊔ H₂.toAddSubgroup = (H₁ ⊔ H₂).toAddSubgroup := by
    ext x; simp [AddSubgroup.mem_sup, Submodule.mem_sup]
  have hlog : ∀ H : Submodule (ZMod 2) V,
      Real.logb 2 (Nat.card H.toAddSubgroup) = (Module.finrank (ZMod 2) H : ℝ) := fun H ↦ by
    have _ : Module.Finite (ZMod 2) H := Module.Finite.of_finite
    have hcard : Nat.card H.toAddSubgroup = 2 ^ Module.finrank (ZMod 2) H := by
      simpa [ZMod.card] using (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H))
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
  rw [ruzsaDist_uniformSubgroupPMF, hsup, hlog, hlog, hlog]

/-- Entropic Ruzsa distance between uniform $\mathbb{F}_2$-subspace laws equals half
`SubspaceCode.subspaceDist`. -/
theorem ruzsaDist_uniformSubmodule_zmod_two_eq_half_subspaceDist {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (H₁ H₂ : Submodule (ZMod 2) V) :
    ruzsaDist (uniformSubgroupPMF H₁.toAddSubgroup) (uniformSubgroupPMF H₂.toAddSubgroup) =
      (SubspaceCode.subspaceDist H₁ H₂ : ℝ) / 2 := by
  have _ : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  have hle : Module.finrank (ZMod 2) ↥(H₁ ⊓ H₂) ≤ Module.finrank (ZMod 2) ↥(H₁ ⊔ H₂) :=
    Submodule.finrank_mono inf_le_sup
  rw [ruzsaDist_uniformSubmodule_zmod_two, SubspaceCode.subspaceDist_def, Nat.cast_sub hle]
  have hgrassR : (Module.finrank (ZMod 2) ↥(H₁ ⊔ H₂) : ℝ) +
      (Module.finrank (ZMod 2) ↥(H₁ ⊓ H₂) : ℝ) =
      (Module.finrank (ZMod 2) H₁ : ℝ) + (Module.finrank (ZMod 2) H₂ : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  linarith

/-- **Kaimanovich–Vershik sum perturbation bound**:
$d(\mu, \nu * \xi) - d(\mu, \nu) \le \frac{1}{2}(H_2(\nu * \xi) - H_2(\nu))$. -/
theorem ruzsaDist_convAdd_sub_le (μ ν ξ : PMF G) :
    ruzsaDist μ (pmfConvAdd ν ξ) - ruzsaDist μ ν ≤
      (pmfEntropyBase 2 (pmfConvAdd ν ξ) - pmfEntropyBase 2 ν) / 2 := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, ruzsaDist_eq_entropicRuzsaDist_div_log_two,
    pmfConvAdd, pmfEntropyBase_two_eq_pmfEntropy_div_log,
    pmfEntropyBase_two_eq_pmfEntropy_div_log, ← sub_div, ← sub_div, div_right_comm]
  exact div_le_div_of_nonneg_right
    (entropicRuzsaDist_addConv_sub_le (Set.toFinite μ.support) (Set.toFinite ν.support)
      (Set.toFinite ξ.support)) log_two_pos.le

/-- **Vanishing characterization of entropic Ruzsa distance**: $d(\mu, \nu) = 0$ iff $\mu, \nu$
are uniform distributions on cosets of a common additive subgroup $H \le G$. -/
theorem ruzsaDist_eq_zero_iff (μ ν : PMF G) :
    ruzsaDist μ ν = 0 ↔
      ∃ (H : AddSubgroup G) (a b : G),
        μ = (uniformSubgroupPMF H).map (a + ·) ∧ ν = (uniformSubgroupPMF H).map (b + ·) := by
  constructor
  · intro h0
    have hshift : ∀ {p q : PMF G}, ruzsaDist p q = 0 →
        ∀ y ∈ q.support, ∀ z : G, p (z + y) = pmfConvSub p q z := by
      intro p q hpq y hy z
      have habs := abs_sub_entropy_div_two_le_ruzsaDist p q
      rw [hpq, div_le_iff₀ two_pos, zero_mul, abs_nonpos_iff] at habs
      rw [ruzsaDist_def] at hpq
      let e : G × G ≃ G × G :=
        ⟨fun r ↦ (r.1 - r.2, r.2), fun r ↦ (r.1 + r.2, r.2), fun ⟨_, _⟩ ↦ by simp,
          fun ⟨_, _⟩ ↦ by simp⟩
      have hfst : ((p.prod q).map e).map Prod.fst = pmfConvSub p q := by
        rw [PMF.map_comp, pmfConvSub_eq_map_prod]; rfl
      have hsnd : ((p.prod q).map e).map Prod.snd = q := by
        rw [PMF.map_comp]; exact PMF.prod_map_snd p q
      have hind := (pmfMutualInfo_eq_zero_iff ((p.prod q).map e)).1 <| by
        rw [pmfMutualInfo_def, hfst, hsnd, pmfEntropyBase_two_map_equiv _ e,
          pmfEntropyBase_two_prod]; linarith
      rw [hfst, hsnd] at hind
      have hval := congrArg (fun r : PMF (G × G) ↦ r (z, y)) hind
      rw [pmf_map_apply_eq_of_equiv _ e] at hval
      simp only [e, Equiv.coe_fn_symm_mk, PMF.prod_apply] at hval
      exact (ENNReal.mul_left_inj ((q.mem_support_iff y).1 hy) (q.apply_ne_top y)).1 hval
    have hshift₁ := hshift h0
    have hshift₂ : ∀ x ∈ μ.support, ∀ z : G, ν (x - z) = pmfConvSub μ ν z := fun x hx z ↦ by
      have h := hshift (ruzsaDist_comm μ ν ▸ h0) x hx (-z)
      rw [show -z + x = x - z by abel] at h
      rw [h, ← pmfConvSub_swap μ ν, pmf_map_apply_neg]
    obtain ⟨a, ha⟩ := μ.support_nonempty; obtain ⟨b, hb⟩ := ν.support_nonempty
    have hν_eq : ∀ x ∈ μ.support, ∀ y : G, ν y = μ (x - y + b) := fun x hx y ↦ by
      have := hshift₂ x hx (x - y); rw [sub_sub_cancel] at this
      exact this.trans (hshift₁ b hb (x - y)).symm
    let H : AddSubgroup G :=
      { carrier := {h : G | ∀ w : G, μ (w + h) = μ w}
        zero_mem' := fun _ ↦ by simp
        add_mem' := fun hh₁ hh₂ w ↦ by rw [← add_assoc, hh₂, hh₁]
        neg_mem' := fun {h} hh w ↦ by
          have := hh (w - h); rw [sub_add_cancel] at this; rw [← sub_eq_add_neg, this] }
    have hdiff_mem : ∀ x₁ ∈ μ.support, ∀ x₂ ∈ μ.support, x₁ - x₂ ∈ H := fun x₁ hx₁ x₂ hx₂ w ↦ by
      have h1 := hν_eq x₁ hx₁ (x₂ + b - w); have h2 := hν_eq x₂ hx₂ (x₂ + b - w)
      rw [show x₁ - (x₂ + b - w) + b = w + (x₁ - x₂) by abel] at h1
      rw [show x₂ - (x₂ + b - w) + b = w by abel] at h2
      exact h1.symm.trans h2
    have hsupp_iff : ∀ x : G, x ∈ μ.support ↔ x - a ∈ H := fun x ↦
      ⟨fun hx ↦ hdiff_mem x hx a ha, fun hxa ↦ by
        rw [PMF.mem_support_iff]; have heq := hxa a; rw [add_sub_cancel] at heq
        rw [heq]; exact (μ.mem_support_iff a).1 ha⟩
    have hμa_val : μ a = (Nat.card H : ℝ≥0∞)⁻¹ := by
      classical
      have hsum : ∑ x : G, μ x = (Nat.card H : ℝ≥0∞) * μ a := by
        have hterm : ∀ x : G, μ x = if x - a ∈ H then μ a else 0 := fun x ↦ by
          by_cases hx : x - a ∈ H
          · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hx))]
            have := hx a; rwa [add_sub_cancel] at this
          · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hx h))]
            exact (μ.apply_eq_zero_iff x).2 (mt (hsupp_iff x).1 hx)
        rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1; norm_cast; rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij (fun x hx ↦ (⟨x - a, (Finset.mem_filter.1 hx).2⟩ : H))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ sub_left_inj.1 (congrArg Subtype.val h))
          (fun h _ ↦ ⟨a + h.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      have h1 : (Nat.card H : ℝ≥0∞) * μ a = 1 :=
        hsum.symm.trans ((tsum_fintype (fun x ↦ μ x)).symm.trans μ.tsum_coe)
      have hHne : (Nat.card H : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩, inferInstance⟩).ne'
      exact (ENNReal.mul_right_inj hHne (ENNReal.natCast_ne_top _)).1
        (h1.trans (ENNReal.mul_inv_cancel hHne (ENNReal.natCast_ne_top _)).symm)
    have hμ_eq : μ = (uniformSubgroupPMF H).map (a + ·) := by
      ext x; rw [pmf_map_apply_add_left]
      by_cases hx : x - a ∈ H
      · rw [uniformSubgroupPMF_apply_of_mem H hx, ← hμa_val]
        have := hx a; rwa [add_sub_cancel] at this
      · rw [uniformSubgroupPMF_apply_of_notMem H hx]
        exact (μ.apply_eq_zero_iff x).2 (mt (hsupp_iff x).1 hx)
    have hν_final : ν = (uniformSubgroupPMF H).map (b + ·) := by
      ext y; rw [hν_eq a ha y, hμ_eq, pmf_map_apply_add_left, pmf_map_apply_add_left,
        show a - y + b - a = -(y - b) by abel]
      by_cases hy : y - b ∈ H
      · rw [uniformSubgroupPMF_apply_of_mem H (H.neg_mem hy), uniformSubgroupPMF_apply_of_mem H hy]
      · rw [uniformSubgroupPMF_apply_of_notMem H (fun h ↦ hy (by simpa using H.neg_mem h)),
          uniformSubgroupPMF_apply_of_notMem H hy]
    exact ⟨H, a, b, hμ_eq, hν_final⟩
  · rintro ⟨H, a, b, rfl, rfl⟩
    rw [ruzsaDist_map_add_const_left, ruzsaDist_map_add_const_right,
      ruzsaDist_uniformSubgroupPMF_self]

end EntropicRuzsaDist

/-! ### 5. Conditional entropic Ruzsa distances and conditioning bounds -/

section ConditionalRuzsa

variable {G A B C Z : Type*} [AddCommGroup G] [Fintype G] [Fintype A] [Fintype B] [Fintype C]
  [Fintype Z]

/-- Two-sided conditional entropic Ruzsa distance $d(X \mid A ; Y \mid B)$ for independent
joint pairs $(X, A) \sim \rho_1$ and $(Y, B) \sim \rho_2$. -/
@[expose] def condRuzsaDist (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) : ℝ :=
  ∑ a : A, ∑ b : B, (ρ₁.map Prod.snd a).toReal * (ρ₂.map Prod.snd b).toReal *
    (if ha : ρ₁.map Prod.snd a ≠ 0 then
      if hb : ρ₂.map Prod.snd b ≠ 0 then
        ruzsaDist ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
          ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
      else 0 else 0)

/-- Definitional unfolding of `Additive.condRuzsaDist`. -/
lemma condRuzsaDist_def (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) :
    condRuzsaDist ρ₁ ρ₂ = ∑ a : A, ∑ b : B,
      (ρ₁.map Prod.snd a).toReal * (ρ₂.map Prod.snd b).toReal *
        (if ha : ρ₁.map Prod.snd a ≠ 0 then
          if hb : ρ₂.map Prod.snd b ≠ 0 then
            ruzsaDist ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
              ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
          else 0 else 0) := rfl

/-- Nonnegativity of two-sided conditional Ruzsa distance. -/
theorem condRuzsaDist_nonneg (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) : 0 ≤ condRuzsaDist ρ₁ ρ₂ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by split_ifs <;> [exact ruzsaDist_nonneg _ _; exact le_rfl; exact le_rfl])

/-- Symmetry of two-sided conditional Ruzsa distance. -/
theorem condRuzsaDist_comm (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) :
    condRuzsaDist ρ₁ ρ₂ = condRuzsaDist ρ₂ ρ₁ := by
  rw [condRuzsaDist_def, condRuzsaDist_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : ρ₁.map Prod.snd a = 0 <;> by_cases hb : ρ₂.map Prod.snd b = 0
  · simp [ha, hb]
  · simp [ha]
  · simp [hb]
  · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hb, dite_eq_left ha, ruzsaDist_comm]; ring

/-- Conditional-entropy identity for two-sided conditional Ruzsa distance:
$d(X \mid A ; Y \mid B) = H_2(X' - Y' \mid A', B') - \frac{1}{2}(H_2(X \mid A) + H_2(Y \mid B))$. -/
theorem condRuzsaDist_eq (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) :
    condRuzsaDist ρ₁ ρ₂ =
      pmfCondEnt ((ρ₁.prod ρ₂).map fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))) -
        (pmfCondEnt ρ₁ + pmfCondEnt ρ₂) / 2 := by
  classical
  let τ : PMF (G × A × B) := (ρ₁.prod ρ₂).map fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))
  have hsnd : τ.map Prod.snd = (ρ₁.map Prod.snd).prod (ρ₂.map Prod.snd) := by
    rw [PMF.map_comp]; exact PMF.prod_map ρ₁ ρ₂ Prod.snd Prod.snd
  have hfiber : ∀ (a : A) (b : B) (ha : ρ₁.map Prod.snd a ≠ 0) (hb : ρ₂.map Prod.snd b ≠ 0)
      (hab : τ.map Prod.snd (a, b) ≠ 0),
      (τ.fiberCond Prod.snd (a, b) hab).map Prod.fst =
        pmfConvSub ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
          ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst) := by
    intro a b ha hb hab; ext z
    have hτz : τ (z, (a, b)) = ∑ x : G, ρ₁ (x, a) * ρ₂ (x - z, b) := by
      rw [PMF.map_apply, _root_.tsum_prod', tsum_fintype]
      simp_rw [tsum_fintype, PMF.prod_apply, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single a (fun _ _ ha' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha']) (by simp)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single b (fun _ _ hb' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb'])
        (by simp), Finset.sum_eq_single (x - z)
        (fun y _ hy ↦ by have hne : z ≠ x - y := fun h ↦ hy (by rw [h]; abel); simp [hne])
        (by simp)]; simp
    rw [pmf_fiberCond_map_fst_apply, hτz, hsnd, PMF.prod_apply,
      ENNReal.mul_inv (Or.inl ha) (Or.inl ((ρ₁.map Prod.snd).apply_ne_top a)),
      pmfConvSub_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pmf_fiberCond_map_fst_apply, pmf_fiberCond_map_fst_apply]; ring
  rw [pmfCondEnt_eq_sum_fiberCond τ, Fintype.sum_prod_type, pmfCondEnt_eq_sum_fiberCond ρ₁,
    pmfCondEnt_eq_sum_fiberCond ρ₂, condRuzsaDist_def]
  have hlift₁ : ∀ f : A → ℝ, (∑ a, f a) = ∑ a, ∑ b, (ρ₂.map Prod.snd b).toReal * f a := fun f ↦
    Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_mul, (ρ₂.map Prod.snd).sum_toReal_eq_one, one_mul]
  have hlift₂ : ∀ g : B → ℝ, (∑ b, g b) = ∑ a, ∑ b, (ρ₁.map Prod.snd a).toReal * g b := fun g ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← Finset.sum_mul, (ρ₁.map Prod.snd).sum_toReal_eq_one, one_mul]
  rw [hlift₁ (fun a ↦ if ha : ρ₁.map Prod.snd a ≠ 0 then
        (ρ₁.map Prod.snd a).toReal * pmfEntropyBase 2 ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
      else 0),
    hlift₂ (fun b ↦ if hb : ρ₂.map Prod.snd b ≠ 0 then
        (ρ₂.map Prod.snd b).toReal * pmfEntropyBase 2 ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
      else 0),
    ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases ha : ρ₁.map Prod.snd a = 0
  · have hab : τ.map Prod.snd (a, b) = 0 := by rw [hsnd, PMF.prod_apply, ha, zero_mul]
    simp [ha, hab]
  · by_cases hb : ρ₂.map Prod.snd b = 0
    · have hab : τ.map Prod.snd (a, b) = 0 := by rw [hsnd, PMF.prod_apply, hb, mul_zero]
      simp [hb, hab]
    · have hab : τ.map Prod.snd (a, b) ≠ 0 := by rw [hsnd, PMF.prod_apply]; exact mul_ne_zero ha hb
      rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab, dite_eq_left ha, dite_eq_left hb,
        hfiber a b ha hb hab, hsnd, PMF.prod_apply, ENNReal.toReal_mul, ruzsaDist_def]; ring

/-- Conditioning bound for two-sided conditional Ruzsa distance. -/
theorem condRuzsaDist_sub_le (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) :
    condRuzsaDist ρ₁ ρ₂ - ruzsaDist (ρ₁.map Prod.fst) (ρ₂.map Prod.fst) ≤
      (pmfEntropyBase 2 (ρ₁.map Prod.fst) - pmfCondEnt ρ₁ +
        (pmfEntropyBase 2 (ρ₂.map Prod.fst) - pmfCondEnt ρ₂)) / 2 := by
  rw [condRuzsaDist_eq, ruzsaDist_def]
  have hle := pmfCondEnt_le_fst ((ρ₁.prod ρ₂).map fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2)))
  have hfst : ((ρ₁.prod ρ₂).map fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))).map Prod.fst =
      pmfConvSub (ρ₁.map Prod.fst) (ρ₂.map Prod.fst) := by
    rw [PMF.map_comp, pmfConvSub_eq_map_prod, ← PMF.prod_map, PMF.map_comp]; rfl
  rw [hfst] at hle; linarith

/-- One-sided conditional entropic Ruzsa distance $d(X ; Y \mid B)$ between `μ` and `ρ`. -/
@[expose] def condRuzsaDistLeft (μ : PMF G) (ρ : PMF (G × B)) : ℝ :=
  ∑ b : B, if hb : ρ.map Prod.snd b ≠ 0 then
    (ρ.map Prod.snd b).toReal * ruzsaDist μ ((ρ.fiberCond Prod.snd b hb).map Prod.fst)
  else 0

/-- Definitional unfolding of `Additive.condRuzsaDistLeft`. -/
lemma condRuzsaDistLeft_def (μ : PMF G) (ρ : PMF (G × B)) :
    condRuzsaDistLeft μ ρ = ∑ b : B, if hb : ρ.map Prod.snd b ≠ 0 then
      (ρ.map Prod.snd b).toReal * ruzsaDist μ ((ρ.fiberCond Prod.snd b hb).map Prod.fst)
    else 0 := rfl

/-- Nonnegativity of one-sided conditional Ruzsa distance. -/
theorem condRuzsaDistLeft_nonneg (μ : PMF G) (ρ : PMF (G × B)) : 0 ≤ condRuzsaDistLeft μ ρ :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (ruzsaDist_nonneg _ _); exact le_rfl]

private lemma condRuzsaDistLeft_eq_condRuzsaDist (μ : PMF G) (ρ : PMF (G × B)) :
    condRuzsaDistLeft μ ρ = condRuzsaDist (μ.prod (PMF.pure ())) ρ := by
  rw [condRuzsaDistLeft_def, condRuzsaDist_def,
    show (Finset.univ : Finset Unit) = {()} from rfl, Finset.sum_singleton]
  have hsnd : (μ.prod (PMF.pure ())).map Prod.snd () = 1 := by
    rw [PMF.prod_map_snd]; simp [PMF.pure_apply]
  have hu : (μ.prod (PMF.pure ())).map Prod.snd () ≠ 0 := by rw [hsnd]; exact one_ne_zero
  have hfib : ((μ.prod (PMF.pure ())).fiberCond Prod.snd () hu).map Prod.fst = μ := by
    ext x; rw [pmf_fiberCond_map_fst_apply, hsnd, PMF.prod_apply]; simp [PMF.pure_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : ρ.map Prod.snd b = 0
  · simp [hb]
  · rw [dite_eq_left hb, dite_eq_left hu, dite_eq_left hb, hsnd, hfib]; simp

/-- Conditional-entropy identity for `condRuzsaDistLeft`:
$d(X ; Y \mid B) = H_2(X' - Y' \mid B') - \frac{1}{2}(H_2(X) + H_2(Y \mid B))$. -/
theorem condRuzsaDistLeft_eq (μ : PMF G) (ρ : PMF (G × B)) :
    condRuzsaDistLeft μ ρ =
      pmfCondEnt ((μ.prod ρ).map fun p ↦ (p.1 - p.2.1, p.2.2)) -
        (pmfEntropyBase 2 μ + pmfCondEnt ρ) / 2 := by
  rw [condRuzsaDistLeft_eq_condRuzsaDist, condRuzsaDist_eq, pmfCondEnt_prod]; congr 1
  let e : Unit × B ≃ B := Equiv.punitProd B
  have hmap : (((μ.prod (PMF.pure ())).prod ρ).map
      fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))).map (fun q ↦ (q.1, e q.2)) =
      (μ.prod ρ).map fun p ↦ (p.1 - p.2.1, p.2.2) := by
    have hprod : ((μ.prod (PMF.pure ())).prod ρ).map (Prod.map Prod.fst id) = μ.prod ρ := by
      rw [PMF.prod_map, PMF.prod_map_fst, PMF.map_id]
    rw [PMF.map_comp, ← hprod, PMF.map_comp]; rfl
  rw [← pmfCondEnt_map_equiv_right _ e, hmap]

/-- **Conditioning bound for entropic Ruzsa distance**:
$d(X ; Y \mid B) - d(X ; Y) \le \frac{1}{2}(H_2(Y) - H_2(Y \mid B))$. -/
theorem condRuzsaDistLeft_sub_le (μ : PMF G) (ρ : PMF (G × B)) :
    condRuzsaDistLeft μ ρ - ruzsaDist μ (ρ.map Prod.fst) ≤
      (pmfEntropyBase 2 (ρ.map Prod.fst) - pmfCondEnt ρ) / 2 := by
  have h := condRuzsaDist_sub_le (μ.prod (PMF.pure ())) ρ
  rwa [← condRuzsaDistLeft_eq_condRuzsaDist, PMF.prod_map_fst, pmfCondEnt_prod,
    sub_self, zero_add] at h

/-- Translation invariance in the conditioned variable for `condRuzsaDistLeft`. -/
theorem condRuzsaDistLeft_map_add_const_left (μ : PMF G) (ρ : PMF (G × B)) (c : G) :
    condRuzsaDistLeft μ (ρ.map fun p ↦ (p.1 + c, p.2)) = condRuzsaDistLeft μ ρ := by
  rw [condRuzsaDistLeft_def, condRuzsaDistLeft_def]
  have hsnd : (ρ.map fun p ↦ (p.1 + c, p.2)).map Prod.snd = ρ.map Prod.snd := PMF.map_comp ..
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : ρ.map Prod.snd b = 0
  · simp [hsnd, hb]
  · have hb' : (ρ.map fun p ↦ (p.1 + c, p.2)).map Prod.snd b ≠ 0 := by rw [hsnd]; exact hb
    rw [dite_eq_left hb', dite_eq_left hb, hsnd,
      fiberCond_map_eq_map_fiberCond ρ (fun p ↦ (p.1 + c, p.2)) Prod.snd b hb, PMF.map_comp]
    have hcomp : ((ρ.fiberCond Prod.snd b hb).map (Prod.fst ∘ fun p : G × B ↦ (p.1 + c, p.2))) =
        ((ρ.fiberCond Prod.snd b hb).map Prod.fst).map (c + ·) := by
      rw [PMF.map_comp]; congr 1; funext p; simp [add_comm]
    change _ * ruzsaDist μ ((ρ.fiberCond Prod.snd b hb).map
      (Prod.fst ∘ fun p : G × B ↦ (p.1 + c, p.2))) = _
    rw [hcomp, ruzsaDist_map_add_const_right]

/-- Bijection invariance in the conditioning variable for `condRuzsaDistLeft`. -/
theorem condRuzsaDistLeft_map_equiv_right (μ : PMF G) (ρ : PMF (G × B)) (e : B ≃ C) :
    condRuzsaDistLeft μ (ρ.map fun p ↦ (p.1, e p.2)) = condRuzsaDistLeft μ ρ := by
  rw [condRuzsaDistLeft_eq, condRuzsaDistLeft_eq, pmfCondEnt_map_equiv_right ρ e]; congr 1
  have hmap : (μ.prod (ρ.map fun p ↦ (p.1, e p.2))).map (fun p ↦ (p.1 - p.2.1, p.2.2)) =
      ((μ.prod ρ).map fun p ↦ (p.1 - p.2.1, p.2.2)).map fun q ↦ (q.1, e q.2) := by
    rw [show μ.prod (ρ.map fun p ↦ (p.1, e p.2)) =
      (μ.prod ρ).map (Prod.map id fun p ↦ (p.1, e p.2)) by rw [PMF.prod_map, PMF.map_id],
      PMF.map_comp, PMF.map_comp]; rfl
  rw [hmap, pmfCondEnt_map_equiv_right _ e]

/-- **Tower law for `condRuzsaDistLeft`**: averaging over fibers `h = b` equals conditioning on
the pair `(g, h)`. -/
theorem sum_fiberCond_condRuzsaDistLeft {Ω : Type*} (P : PMF Ω) (μ : PMF G) (f : Ω → G)
    (g : Ω → A) (h : Ω → B) :
    (∑ b : B, if hb : P.map h b ≠ 0 then
        (P.map h b).toReal * condRuzsaDistLeft μ ((P.fiberCond h b hb).map fun ω ↦ (f ω, g ω))
      else 0) = condRuzsaDistLeft μ (P.map fun ω ↦ (f ω, (g ω, h ω))) := by
  classical
  rw [condRuzsaDistLeft_def, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : P.map h b = 0
  · rw [dite_eq_right (not_not.2 hb)]; symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hab : (P.map fun ω ↦ (f ω, (g ω, h ω))).map Prod.snd (a, b) = 0 := by
      rw [PMF.map_comp, PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
      by_cases hω : (a, b) = (g ω, h ω)
      · have hhb : h ω = b := (Prod.mk.inj hω).2.symm
        have hle : P ω ≤ ∑' ω', if b = h ω' then P ω' else 0 := by
          simpa [hhb] using le_tsum (f := fun ω' ↦ if b = h ω' then P ω' else 0) ω
        simp [le_antisymm (hle.trans_eq ((PMF.map_apply h P b).symm.trans hb)) zero_le]
      · simp [hω]
    simp [hab]
  · rw [dite_eq_left hb, condRuzsaDistLeft_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set Ps : PMF Ω := P.fiberCond h b hb
    have hm_snd : (Ps.map fun ω ↦ (f ω, g ω)).map Prod.snd a =
        (P.map fun ω ↦ (f ω, (g ω, h ω))).map Prod.snd (a, b) * (P.map h b)⁻¹ := by
      rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ω ↦ ?_
      by_cases hga : g ω = a <;> by_cases hhb : h ω = b <;>
        simp [Ps, PMF.fiberCond_apply, hga, hhb, Ne.symm]
    have hmul_eq : (P.map h b) * ((Ps.map fun ω ↦ (f ω, g ω)).map Prod.snd a) =
        (P.map fun ω ↦ (f ω, (g ω, h ω))).map Prod.snd (a, b) := by
      rw [hm_snd, mul_comm (P.map h b), mul_assoc,
        ENNReal.inv_mul_cancel hb ((P.map h).apply_ne_top b), mul_one]
    by_cases ha : (Ps.map fun ω ↦ (f ω, g ω)).map Prod.snd a = 0
    · have hab : (P.map fun ω ↦ (f ω, (g ω, h ω))).map Prod.snd (a, b) = 0 := by
        rw [← hmul_eq, ha, mul_zero]
      simp [ha, hab]
    · have hab : (P.map fun ω ↦ (f ω, (g ω, h ω))).map Prod.snd (a, b) ≠ 0 := by
        rw [← hmul_eq]; exact mul_ne_zero hb ha
      rw [dite_eq_left ha, dite_eq_left hab, ← mul_assoc, ← ENNReal.toReal_mul, hmul_eq]
      congr 2; ext x
      have hnum : (Ps.map fun ω ↦ (f ω, g ω)) (x, a) =
          (P.map fun ω ↦ (f ω, (g ω, h ω))) (x, (a, b)) * (P.map h b)⁻¹ := by
        rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun ω ↦ ?_
        by_cases hfx : f ω = x <;> by_cases hga : g ω = a <;> by_cases hhb : h ω = b <;>
          simp [Ps, PMF.fiberCond_apply, hfx, hga, hhb, Ne.symm]
      rw [pmf_fiberCond_map_fst_apply, pmf_fiberCond_map_fst_apply, hnum, hm_snd,
        ENNReal.mul_inv (Or.inl hab) (Or.inl ((P.map _).map Prod.snd |>.apply_ne_top _)),
        inv_inv, mul_assoc, mul_left_comm (P.map h b)⁻¹,
        ENNReal.inv_mul_cancel hb ((P.map h).apply_ne_top b), mul_one]

/-- Right one-sided conditional entropic Ruzsa distance $d(X \mid A ; Y)$. -/
@[expose] def condRuzsaDistRight (ρ : PMF (G × A)) (ν : PMF G) : ℝ :=
  ∑ a : A, if ha : ρ.map Prod.snd a ≠ 0 then
    (ρ.map Prod.snd a).toReal * ruzsaDist ((ρ.fiberCond Prod.snd a ha).map Prod.fst) ν
  else 0

/-- Definitional unfolding of `Additive.condRuzsaDistRight`. -/
lemma condRuzsaDistRight_def (ρ : PMF (G × A)) (ν : PMF G) :
    condRuzsaDistRight ρ ν = ∑ a : A, if ha : ρ.map Prod.snd a ≠ 0 then
      (ρ.map Prod.snd a).toReal * ruzsaDist ((ρ.fiberCond Prod.snd a ha).map Prod.fst) ν
    else 0 := rfl

/-- Symmetry between left and right one-sided conditional Ruzsa distances. -/
theorem condRuzsaDistRight_eq_left (ρ : PMF (G × A)) (ν : PMF G) :
    condRuzsaDistRight ρ ν = condRuzsaDistLeft ν ρ :=
  Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [rw [ruzsaDist_comm]; rfl]

/-- Conditioning bound for `condRuzsaDistRight`. -/
theorem condRuzsaDistRight_sub_le (ρ : PMF (G × A)) (ν : PMF G) :
    condRuzsaDistRight ρ ν - ruzsaDist (ρ.map Prod.fst) ν ≤
      (pmfEntropyBase 2 (ρ.map Prod.fst) - pmfCondEnt ρ) / 2 := by
  rw [condRuzsaDistRight_eq_left, ruzsaDist_comm]; exact condRuzsaDistLeft_sub_le ν ρ

/-- Shared-conditioning Ruzsa distance $\sum_z P(Z=z)\, d(X \mid Z=z ; Y \mid Z=z)$. -/
@[expose] def sameCondRuzsaDist (ρ : PMF ((G × G) × Z)) : ℝ :=
  ∑ z : Z, if hz : ρ.map Prod.snd z ≠ 0 then
    (ρ.map Prod.snd z).toReal *
      ruzsaDist (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.fst)
        (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.snd)
  else 0

/-- Definitional unfolding of `Additive.sameCondRuzsaDist`. -/
lemma sameCondRuzsaDist_def (ρ : PMF ((G × G) × Z)) :
    sameCondRuzsaDist ρ = ∑ z : Z, if hz : ρ.map Prod.snd z ≠ 0 then
      (ρ.map Prod.snd z).toReal *
        ruzsaDist (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.fst)
          (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.snd)
    else 0 := rfl

/-- Nonnegativity of `sameCondRuzsaDist`. -/
theorem sameCondRuzsaDist_nonneg (ρ : PMF ((G × G) × Z)) : 0 ≤ sameCondRuzsaDist ρ :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (ruzsaDist_nonneg _ _); exact le_rfl]

/-- Bijection invariance in the shared conditioning variable for `sameCondRuzsaDist`. -/
theorem sameCondRuzsaDist_map_equiv_right (ρ : PMF ((G × G) × Z)) (e : Z ≃ C) :
    sameCondRuzsaDist (ρ.map fun p ↦ (p.1, e p.2)) = sameCondRuzsaDist ρ := by
  rw [sameCondRuzsaDist_def, sameCondRuzsaDist_def, ← e.sum_comp]
  have hsnd : (ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd = (ρ.map Prod.snd).map e := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz_eq : (ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd (e z) = ρ.map Prod.snd z := by
    rw [hsnd, pmf_map_apply_eq_of_equiv _ e, e.symm_apply_apply]
  by_cases hz : ρ.map Prod.snd z = 0
  · simp [hz_eq, hz]
  · have hze : (ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd (e z) ≠ 0 := by rw [hz_eq]; exact hz
    rw [dite_eq_left hze, dite_eq_left hz, hz_eq]
    have hfib : ((ρ.map fun p ↦ (p.1, e p.2)).fiberCond Prod.snd (e z) hze).map Prod.fst =
        (ρ.fiberCond Prod.snd z hz).map Prod.fst := by
      have h1 := fiberCond_map_eq_map_fiberCond ρ (fun p ↦ (p.1, e p.2)) Prod.snd (e z)
        (by rw [← PMF.map_comp]; exact hze)
      have h2 : ρ.fiberCond (Prod.snd ∘ fun p : (G × G) × Z ↦ (p.1, e p.2)) (e z)
          (by rw [← PMF.map_comp]; exact hze) = ρ.fiberCond Prod.snd z hz := by
        ext p; rw [PMF.fiberCond_apply, PMF.fiberCond_apply, ← PMF.map_comp, hz_eq]
        congr 2; ext q; simp [e.injective.eq_iff]
      rw [h1, h2, PMF.map_comp]; rfl
    rw [hfib]

end ConditionalRuzsa

/-! ### 6. Concrete witnesses on `ZMod 2` -/

section Witnesses

/-- On `ZMod 2`, `ruzsaDist (PMF.pure 0) (PMF.uniformFintype (ZMod 2)) = 1 / 2`. -/
theorem ruzsaDist_zmod_two_pure_uniform :
    ruzsaDist (PMF.pure (0 : ZMod 2)) (PMF.uniformFintype (ZMod 2)) = 1 / 2 := by
  rw [ruzsaDist_eq_entropicRuzsaDist_div_log_two, entropicRuzsaDist_pure_left, div_right_comm,
    ← pmfEntropyBase_two_eq_pmfEntropy_div_log, pmfEntropyBase_two_uniformFintype,
    ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]

/-- Concrete non-vacuity witnesses on `ZMod 2` (zero self-distance and strictly positive pair). -/
theorem exists_ruzsaDist_zmod_two_zero_and_pos :
    ruzsaDist (uniformSubgroupPMF (⊤ : AddSubgroup (ZMod 2)))
        (uniformSubgroupPMF (⊤ : AddSubgroup (ZMod 2))) = 0 ∧
      0 < ruzsaDist (PMF.pure (0 : ZMod 2)) (PMF.uniformFintype (ZMod 2)) :=
  ⟨ruzsaDist_uniformSubgroupPMF_self _, by rw [ruzsaDist_zmod_two_pure_uniform]; norm_num⟩

end Witnesses

end Additive

end
