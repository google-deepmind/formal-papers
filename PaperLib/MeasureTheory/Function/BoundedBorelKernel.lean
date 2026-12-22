module

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Markov Kernel Operators, Monotone Convergence, and Hahn--Banach Functionals on Bounded Borel Maps

This module develops the functional-analytic and order-theoretic infrastructure for bounded Borel
real-valued functions `MeasureTheory.BoundedBorelMap X ℝ` and Markov kernels
`ProbabilityTheory.Kernel α β` under standard Lean axioms:

1. **Constant-map continuous linear embedding and pointwise bounded constructor**:
   `constCLM : E →L[ℝ] BoundedBorelMap X E` is a contraction, and `ofPointwiseBdd` packages
   measurable real-valued functions bounded in absolute value by an arbitrary constant.
2. **Markov kernel transition operators**: any Markov kernel `κ : ProbabilityTheory.Kernel α β`
   induces a contractive, positive, constant-preserving continuous `ℝ`-linear operator
   `kernelCLM κ : BoundedBorelMap β ℝ →L[ℝ] BoundedBorelMap α ℝ` satisfying `kernelCLM_id` and
   `kernelCLM_comp`.
3. **Monotone pointwise convergence and supremum interchange**: bounded monotone sequences in
   `BoundedBorelMap X ℝ` admit a measurable bounded pointwise supremum `iSupSeq`, `kernelCLM κ`
   respects monotone pointwise convergence via dominated convergence
   (`tendsto_kernelCLM_of_monotone`), and monotone sequences of suprema commute with `⨆`
   (`tendsto_iSup_of_monotone`).
4. **Positive norm-one Hahn--Banach functionals attaining `⨆` and `⨅`**: on any nonempty measurable
   space `X`, any `f₀ : BoundedBorelMap X ℝ` admits positive, constant-preserving continuous
   linear functionals of norm at most `1` attaining `⨆ x, f₀ x` and `⨅ x, f₀ x`, together with
   constant-valued operator lifts `BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap Y ℝ`.
5. **Non-vacuity witnesses**: explicit non-constant witnesses on `Bool` for `kernelCLM` and
   `exists_pos_norm_le_one_functional_iSup`.

## Main declarations

- `MeasureTheory.BoundedBorelMap.constCLM`, `MeasureTheory.BoundedBorelMap.constCLM_apply`,
  `MeasureTheory.BoundedBorelMap.norm_constCLM_le`,
  `MeasureTheory.BoundedBorelMap.ofPointwiseBdd`,
  `MeasureTheory.BoundedBorelMap.ofPointwiseBdd_apply`.
- `MeasureTheory.BoundedBorelMap.kernelCLM`, `MeasureTheory.BoundedBorelMap.kernelCLM_def`,
  `MeasureTheory.BoundedBorelMap.kernelCLM_apply`,
  `MeasureTheory.BoundedBorelMap.norm_kernelCLM_le`,
  `MeasureTheory.BoundedBorelMap.norm_kernelCLM_apply_le`,
  `MeasureTheory.BoundedBorelMap.kernelCLM_nonneg`,
  `MeasureTheory.BoundedBorelMap.kernelCLM_mono`,
  `MeasureTheory.BoundedBorelMap.kernelCLM_const`,
  `MeasureTheory.BoundedBorelMap.kernelCLM_id`,
  `MeasureTheory.BoundedBorelMap.kernelCLM_comp`.
- `MeasureTheory.BoundedBorelMap.iSupSeq`, `MeasureTheory.BoundedBorelMap.iSupSeq_apply`,
  `MeasureTheory.BoundedBorelMap.le_iSupSeq`, `MeasureTheory.BoundedBorelMap.iSupSeq_le`,
  `MeasureTheory.BoundedBorelMap.tendsto_iSupSeq`,
  `MeasureTheory.BoundedBorelMap.tendsto_kernelCLM_of_monotone`,
  `MeasureTheory.BoundedBorelMap.tendsto_iSup_of_monotone`.
- `MeasureTheory.BoundedBorelMap.exists_pos_norm_le_one_functional_iSup`,
  `MeasureTheory.BoundedBorelMap.exists_pos_norm_le_one_functional_iInf`,
  `MeasureTheory.BoundedBorelMap.exists_pos_norm_le_one_op_const_iSup`,
  `MeasureTheory.BoundedBorelMap.exists_pos_norm_le_one_op_const_iInf`.
- `MeasureTheory.BoundedBorelMap.exists_kernelCLM_witness_bool`,
  `MeasureTheory.BoundedBorelMap.exists_pos_norm_le_one_functional_iSup_witness_bool`.

## References

* Jongmin Lee, Ernest K. Ryu, *Accelerating Value Iteration with Anchoring*, arXiv:2305.16569
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace MeasureTheory.BoundedBorelMap

section ConstantAndBounded

variable {X : Type*} {E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Constant bounded Borel map `c ↦ const c` as a contractive continuous `ℝ`-linear map. -/
def constCLM : E →L[ℝ] BoundedBorelMap X E :=
  LinearMap.mkContinuous
    { toFun := const
      map_add' := fun a b ↦ by ext x; simp [const_apply]
      map_smul' := fun c a ↦ by ext x; simp [const_apply] }
    1 fun c ↦ by
      change ‖(const c : BoundedBorelMap X E)‖ ≤ 1 * ‖c‖
      rw [one_mul]
      exact norm_const_le c

/-- Applying `constCLM` to `c` produces the constant bounded Borel map `const c`. -/
@[simp, grind =]
theorem constCLM_apply (c : E) : (constCLM (X := X) c : BoundedBorelMap X E) = const c := by rfl

/-- The constant-map embedding `constCLM` has operator norm at most `1`. -/
theorem norm_constCLM_le : ‖(constCLM : E →L[ℝ] BoundedBorelMap X E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Bundle a measurable real-valued map `f : X → ℝ` with an arbitrary uniform pointwise bound
`∃ B, ∀ x, |f x| ≤ B` into `BoundedBorelMap X ℝ`. -/
def ofPointwiseBdd (f : X → ℝ) (hf : Measurable f) (hbound : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    BoundedBorelMap X ℝ :=
  ofFunction f hf <| hbound.elim fun B hB ↦
    ⟨max B 0, le_max_right B 0, fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (hB x).trans (le_max_left B 0)⟩

/-- Evaluation of `ofPointwiseBdd f hf hbound` at `x` returns `f x`. -/
@[simp, grind =]
theorem ofPointwiseBdd_apply (f : X → ℝ) (hf : Measurable f)
    (hbound : ∃ B : ℝ, ∀ x, |f x| ≤ B) (x : X) :
    ofPointwiseBdd f hf hbound x = f x :=
  ofFunction_apply f hf _ x

end ConstantAndBounded

section MarkovKernel

variable {α : Type*} {β : Type*} {γ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private lemma abs_integral_kernel_le_norm (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedBorelMap β ℝ) (x : α) :
    |∫ y, f y ∂(κ x)| ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const
    (μ := κ x) (f := fun y ↦ f y) (C := ‖f‖)
    (Eventually.of_forall (norm_coe_le_norm f))
  simpa [Real.norm_eq_abs, Measure.real] using h

/-- Markov transition operator `f ↦ (x ↦ ∫ y, f y ∂(κ x))` on bounded Borel real-valued maps
associated with a Markov kernel `κ : ProbabilityTheory.Kernel α β`. -/
def kernelCLM (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ] :
    BoundedBorelMap β ℝ →L[ℝ] BoundedBorelMap α ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ofFunction (fun x ↦ ∫ y, f y ∂(κ x))
          (StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable).measurable
          ⟨‖f‖, norm_nonneg f, fun x ↦ by
            rw [Real.norm_eq_abs]
            exact abs_integral_kernel_le_norm κ f x⟩
      map_add' := fun f g ↦ by
        ext x
        change ofFunction (fun x ↦ ∫ y, (f + g) y ∂(κ x)) _ _ x =
          ofFunction (fun x ↦ ∫ y, f y ∂(κ x)) _ _ x +
            ofFunction (fun x ↦ ∫ y, g y ∂(κ x)) _ _ x
        simp only [ofFunction_apply, add_apply]
        exact integral_add (f.integrable (κ x)) (g.integrable (κ x))
      map_smul' := fun c f ↦ by
        ext x
        change ofFunction (fun x ↦ ∫ y, (c • f) y ∂(κ x)) _ _ x =
          c * ofFunction (fun x ↦ ∫ y, f y ∂(κ x)) _ _ x
        simp only [ofFunction_apply, smul_apply, smul_eq_mul]
        exact integral_const_mul c (fun y ↦ f y) }
    1 fun f ↦ by
      rw [one_mul]
      refine (norm_le (norm_nonneg f)).2 fun x ↦ ?_
      change ‖ofFunction (fun x ↦ ∫ y, f y ∂(κ x)) _ _ x‖ ≤ ‖f‖
      rw [ofFunction_apply, Real.norm_eq_abs]
      exact abs_integral_kernel_le_norm κ f x

/-- Function-level unfolding of `kernelCLM κ f`. -/
theorem kernelCLM_def (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedBorelMap β ℝ) :
    ⇑(kernelCLM κ f) = fun x ↦ ∫ y, f y ∂(κ x) :=
  funext fun x ↦ ofFunction_apply _ _ _ x

/-- Pointwise evaluation of `kernelCLM κ f` at `x` is `∫ y, f y ∂(κ x)`. -/
@[simp, grind =]
theorem kernelCLM_apply (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedBorelMap β ℝ) (x : α) :
    kernelCLM κ f x = ∫ y, f y ∂(κ x) :=
  ofFunction_apply _ _ _ x

/-- A Markov kernel transition operator has operator norm at most `1`. -/
theorem norm_kernelCLM_le (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] : ‖kernelCLM κ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- A Markov kernel transition operator is contractive on supremum norms. -/
theorem norm_kernelCLM_apply_le (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedBorelMap β ℝ) :
    ‖kernelCLM κ f‖ ≤ ‖f‖ :=
  (norm_le (norm_nonneg f)).2 fun x ↦ by
    rw [kernelCLM_apply, Real.norm_eq_abs]
    exact abs_integral_kernel_le_norm κ f x

/-- A Markov kernel transition operator preserves pointwise nonnegativity. -/
theorem kernelCLM_nonneg (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] {f : BoundedBorelMap β ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : α) : 0 ≤ kernelCLM κ f x := by
  rw [kernelCLM_apply]
  exact integral_nonneg fun y ↦ hf y

/-- A Markov kernel transition operator is monotone with respect to pointwise order. -/
theorem kernelCLM_mono (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] {f g : BoundedBorelMap β ℝ}
    (hfg : ∀ y, f y ≤ g y) (x : α) : kernelCLM κ f x ≤ kernelCLM κ g x := by
  rw [kernelCLM_apply, kernelCLM_apply]
  exact integral_mono (f.integrable (κ x)) (g.integrable (κ x)) hfg

/-- A Markov kernel transition operator preserves constant bounded Borel maps. -/
@[simp, grind =]
theorem kernelCLM_const (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] (c : ℝ) :
    kernelCLM κ (const c) = const c := by
  ext x
  simp [kernelCLM_apply, const_apply, Measure.real]

/-- The Markov transition operator of the identity kernel is the identity operator. -/
@[simp]
theorem kernelCLM_id :
    kernelCLM (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel α α) =
      ContinuousLinearMap.id ℝ (BoundedBorelMap α ℝ) := by
  ext f x
  rw [kernelCLM_apply, ProbabilityTheory.Kernel.id_apply, ContinuousLinearMap.id_apply]
  exact integral_dirac' f x f.measurable.stronglyMeasurable

/-- Contravariant functoriality of `kernelCLM` under kernel composition `η ∘ₖ κ`. -/
theorem kernelCLM_comp (κ : ProbabilityTheory.Kernel α β) (η : ProbabilityTheory.Kernel β γ)
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η] :
    kernelCLM (η ∘ₖ κ) = (kernelCLM κ).comp (kernelCLM η) := by
  ext f x
  rw [kernelCLM_apply, ContinuousLinearMap.comp_apply, kernelCLM_apply]
  rw [ProbabilityTheory.Kernel.integral_comp (f.integrable ((η ∘ₖ κ) x))]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  rw [kernelCLM_apply]

end MarkovKernel

section MonotoneConvergence

private lemma bddAbove_range_seq_apply {X : Type*} [MeasurableSpace X]
    (f : ℕ → BoundedBorelMap X ℝ) (hf_bdd : ∃ B : ℝ, ∀ n x, |f n x| ≤ B) (x : X) :
    BddAbove (Set.range fun n ↦ f n x) := by
  obtain ⟨B, hB⟩ := hf_bdd
  exact ⟨B, fun _ ⟨n, hn⟩ ↦ hn ▸ (le_abs_self (f n x)).trans (hB n x)⟩

/-- Pointwise supremum of a uniformly bounded monotone sequence of real-valued bounded Borel
maps. -/
def iSupSeq {X : Type*} [MeasurableSpace X] (f : ℕ → BoundedBorelMap X ℝ)
    (hf_mono : ∀ n x, f n x ≤ f (n + 1) x) (hf_bdd : ∃ B : ℝ, ∀ n x, |f n x| ≤ B) :
    BoundedBorelMap X ℝ :=
  ofPointwiseBdd (fun x ↦ ⨆ n, f n x) (Measurable.iSup fun n ↦ (f n).measurable) <| by
    obtain ⟨B, hB⟩ := hf_bdd
    refine ⟨B, fun x ↦ abs_le.2 ⟨?_, ?_⟩⟩
    · have hmono : Monotone (fun n ↦ f n x) := monotone_nat_of_le_succ fun n ↦ hf_mono n x
      have hlim : Tendsto (fun n ↦ f n x) atTop (𝓝 (⨆ n, f n x)) :=
        tendsto_atTop_ciSup hmono (bddAbove_range_seq_apply f ⟨B, hB⟩ x)
      exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ neg_le_of_abs_le (hB n x))
    · exact ciSup_le fun n ↦ (le_abs_self (f n x)).trans (hB n x)

/-- Evaluation of `iSupSeq` at `x` returns the pointwise supremum `⨆ n, f n x`. -/
@[simp, grind =]
theorem iSupSeq_apply {X : Type*} [MeasurableSpace X] (f : ℕ → BoundedBorelMap X ℝ)
    (hf_mono : ∀ n x, f n x ≤ f (n + 1) x) (hf_bdd : ∃ B : ℝ, ∀ n x, |f n x| ≤ B) (x : X) :
    iSupSeq f hf_mono hf_bdd x = ⨆ n, f n x :=
  ofPointwiseBdd_apply _ _ _ x

/-- Every term of a bounded monotone sequence lies pointwise below `iSupSeq`. -/
theorem le_iSupSeq {X : Type*} [MeasurableSpace X] (f : ℕ → BoundedBorelMap X ℝ)
    (hf_mono : ∀ n x, f n x ≤ f (n + 1) x) (hf_bdd : ∃ B : ℝ, ∀ n x, |f n x| ≤ B)
    (n : ℕ) (x : X) : f n x ≤ iSupSeq f hf_mono hf_bdd x := by
  rw [iSupSeq_apply]
  exact le_ciSup (bddAbove_range_seq_apply f hf_bdd x) n

/-- Any pointwise upper bound on every term of a bounded monotone sequence bounds `iSupSeq`. -/
theorem iSupSeq_le {X : Type*} [MeasurableSpace X] (f : ℕ → BoundedBorelMap X ℝ)
    (hf_mono : ∀ n x, f n x ≤ f (n + 1) x) (hf_bdd : ∃ B : ℝ, ∀ n x, |f n x| ≤ B)
    {x : X} {c : ℝ} (hc : ∀ n, f n x ≤ c) : iSupSeq f hf_mono hf_bdd x ≤ c := by
  rw [iSupSeq_apply]
  exact ciSup_le hc

/-- Each term of a bounded monotone sequence converges pointwise to `iSupSeq`. -/
theorem tendsto_iSupSeq {X : Type*} [MeasurableSpace X] (f : ℕ → BoundedBorelMap X ℝ)
    (hf_mono : ∀ n x, f n x ≤ f (n + 1) x) (hf_bdd : ∃ B : ℝ, ∀ n x, |f n x| ≤ B)
    (x : X) : Tendsto (fun n ↦ f n x) atTop (𝓝 (iSupSeq f hf_mono hf_bdd x)) := by
  rw [iSupSeq_apply]
  exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ hf_mono n x)
    (bddAbove_range_seq_apply f hf_bdd x)

/-- Monotone pointwise convergence is preserved by every Markov kernel operator `kernelCLM κ`. -/
theorem tendsto_kernelCLM_of_monotone {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ]
    (f : ℕ → BoundedBorelMap β ℝ) (g : BoundedBorelMap β ℝ)
    (hf_mono : ∀ n y, f n y ≤ f (n + 1) y)
    (hlim : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) (x : α) :
    Tendsto (fun n ↦ kernelCLM κ (f n) x) atTop (𝓝 (kernelCLM κ g x)) := by
  simp_rw [kernelCLM_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max ‖f 0‖ ‖g‖)
    (fun n ↦ (f n).measurable.aestronglyMeasurable) (integrable_const (μ := κ x) _) ?_
    (Eventually.of_forall hlim)
  intro n
  refine Eventually.of_forall fun y ↦ ?_
  have hmono_y : Monotone (fun m ↦ f m y) := monotone_nat_of_le_succ fun m ↦ hf_mono m y
  have h0n : f 0 y ≤ f n y := hmono_y (Nat.zero_le n)
  have hng : f n y ≤ g y := hmono_y.ge_of_tendsto (hlim y) n
  have h0_bound : -max ‖f 0‖ ‖g‖ ≤ f 0 y := by
    have h0_abs : |f 0 y| ≤ ‖f 0‖ := by
      simpa only [Real.norm_eq_abs] using norm_coe_le_norm (f 0) y
    exact (neg_le_neg (le_max_left ‖f 0‖ ‖g‖)).trans (neg_le_of_abs_le h0_abs)
  have hg_bound : g y ≤ max ‖f 0‖ ‖g‖ := by
    have hg_abs : |g y| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using norm_coe_le_norm g y
    exact (le_abs_self (g y)).trans (hg_abs.trans (le_max_right ‖f 0‖ ‖g‖))
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨h0_bound.trans h0n, hng.trans hg_bound⟩

/-- Supremum interchange for a monotone pointwise convergent family of functions `W : ℕ → ι → ℝ`
whose limit `Wlim` is bounded above. -/
theorem tendsto_iSup_of_monotone {ι : Type*} [Nonempty ι] {W : ℕ → ι → ℝ} {Wlim : ι → ℝ}
    (hmono : ∀ n i, W n i ≤ W (n + 1) i)
    (hlim : ∀ i, Tendsto (fun n ↦ W n i) atTop (𝓝 (Wlim i)))
    (hbdd : BddAbove (Set.range Wlim)) :
    Tendsto (fun n ↦ ⨆ i, W n i) atTop (𝓝 (⨆ i, Wlim i)) := by
  have hle : ∀ n i, W n i ≤ Wlim i := fun n i ↦
    (monotone_nat_of_le_succ fun m ↦ hmono m i).ge_of_tendsto (hlim i) n
  have hbdd_n : ∀ n, BddAbove (Set.range (W n)) := by
    intro n
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, fun _ ⟨i, hi⟩ ↦ hi ▸ (hle n i).trans (hM ⟨i, rfl⟩)⟩
  have hS_mono : Monotone (fun n ↦ ⨆ i, W n i) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    exact ciSup_le fun i ↦ (hmono n i).trans (le_ciSup (hbdd_n (n + 1)) i)
  have hS_le : ∀ n, (⨆ i, W n i) ≤ ⨆ i, Wlim i := fun n ↦
    ciSup_le fun i ↦ (hle n i).trans (le_ciSup hbdd i)
  have hS_bdd : BddAbove (Set.range fun n ↦ ⨆ i, W n i) :=
    ⟨⨆ i, Wlim i, fun _ ⟨n, hn⟩ ↦ hn ▸ hS_le n⟩
  have hS_eq : (⨆ n, ⨆ i, W n i) = ⨆ i, Wlim i := by
    refine le_antisymm (ciSup_le hS_le) (ciSup_le fun i ↦ ?_)
    refine le_of_tendsto (hlim i) (Eventually.of_forall fun n ↦ ?_)
    exact (le_ciSup (hbdd_n n) i).trans (le_ciSup hS_bdd n)
  simpa only [hS_eq] using tendsto_atTop_ciSup hS_mono hS_bdd

end MonotoneConvergence

section HahnBanach

private lemma bddAbove_range_apply {X : Type*} [MeasurableSpace X]
    (f : BoundedBorelMap X ℝ) : BddAbove (Set.range fun x ↦ f x) :=
  ⟨‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ (le_abs_self (f x)).trans
    (by simpa only [Real.norm_eq_abs] using norm_coe_le_norm f x)⟩

private lemma bddBelow_range_apply {X : Type*} [MeasurableSpace X]
    (f : BoundedBorelMap X ℝ) : BddBelow (Set.range fun x ↦ f x) :=
  ⟨-‖f‖, fun _ ⟨x, hx⟩ ↦ hx ▸ neg_le_of_abs_le
    (by simpa only [Real.norm_eq_abs] using norm_coe_le_norm f x)⟩

private lemma iSup_apply_le_norm {X : Type*} [MeasurableSpace X] [Nonempty X]
    (f : BoundedBorelMap X ℝ) : (⨆ x, f x) ≤ ‖f‖ :=
  ciSup_le fun x ↦ (le_abs_self (f x)).trans
    (by simpa only [Real.norm_eq_abs] using norm_coe_le_norm f x)

private lemma iSup_smul_pos {X : Type*} [MeasurableSpace X] [Nonempty X]
    {c : ℝ} (hc : 0 < c) (f : BoundedBorelMap X ℝ) :
    (⨆ x, (c • f) x) = c * (⨆ x, f x) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_range_apply f) x) hc.le
  · refine (le_inv_mul_iff₀ hc).mp (ciSup_le fun x ↦ ?_)
    refine (le_inv_mul_iff₀ hc).mpr ?_
    simpa only [smul_apply, smul_eq_mul] using le_ciSup (bddAbove_range_apply (c • f)) x

/-- Given `f₀ : BoundedBorelMap X ℝ` on a nonempty measurable space `X`, there exists a positive,
constant-preserving continuous `ℝ`-linear functional `φ : BoundedBorelMap X ℝ →L[ℝ] ℝ` with
`‖φ‖ ≤ 1` attaining `φ f₀ = ⨆ x, f₀ x`. -/
theorem exists_pos_norm_le_one_functional_iSup {X : Type*} [MeasurableSpace X] [Nonempty X]
    (f₀ : BoundedBorelMap X ℝ) :
    ∃ φ : BoundedBorelMap X ℝ →L[ℝ] ℝ,
      ‖φ‖ ≤ 1 ∧
      (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ φ f) ∧
      (∀ c : ℝ, φ (const c) = c) ∧
      φ f₀ = ⨆ x, f₀ x := by
  by_cases hf₀ : f₀ = 0
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨evalCLM x₀, norm_evalCLM_le x₀, fun f hf ↦ ?_, fun c ↦ ?_, ?_⟩
    · rw [evalCLM_apply]
      exact hf x₀
    · rw [evalCLM_apply, const_apply]
    · subst hf₀
      simp [evalCLM_apply, zero_apply, ciSup_const]
  · let N : BoundedBorelMap X ℝ → ℝ := fun f ↦ ⨆ x, f x
    have hN_hom : ∀ c : ℝ, 0 < c → ∀ f, N (c • f) = c * N f :=
      fun c hc f ↦ iSup_smul_pos hc f
    have hN_add : ∀ f g, N (f + g) ≤ N f + N g := fun f g ↦
      ciSup_le fun x ↦ add_le_add
        (le_ciSup (bddAbove_range_apply f) x)
        (le_ciSup (bddAbove_range_apply g) x)
    let e := LinearEquiv.toSpanNonzeroSingleton ℝ (BoundedBorelMap X ℝ) f₀ hf₀
    let fPart : BoundedBorelMap X ℝ →ₗ.[ℝ] ℝ :=
      ⟨Submodule.span ℝ {f₀},
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (N f₀)).comp e.symm.toLinearMap⟩
    have hfPart_le : ∀ u : fPart.domain, fPart u ≤ N u := by
      intro u
      let c : ℝ := e.symm u
      have hu : (u : BoundedBorelMap X ℝ) = c • f₀ := by
        simp [c, e]
      have hfPart_u : fPart u = c * N f₀ := by
        simp [fPart, c]
      rw [hfPart_u, hu]
      rcases lt_trichotomy c 0 with hc | hc | hc
      · obtain ⟨x₀⟩ := ‹Nonempty X›
        calc c * N f₀ ≤ c * f₀ x₀ :=
              mul_le_mul_of_nonpos_left (le_ciSup (bddAbove_range_apply f₀) x₀) hc.le
          _ = (c • f₀) x₀ := by rw [smul_apply, smul_eq_mul]
          _ ≤ N (c • f₀) := le_ciSup (bddAbove_range_apply (c • f₀)) x₀
      · rw [hc, zero_mul, zero_smul]
        simp [N, zero_apply, ciSup_const]
      · rw [hN_hom c hc f₀]
    obtain ⟨φ₀, hφ₀_ext, hφ₀_le⟩ :=
      exists_extension_of_le_sublinear fPart N hN_hom hN_add hfPart_le
    have hφ₀_bound : ∀ f, |φ₀ f| ≤ 1 * ‖f‖ := by
      intro f
      rw [one_mul]
      refine abs_le.2 ⟨?_, (hφ₀_le f).trans (iSup_apply_le_norm f)⟩
      have hneg := (hφ₀_le (-f)).trans (iSup_apply_le_norm (-f))
      rw [map_neg, norm_neg] at hneg
      linarith
    let φ : BoundedBorelMap X ℝ →L[ℝ] ℝ := φ₀.mkContinuous 1 hφ₀_bound
    refine ⟨φ, LinearMap.mkContinuous_norm_le _ zero_le_one _, fun f hf ↦ ?_, fun c ↦ ?_, ?_⟩
    · have hneg : -φ f ≤ 0 := by
        calc -φ f = φ₀ (-f) := by simp [φ, map_neg]
          _ ≤ N (-f) := hφ₀_le (-f)
          _ ≤ 0 := ciSup_le fun x ↦ neg_nonpos.2 (hf x)
      linarith
    · have hle : φ (const c) ≤ c := by
        calc φ (const c) = φ₀ (const c) := rfl
          _ ≤ N (const c) := hφ₀_le (const c)
          _ = c := by simp [N, const_apply, ciSup_const]
      have hge : -φ (const c) ≤ -c := by
        calc -φ (const c) = φ₀ (-const c) := by simp [φ, map_neg]
          _ ≤ N (-const c) := hφ₀_le (-const c)
          _ = -c := by simp [N, neg_apply, const_apply, ciSup_const]
      linarith
    · let u₀ : fPart.domain := ⟨f₀, Submodule.subset_span (Set.mem_singleton f₀)⟩
      have he1 : e.symm u₀ = 1 :=
        e.symm_apply_eq.mpr (Subtype.ext (one_smul ℝ f₀).symm)
      change φ₀ u₀ = N f₀
      rw [hφ₀_ext u₀]
      simp [fPart, he1]

/-- Given `f₀ : BoundedBorelMap X ℝ` on a nonempty measurable space `X`, there exists a positive,
constant-preserving continuous `ℝ`-linear functional `φ : BoundedBorelMap X ℝ →L[ℝ] ℝ` with
`‖φ‖ ≤ 1` attaining `φ f₀ = ⨅ x, f₀ x`. -/
theorem exists_pos_norm_le_one_functional_iInf {X : Type*} [MeasurableSpace X] [Nonempty X]
    (f₀ : BoundedBorelMap X ℝ) :
    ∃ φ : BoundedBorelMap X ℝ →L[ℝ] ℝ,
      ‖φ‖ ≤ 1 ∧
      (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ φ f) ∧
      (∀ c : ℝ, φ (const c) = c) ∧
      φ f₀ = ⨅ x, f₀ x := by
  obtain ⟨φ, hnorm, hpos, hconst, hsup⟩ := exists_pos_norm_le_one_functional_iSup (-f₀)
  refine ⟨φ, hnorm, hpos, hconst, ?_⟩
  have hneg_sup : (⨆ x, (-f₀) x) = -⨅ x, f₀ x := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun x ↦ neg_le_neg (ciInf_le (bddBelow_range_apply f₀) x)
    · refine neg_le.mp (le_ciInf fun x ↦ neg_le.mp ?_)
      exact le_ciSup (bddAbove_range_apply (-f₀)) x
  rw [map_neg, hneg_sup] at hsup
  linarith

/-- Given `f₀ : BoundedBorelMap X ℝ` on a nonempty measurable space `X` and any measurable space
`Y`, there exists a positive, constant-preserving contractive operator
`P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap Y ℝ` sending `f₀` to the constant function
`⨆ x, f₀ x`. -/
theorem exists_pos_norm_le_one_op_const_iSup {X : Type*} {Y : Type*}
    [MeasurableSpace X] [Nonempty X] [MeasurableSpace Y] (f₀ : BoundedBorelMap X ℝ) :
    ∃ P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap Y ℝ,
      ‖P‖ ≤ 1 ∧
      (∀ f, (∀ x, 0 ≤ f x) → ∀ y, 0 ≤ P f y) ∧
      (∀ c : ℝ, P (const c) = const c) ∧
      (∀ y : Y, P f₀ y = ⨆ x, f₀ x) := by
  obtain ⟨φ, hnorm, hpos, hconst, hsup⟩ := exists_pos_norm_le_one_functional_iSup f₀
  refine ⟨(constCLM (X := Y) (E := ℝ)).comp φ, ?_, ?_, ?_, ?_⟩
  · calc ‖(constCLM (X := Y) (E := ℝ)).comp φ‖
        ≤ ‖(constCLM (X := Y) (E := ℝ))‖ * ‖φ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul norm_constCLM_le hnorm (norm_nonneg φ) zero_le_one
      _ = 1 := one_mul 1
  · intro f hf y
    simpa only [ContinuousLinearMap.comp_apply, constCLM_apply, const_apply] using hpos f hf
  · intro c
    simp only [ContinuousLinearMap.comp_apply, hconst c, constCLM_apply]
  · intro y
    simp only [ContinuousLinearMap.comp_apply, hsup, constCLM_apply, const_apply]

/-- Given `f₀ : BoundedBorelMap X ℝ` on a nonempty measurable space `X` and any measurable space
`Y`, there exists a positive, constant-preserving contractive operator
`P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap Y ℝ` sending `f₀` to the constant function
`⨅ x, f₀ x`. -/
theorem exists_pos_norm_le_one_op_const_iInf {X : Type*} {Y : Type*}
    [MeasurableSpace X] [Nonempty X] [MeasurableSpace Y] (f₀ : BoundedBorelMap X ℝ) :
    ∃ P : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap Y ℝ,
      ‖P‖ ≤ 1 ∧
      (∀ f, (∀ x, 0 ≤ f x) → ∀ y, 0 ≤ P f y) ∧
      (∀ c : ℝ, P (const c) = const c) ∧
      (∀ y : Y, P f₀ y = ⨅ x, f₀ x) := by
  obtain ⟨φ, hnorm, hpos, hconst, hinf⟩ := exists_pos_norm_le_one_functional_iInf f₀
  refine ⟨(constCLM (X := Y) (E := ℝ)).comp φ, ?_, ?_, ?_, ?_⟩
  · calc ‖(constCLM (X := Y) (E := ℝ)).comp φ‖
        ≤ ‖(constCLM (X := Y) (E := ℝ))‖ * ‖φ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul norm_constCLM_le hnorm (norm_nonneg φ) zero_le_one
      _ = 1 := one_mul 1
  · intro f hf y
    simpa only [ContinuousLinearMap.comp_apply, constCLM_apply, const_apply] using hpos f hf
  · intro c
    simp only [ContinuousLinearMap.comp_apply, hconst c, constCLM_apply]
  · intro y
    simp only [ContinuousLinearMap.comp_apply, hinf, constCLM_apply, const_apply]

end HahnBanach

section Witnesses

/-- Non-vacuity witness on `Bool`: a nontrivial Markov kernel `κ` and a non-constant bounded
Borel map `f` illustrating `kernelCLM κ` and its contraction bound. -/
theorem exists_kernelCLM_witness_bool :
    ∃ (κ : ProbabilityTheory.Kernel Bool Bool) (hκ : ProbabilityTheory.IsMarkovKernel κ)
      (f : BoundedBorelMap Bool ℝ),
      f false = 0 ∧ f true = 2 ∧
      (have : ProbabilityTheory.IsMarkovKernel κ := hκ
      kernelCLM κ f false = 1 ∧ kernelCLM κ f true = 0 ∧ ‖kernelCLM κ‖ ≤ 1) := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.add_halves]⟩
  let κ : ProbabilityTheory.Kernel Bool Bool :=
    ProbabilityTheory.Kernel.boolKernel μ (Measure.dirac false)
  have hκ : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun b ↦ by
      cases b
      · simpa only [κ, ProbabilityTheory.Kernel.boolKernel_false] using hμ
      · rw [ProbabilityTheory.Kernel.boolKernel_true]
        infer_instance⟩
  let f : BoundedBorelMap Bool ℝ :=
    ofPointwiseBdd (fun b ↦ if b then (2 : ℝ) else 0) Measurable.of_discrete
      ⟨2, fun b ↦ by cases b <;> norm_num⟩
  have hf_false : f false = 0 := by simp [f, ofPointwiseBdd_apply]
  have hf_true : f true = 2 := by simp [f, ofPointwiseBdd_apply]
  refine ⟨κ, hκ, f, hf_false, hf_true, ?_⟩
  have hfalse : kernelCLM κ f false = 1 := by
    rw [kernelCLM_apply]
    change ∫ y, f y ∂(κ false) = 1
    simp only [κ, ProbabilityTheory.Kernel.boolKernel_false, μ]
    have hf_d0 : Integrable f (Measure.dirac false) := f.integrable _
    have hf_d1 : Integrable f (Measure.dirac true) := f.integrable _
    have h1 := hf_d0.smul_measure
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num) : (1 / 2 : ℝ≥0∞) ≠ ∞)
    have h2 := hf_d1.smul_measure
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num) : (1 / 2 : ℝ≥0∞) ≠ ∞)
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac' f false f.measurable.stronglyMeasurable,
      integral_dirac' f true f.measurable.stronglyMeasurable, hf_false, hf_true]
    norm_num [ENNReal.toReal_div]
  have htrue : kernelCLM κ f true = 0 := by
    rw [kernelCLM_apply]
    change ∫ y, f y ∂(κ true) = 0
    simp only [κ, ProbabilityTheory.Kernel.boolKernel_true]
    rw [integral_dirac' f false f.measurable.stronglyMeasurable, hf_false]
  exact ⟨hfalse, htrue, norm_kernelCLM_le κ⟩

/-- Non-vacuity witness on `Bool`: a non-constant bounded Borel map `f₀` together with a
positive, constant-preserving functional `φ` of norm at most `1` attaining `φ f₀ = 2`. -/
theorem exists_pos_norm_le_one_functional_iSup_witness_bool :
    ∃ (f₀ : BoundedBorelMap Bool ℝ) (φ : BoundedBorelMap Bool ℝ →L[ℝ] ℝ),
      f₀ false = 0 ∧ f₀ true = 2 ∧
      ‖φ‖ ≤ 1 ∧ (∀ f, (∀ b, 0 ≤ f b) → 0 ≤ φ f) ∧ (∀ c : ℝ, φ (const c) = c) ∧
      φ f₀ = 2 := by
  let f₀ : BoundedBorelMap Bool ℝ :=
    ofPointwiseBdd (fun b ↦ if b then (2 : ℝ) else 0) Measurable.of_discrete
      ⟨2, fun b ↦ by cases b <;> norm_num⟩
  have hf_false : f₀ false = 0 := by simp [f₀, ofPointwiseBdd_apply]
  have hf_true : f₀ true = 2 := by simp [f₀, ofPointwiseBdd_apply]
  obtain ⟨φ, hnorm, hpos, hconst, hsup⟩ := exists_pos_norm_le_one_functional_iSup f₀
  have hsup_val : (⨆ b : Bool, f₀ b) = 2 := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun b ↦ ?_
      cases b
      · rw [hf_false]; norm_num
      · rw [hf_true]
    · calc (2 : ℝ) = f₀ true := hf_true.symm
        _ ≤ ⨆ b, f₀ b := le_ciSup (bddAbove_range_apply f₀) true
  exact ⟨f₀, φ, hf_false, hf_true, hnorm, hpos, hconst, hsup.trans hsup_val⟩

end Witnesses

end MeasureTheory.BoundedBorelMap
