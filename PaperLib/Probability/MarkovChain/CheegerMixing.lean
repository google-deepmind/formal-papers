module

public import PaperLib.Probability.MarkovChain.Conductance
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

import TauCeti.Probability.Quantile

/-!
# Poincaré Spectral Gap, Discrete Cheeger Inequality, and Lazy Mixing Bounds

On a finite discrete measurable space $S$, a $\pi$-reversible Markov kernel $\kappa$ determines a
variational spectral gap $\gamma(\kappa, \pi) \in [0, 2]$ satisfying the Lawler–Sokal and
Jerrum–Sinclair discrete Cheeger inequality $\frac{1}{2}\Phi_*(\kappa, \pi)^2 \le
\gamma(\kappa, \pi) \le 2\,\Phi_*(\kappa, \pi)$.
Under $\kappa_{\mathrm{lazy}} = \frac{1}{2}(\mathrm{id} + \kappa)$, Dirichlet energy, spectral gap,
and conductance halve, giving exponential $\ell^2(\pi)$ variance and total-variation mixing bounds.

## Main declarations

- `ProbabilityTheory.Kernel.IsPoincareConstant`, `ProbabilityTheory.Kernel.spectralGap`,
  `ProbabilityTheory.Kernel.Invariant.le_spectralGap_iff_isPoincareConstant`,
  `ProbabilityTheory.Kernel.exists_stationaryVar_pos_iff_nonempty_cut`: Poincaré constants,
  variational spectral gap $\gamma(\kappa, \pi) \in [0, 2]$, and cut non-degeneracy equivalence.
- `ProbabilityTheory.Kernel.dirichletEnergy_stdLazyKernel`,
  `ProbabilityTheory.Kernel.Invariant.spectralGap_stdLazyKernel`,
  `ProbabilityTheory.Kernel.bottleneckRatio_stdLazyKernel`: $\frac{1}{2}$-lazy scaling.
- `ProbabilityTheory.Kernel.IsReversible.cheeger_inequality`,
  `ProbabilityTheory.Kernel.IsReversible.half_sq_bottleneckRatio_le_spectralGap`,
  `ProbabilityTheory.Kernel.IsReversible.spectralGap_le_two_mul_bottleneckRatio`: Cheeger bounds.
- `ProbabilityTheory.Kernel.IsReversible.stationaryVar_iterate_stdLazyKernel_le`,
  `ProbabilityTheory.Kernel.IsReversible.stationaryVar_iterate_stdLazyKernel_le_of_bottleneckRatio`,
  `ProbabilityTheory.Kernel.IsReversible.tvDist_stdLazyKernel_pow_le`,
  `ProbabilityTheory.Kernel.IsReversible.tvDist_stdLazyKernel_pow_le_of_bottleneckRatio`:
  exponential $\ell^2(\pi)$ variance decay and total-variation mixing bounds.
- `ProbabilityTheory.Kernel.spectralGap_cycleKernel_two`,
  `ProbabilityTheory.Kernel.bottleneckRatio_stdLazyKernel_cycleKernel_two`,
  `ProbabilityTheory.Kernel.spectralGap_stdLazyKernel_cycleKernel_two`: non-vacuity and
  upper-Cheeger sharpness witnesses ($\gamma = 2 = 2\,\Phi_*$) on `Fin 2`.

## References

* Youngwoo Kwon, Qian Qin, Guanyang Wang, Yuchen Wei, *A phase transition in sampling from
  Restricted Boltzmann Machines*, arXiv:2410.08423 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.Kernel

section SpectralGapDefs

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Predicate that $\gamma \in \mathbb{R}$ is an $\ell^2(\pi)$-Poincaré constant:
$\gamma\,\mathrm{Var}_\pi(f) \le \mathcal{E}_{\kappa,\pi}(f)$ for all $f : S \to \mathbb{R}$. -/
def IsPoincareConstant (κ : Kernel S S) (π : Measure S) (γ : ℝ) : Prop :=
  ∀ f : S → ℝ, γ * stationaryVar π f ≤ κ.dirichletEnergy π f

/-- Definitional unfolding of `ProbabilityTheory.Kernel.IsPoincareConstant`. -/
@[simp, grind =] lemma isPoincareConstant_iff (κ : Kernel S S) (π : Measure S) (γ : ℝ) :
    κ.IsPoincareConstant π γ ↔ ∀ f : S → ℝ, γ * stationaryVar π f ≤ κ.dirichletEnergy π f :=
  Iff.rfl

/-- Variational spectral gap $\gamma(\kappa, \pi) = \inf\{\mathcal{E}_{\kappa,\pi}(f) /
\mathrm{Var}_\pi(f) : \mathrm{Var}_\pi(f) > 0\}$ (or $1$ if $\mathrm{Var}_\pi \equiv 0$). -/
noncomputable def spectralGap (κ : Kernel S S) (π : Measure S) : ℝ := by
  classical
  exact if ∃ f : S → ℝ, 0 < stationaryVar π f then
    sInf ((fun f ↦ κ.dirichletEnergy π f / stationaryVar π f) ''
      {f : S → ℝ | 0 < stationaryVar π f}) else 1

/-- Definitional unfolding of `ProbabilityTheory.Kernel.spectralGap`. -/
lemma spectralGap_def (κ : Kernel S S) (π : Measure S)
    [Decidable (∃ f : S → ℝ, 0 < stationaryVar π f)] :
    κ.spectralGap π = if ∃ f : S → ℝ, 0 < stationaryVar π f then
      sInf ((fun f ↦ κ.dirichletEnergy π f / stationaryVar π f) ''
        {f : S → ℝ | 0 < stationaryVar π f}) else 1 := by
  change @ite _ (∃ f : S → ℝ, 0 < stationaryVar π f) (Classical.propDecidable _)
    (sInf ((fun f ↦ κ.dirichletEnergy π f / stationaryVar π f) ''
      {f : S → ℝ | 0 < stationaryVar π f})) 1 = _
  congr

private lemma prod_weighted_cs (κ : Kernel S S) (π : Measure S) (a b : S → S → ℝ) :
    (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (a x y * b x y)) ^ 2 ≤
      (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * a x y ^ 2) *
        (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * b x y ^ 2) := by
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (S × S))
      (r := fun p ↦ π.real {p.1} * (κ p.1).real {p.2} * (a p.1 p.2 * b p.1 p.2))
      (f := fun p ↦ π.real {p.1} * (κ p.1).real {p.2} * a p.1 p.2 ^ 2)
      (g := fun p ↦ π.real {p.1} * (κ p.1).real {p.2} * b p.1 p.2 ^ 2)
      (fun _ _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))
      (fun _ _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))
      (fun _ _ ↦ le_of_eq (by ring))

end SpectralGapDefs

section SpectralGapAndLazyScaling

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma Invariant.dirichletEnergy_le_two_mul_stationaryVar
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (f : S → ℝ) : κ.dirichletEnergy π f ≤ 2 * stationaryVar π f := by
  obtain ⟨-, hg_var, -, hE⟩ := hπ.center_stationaryVar_and_energy f
  set g := fun x ↦ f x - stationaryMean π f
  have hnn := stationaryInner_self_nonneg π (g + markovStepOp κ g)
  rw [stationaryInner_add_left, stationaryInner_add_right, stationaryInner_add_right,
    stationaryInner_comm π g (markovStepOp κ g)] at hnn
  linarith [hπ.stationaryInner_markovStepOp_self_le g]

/-- Nonnegativity of `ProbabilityTheory.Kernel.spectralGap` when $\pi$ is $\kappa$-invariant. -/
theorem Invariant.spectralGap_nonneg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) : 0 ≤ κ.spectralGap π := by
  classical
  by_cases hex : ∃ f : S → ℝ, 0 < stationaryVar π f
  · rw [spectralGap_def κ π, ite_eq_left hex]; refine le_csInf (Set.Nonempty.image _ hex) ?_
    rintro _ ⟨f, hf, rfl⟩; exact div_nonneg (hπ.dirichletEnergy_nonneg f) hf.le
  · rw [spectralGap_def κ π, ite_eq_right hex]; norm_num

/-- Upper bound $\gamma(\kappa, \pi) \le 2$ when $\pi$ is $\kappa$-invariant. -/
theorem Invariant.spectralGap_le_two {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) : κ.spectralGap π ≤ 2 := by
  classical
  by_cases hex : ∃ f : S → ℝ, 0 < stationaryVar π f
  · obtain ⟨f, hf⟩ := hex; rw [spectralGap_def κ π, ite_eq_left ⟨f, hf⟩]
    have hbdd : BddBelow ((fun g ↦ κ.dirichletEnergy π g / stationaryVar π g) ''
        {g : S → ℝ | 0 < stationaryVar π g}) :=
      ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact div_nonneg (hπ.dirichletEnergy_nonneg g) hg.le⟩
    exact (csInf_le hbdd ⟨f, hf, rfl⟩).trans
      ((div_le_iff₀ hf).mpr (hπ.dirichletEnergy_le_two_mul_stationaryVar f))
  · rw [spectralGap_def κ π, ite_eq_right hex]; norm_num

/-- Under $\kappa$-invariance of $\pi$, $0 \le \gamma(\kappa, \pi) \le 2$. -/
theorem Invariant.spectralGap_mem_Icc {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    0 ≤ κ.spectralGap π ∧ κ.spectralGap π ≤ 2 := ⟨hπ.spectralGap_nonneg, hπ.spectralGap_le_two⟩

/-- Under $\kappa$-invariance of $\pi$, $\gamma(\kappa, \pi)$ is unconditionally a Poincaré
constant. -/
theorem Invariant.isPoincareConstant_spectralGap {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.IsPoincareConstant π (κ.spectralGap π) := by
  classical
  rw [isPoincareConstant_iff]; intro f
  rcases eq_or_lt_of_le (stationaryVar_nonneg π f) with h0 | hpos
  · rw [← h0, mul_zero]; exact hπ.dirichletEnergy_nonneg f
  · rw [spectralGap_def κ π, ite_eq_left ⟨f, hpos⟩]
    have hbdd : BddBelow ((fun g ↦ κ.dirichletEnergy π g / stationaryVar π g) ''
        {g : S → ℝ | 0 < stationaryVar π g}) :=
      ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact div_nonneg (hπ.dirichletEnergy_nonneg g) hg.le⟩
    exact (le_div_iff₀ hpos).mp (csInf_le hbdd ⟨f, hpos, rfl⟩)

/-- Variational characterization: when $\pi$ is $\kappa$-invariant and $\exists f,
\mathrm{Var}_\pi(f) > 0$, $\gamma \le \gamma(\kappa, \pi)$ iff $\gamma$ is a Poincaré constant. -/
theorem Invariant.le_spectralGap_iff_isPoincareConstant {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hex : ∃ f : S → ℝ, 0 < stationaryVar π f) (γ : ℝ) :
    γ ≤ κ.spectralGap π ↔ κ.IsPoincareConstant π γ := by
  classical
  rw [isPoincareConstant_iff]
  refine ⟨fun hle f ↦ (mul_le_mul_of_nonneg_right hle (stationaryVar_nonneg π f)).trans
    (hπ.isPoincareConstant_spectralGap f), fun hpoinc ↦ ?_⟩
  rw [spectralGap_def κ π, ite_eq_left hex]; refine le_csInf (Set.Nonempty.image _ hex) ?_
  rintro _ ⟨f, hf, rfl⟩; exact (le_div_iff₀ hf).mpr (hpoinc f)

/-- Equivalence $\exists f, \mathrm{Var}_\pi(f) > 0 \iff \{A \subseteq S :
0 < \pi_{\mathbb{R}}(A) \le 1/2\} \ne \emptyset$ for a probability measure $\pi$ on $S$. -/
theorem exists_stationaryVar_pos_iff_nonempty_cut (π : Measure S) [IsProbabilityMeasure π] :
    (∃ f : S → ℝ, 0 < stationaryVar π f) ↔
      {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨A, hA₀, hA₁⟩ ↦ ⟨A.indicator 1, ?_⟩⟩
  · obtain ⟨x, y, hx0, hy0, hxy_ne⟩ : ∃ x y : S, π.real {x} ≠ 0 ∧ π.real {y} ≠ 0 ∧ f x ≠ f y := by
      by_contra! hconst; rw [stationaryVar_eq_half_sum_sq_sub] at hf
      have hz : (∑ x : S, ∑ y : S, π.real {x} * π.real {y} * (f x - f y) ^ 2) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
          by_cases hx : π.real {x} = 0
          · simp [hx]
          · by_cases hy : π.real {y} = 0 <;> simp [hy, hconst x y hx]
      rw [hz, mul_zero] at hf; exact lt_irrefl (0 : ℝ) hf
    have hx_pos : 0 < π.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx0)
    have hy_pos : 0 < π.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0)
    by_cases hx_half : π.real {x} ≤ 1 / 2
    · exact ⟨{x}, hx_pos, hx_half⟩
    · have hp : ∑ z ∈ ({x, y} : Finset S), π.real {z} ≤ ∑ z : S, π.real {z} :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      rw [Finset.sum_pair (fun h : x = y ↦ hxy_ne (h ▸ rfl)),
        MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hp
      exact ⟨{y}, hy_pos, by linarith⟩
  · rw [stationaryVar_indicator]; exact mul_pos hA₀ (by linarith)

/-- Lazy damping halves Dirichlet energy: $\mathcal{E}_{\kappa_{\mathrm{lazy}}, \pi}(f) =
\frac{1}{2}\,\mathcal{E}_{\kappa, \pi}(f)$. -/
theorem dirichletEnergy_stdLazyKernel (κ : Kernel S S) [IsFiniteKernel κ]
    (π : Measure S) (f : S → ℝ) :
    κ.stdLazyKernel.dirichletEnergy π f = (1 / 2) * κ.dirichletEnergy π f := by
  have hstep : (fun x ↦ f x - markovStepOp κ.stdLazyKernel f x) =
      (1 / 2 : ℝ) • fun x ↦ f x - markovStepOp κ f x := by
    ext x; rw [markovStepOp_stdLazyKernel_of_finite, Pi.smul_apply, smul_eq_mul]; ring
  rw [dirichletEnergy_def, dirichletForm_def, hstep, stationaryInner_smul_left,
    ← dirichletForm_def, ← dirichletEnergy_def]

/-- Under $\kappa$-invariance of $\pi$, $0 \le \gamma(\kappa_{\mathrm{lazy}}, \pi) \le 1$. -/
theorem Invariant.spectralGap_stdLazyKernel_mem_Icc {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    0 ≤ κ.stdLazyKernel.spectralGap π ∧ κ.stdLazyKernel.spectralGap π ≤ 1 := by
  classical
  refine ⟨hπ.stdLazyKernel.spectralGap_nonneg, ?_⟩
  by_cases hex : ∃ f : S → ℝ, 0 < stationaryVar π f
  · obtain ⟨f, hf⟩ := hex; rw [spectralGap_def κ.stdLazyKernel π, ite_eq_left ⟨f, hf⟩]
    have hbdd : BddBelow ((fun g ↦ κ.stdLazyKernel.dirichletEnergy π g / stationaryVar π g) ''
        {g : S → ℝ | 0 < stationaryVar π g}) :=
      ⟨0, by
        rintro _ ⟨g, hg, rfl⟩
        exact div_nonneg (hπ.stdLazyKernel.dirichletEnergy_nonneg g) hg.le⟩
    refine (csInf_le hbdd ⟨f, hf, rfl⟩).trans ((div_le_one hf).mpr ?_)
    rw [dirichletEnergy_stdLazyKernel]; linarith [hπ.dirichletEnergy_le_two_mul_stationaryVar f]
  · rw [spectralGap_def κ.stdLazyKernel π, ite_eq_right hex]

/-- Under $\kappa$-invariance of $\pi$ and $\exists f, \mathrm{Var}_\pi(f) > 0$,
$\gamma(\kappa_{\mathrm{lazy}}, \pi) = \frac{1}{2}\,\gamma(\kappa, \pi)$. -/
theorem Invariant.spectralGap_stdLazyKernel_of_exists_stationaryVar_pos
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hex : ∃ f : S → ℝ, 0 < stationaryVar π f) :
    κ.stdLazyKernel.spectralGap π = (1 / 2) * κ.spectralGap π := by
  apply le_antisymm
  · rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num),
      show 2 * ((1 / 2) * κ.spectralGap π) = κ.spectralGap π by ring,
      hπ.le_spectralGap_iff_isPoincareConstant hex, isPoincareConstant_iff]
    intro f
    have hlazy := hπ.stdLazyKernel.isPoincareConstant_spectralGap f
    rw [dirichletEnergy_stdLazyKernel] at hlazy; linarith
  · rw [hπ.stdLazyKernel.le_spectralGap_iff_isPoincareConstant hex, isPoincareConstant_iff]
    intro f; rw [dirichletEnergy_stdLazyKernel]
    linarith [hπ.isPoincareConstant_spectralGap f]

/-- Under $\kappa$-invariance of $\pi$ and $\{A \subseteq S : 0 < \pi_{\mathbb{R}}(A) \le 1/2\}
\ne \emptyset$, $\gamma(\kappa_{\mathrm{lazy}}, \pi) = \frac{1}{2}\,\gamma(\kappa, \pi)$. -/
theorem Invariant.spectralGap_stdLazyKernel {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty) :
    κ.stdLazyKernel.spectralGap π = (1 / 2) * κ.spectralGap π :=
  hπ.spectralGap_stdLazyKernel_of_exists_stationaryVar_pos
    ((exists_stationaryVar_pos_iff_nonempty_cut π).mpr hne)

private lemma edgeFlow_stdLazyKernel_compl (κ : Kernel S S) (π : Measure S) (A : Set S) :
    κ.stdLazyKernel.edgeFlow π A Aᶜ = (1 / 2) * κ.edgeFlow π A Aᶜ := by
  rw [edgeFlow_def, edgeFlow_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · simp [hx, hy]
    · have hreal : (κ.stdLazyKernel x).real {y} = (1 / 2) * (κ x).real {y} := by
        rw [Measure.real_def, stdLazyKernel_apply_singleton_of_ne κ (fun h : x = y ↦ hy (h ▸ hx)),
          ENNReal.toReal_mul, Measure.real_def,
          show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by rw [one_div, ENNReal.toReal_inv]; norm_num]
      simp only [Set.indicator_of_mem hx, Set.mem_compl_iff, not_false_eq_true, hy,
        Set.indicator_of_mem, hreal]; ring
  · simp [hx]

/-- When $\{A \subseteq S : 0 < \pi_{\mathbb{R}}(A) \le 1/2\}$ is nonempty,
$\Phi_*(\kappa_{\mathrm{lazy}}, \pi) = \frac{1}{2}\,\Phi_*(\kappa, \pi)$. -/
theorem bottleneckRatio_stdLazyKernel (κ : Kernel S S) (π : Measure S)
    (hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty) :
    κ.stdLazyKernel.bottleneckRatio π = (1 / 2) * κ.bottleneckRatio π := by
  have hcond : ∀ A : Set S, κ.stdLazyKernel.conductanceRatio π A =
      (1 / 2) * κ.conductanceRatio π A := fun A ↦ by
    rw [conductanceRatio_def, conductanceRatio_def, edgeFlow_stdLazyKernel_compl]; ring
  apply le_antisymm
  · obtain ⟨A, hA, hEq⟩ := exists_mem_conductanceRatio_eq_bottleneckRatio κ π hne
    exact (bottleneckRatio_le_conductanceRatio κ.stdLazyKernel π hA.1 hA.2).trans_eq
      (by rw [hcond, hEq])
  · obtain ⟨A, hA, hEq⟩ := exists_mem_conductanceRatio_eq_bottleneckRatio κ.stdLazyKernel π hne
    have hle := bottleneckRatio_le_conductanceRatio κ π hA.1 hA.2
    rw [← hEq, hcond]; linarith

end SpectralGapAndLazyScaling

section CheegerInequality

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Upper Cheeger bound $\gamma(\kappa, \pi) \le 2\,\Phi_*(\kappa, \pi)$ under invariance. -/
theorem Invariant.spectralGap_le_two_mul_bottleneckRatio {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.spectralGap π ≤ 2 * κ.bottleneckRatio π := by
  classical
  by_cases hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ := exists_mem_conductanceRatio_eq_bottleneckRatio κ π hne
    have hpoinc := hπ.isPoincareConstant_spectralGap (A.indicator 1)
    rw [hπ.dirichletEnergy_indicator, stationaryVar_indicator] at hpoinc
    have hstep : κ.spectralGap π * (π.real A * (1 / 2)) ≤ κ.edgeFlow π A Aᶜ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hA₀.le)
        hπ.spectralGap_nonneg).trans hpoinc
    rw [← hEq, conductanceRatio_def, mul_div_assoc', le_div_iff₀ hA₀]; linarith
  · have hex : ¬ ∃ f : S → ℝ, 0 < stationaryVar π f :=
      mt (exists_stationaryVar_pos_iff_nonempty_cut π).mp hne
    rw [spectralGap_def κ π, ite_eq_right hex, bottleneckRatio_def κ π, ite_eq_right hne]; norm_num

/-- Upper Cheeger bound $\gamma(\kappa, \pi) \le 2\,\Phi_*(\kappa, \pi)$ under reversibility. -/
theorem IsReversible.spectralGap_le_two_mul_bottleneckRatio {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    κ.spectralGap π ≤ 2 * κ.bottleneckRatio π :=
  hrev.invariant.spectralGap_le_two_mul_bottleneckRatio

private lemma exists_median {T : Type*} [Finite T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (π : Measure T) [IsProbabilityMeasure π] (f : T → ℝ) :
    ∃ m : ℝ, π.real {x : T | m < f x} ≤ 1 / 2 ∧ π.real {x : T | f x < m} ≤ 1 / 2 := by
  have hf : Measurable f := measurable_of_finite f
  refine ⟨(π.map f).quantile (1 / 2), ?_, ?_⟩
  · have hle : 1 / 2 ≤ (π.map f).real (Set.Iic ((π.map f).quantile (1 / 2))) := by
      simpa only [cdf_eq_real] using (π.map f).le_cdf_quantile (by norm_num : (1 / 2 : ℝ) < 1)
    rw [map_measureReal_apply hf measurableSet_Iic] at hle
    have hcompl : {x : T | (π.map f).quantile (1 / 2) < f x} =
        (f ⁻¹' Set.Iic ((π.map f).quantile (1 / 2)))ᶜ := by ext x; simp
    rw [hcompl, probReal_compl_eq_one_sub (hf measurableSet_Iic)]; linarith
  · simpa only [map_measureReal_apply hf measurableSet_Iio, Set.preimage, Set.mem_Iio] using
      (π.map f).measureReal_Iio_quantile_le (by norm_num : (0 : ℝ) < 1 / 2)

private lemma pos_neg_part_sq_le (a b m : ℝ) :
    (max (a - m) 0 - max (b - m) 0) ^ 2 + (max (m - a) 0 - max (m - b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  by_cases ha : m ≤ a <;> by_cases hb : m ≤ b
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hb),
      max_eq_right (sub_nonpos.mpr ha), max_eq_right (sub_nonpos.mpr hb)]; linarith
  · push Not at hb; rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr hb.le),
      max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr hb.le)]; nlinarith
  · push Not at ha; rw [max_eq_right (sub_nonpos.mpr ha.le), max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr ha.le), max_eq_right (sub_nonpos.mpr hb)]; nlinarith
  · push Not at ha hb; rw [max_eq_right (sub_nonpos.mpr ha.le),
      max_eq_right (sub_nonpos.mpr hb.le), max_eq_left (sub_nonneg.mpr ha.le),
      max_eq_left (sub_nonneg.mpr hb.le)]; linarith

private lemma fin_telescope_lt {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : StrictMono v)
    (j : Fin (m + 1)) :
    ∑ i : Fin m, (if v i.castSucc < v j then v i.succ - v i.castSucc else 0) = v j - v 0 := by
  induction j using Fin.induction with
  | zero => simp [hv.lt_iff_lt]
  | succ k ih =>
    have hsplit : ∀ i : Fin m,
        (if v i.castSucc < v k.succ then v i.succ - v i.castSucc else 0) =
          (if v i.castSucc < v k.castSucc then v i.succ - v i.castSucc else 0) +
            (if i = k then v k.succ - v k.castSucc else 0) := fun i ↦ by
      simp only [hv.lt_iff_lt, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.val ≠ k.val := Fin.val_ne_of_ne hik
        by_cases hlt : i.val < k.val <;>
          simp [hlt, hik, show (i.val < k.val + 1) ↔ i.val < k.val by omega]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq' Finset.univ k]; simp

private lemma fin_telescope_diff {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : StrictMono v)
    (j₁ j₂ : Fin (m + 1)) (h12 : j₁ ≤ j₂) :
    ∑ i : Fin m,
      (if v i.castSucc < v j₂ ∧ ¬ v i.castSucc < v j₁ then v i.succ - v i.castSucc else 0) =
      v j₂ - v j₁ := by
  have hle : v j₁ ≤ v j₂ := hv.monotone h12
  have hpt : ∀ i : Fin m,
      (if v i.castSucc < v j₂ ∧ ¬ v i.castSucc < v j₁ then v i.succ - v i.castSucc else 0) =
        (if v i.castSucc < v j₂ then v i.succ - v i.castSucc else 0) -
          (if v i.castSucc < v j₁ then v i.succ - v i.castSucc else 0) := fun i ↦ by
    by_cases h1 : v i.castSucc < v j₁
    · simp [h1, h1.trans_le hle]
    · by_cases h2 : v i.castSucc < v j₂ <;> simp [h1, h2]
  simp_rw [hpt, Finset.sum_sub_distrib, fin_telescope_lt v hv]; ring

private lemma IsReversible.layer_cake_coarea {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hrev : κ.IsReversible π)
    {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) (hsupp : π.real {x : S | 0 < g x} ≤ 1 / 2) :
    κ.bottleneckRatio π * stationaryInner π g g ≤
      (1 / 2) * ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * |g x ^ 2 - g y ^ 2| := by
  classical
  let vals : Finset ℝ := Finset.univ.image (fun x : S ↦ g x ^ 2) ∪ {0}
  have h0_mem : (0 : ℝ) ∈ vals := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
  let m : ℕ := vals.card - 1
  have hm_card : vals.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0_mem⟩)).symm
  let v := vals.orderEmbOfFin hm_card
  have hv_mono : StrictMono v := v.strictMono
  have hv0 : v 0 = 0 := by
    change v ⟨0, Nat.succ_pos m⟩ = 0; rw [Finset.orderEmbOfFin_zero hm_card (Nat.succ_pos m)]
    refine le_antisymm (Finset.min'_le vals 0 h0_mem) (Finset.le_min' vals _ _ fun r hr ↦ ?_)
    rcases Finset.mem_union.mp hr with hr_img | hr0
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr_img; exact sq_nonneg (g x)
    · rw [Finset.mem_singleton.mp hr0]
  let idx : S → Fin (m + 1) := fun x ↦ (vals.orderIsoOfFin hm_card).symm
    ⟨g x ^ 2, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩
  have hv_idx : ∀ x : S, v (idx x) = g x ^ 2 := fun x ↦ by
    rw [← Finset.coe_orderIsoOfFin_apply vals hm_card (idx x)]; simp [idx]
  let U : Fin m → Set S := fun i ↦ {x : S | v i.castSucc < g x ^ 2}
  have hU_mass : ∀ i : Fin m, π.real (U i) ≤ 1 / 2 := fun i ↦ by
    have hv_nn : 0 ≤ v i.castSucc := hv0 ▸ hv_mono.monotone (Fin.zero_le _)
    have hsub : U i ⊆ {x : S | 0 < g x} := fun x hx ↦
      lt_of_le_of_ne (hg x) fun h0 ↦ by have hsq := lt_of_le_of_lt hv_nn hx; simp [← h0] at hsq
    exact (measureReal_mono hsub).trans hsupp
  have hstep_le : ∑ i : Fin m, (v i.succ - v i.castSucc) * (κ.bottleneckRatio π * π.real (U i)) ≤
      ∑ i : Fin m, (v i.succ - v i.castSucc) * κ.edgeFlow π (U i) (U i)ᶜ :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (bottleneckRatio_mul_measureReal_le_edgeFlow κ π (hU_mass i))
      (sub_nonneg.mpr (hv_mono.monotone (Fin.castSucc_le_succ i)))
  have hlhs : ∑ i : Fin m, (v i.succ - v i.castSucc) * (κ.bottleneckRatio π * π.real (U i)) =
      κ.bottleneckRatio π * stationaryInner π g g := by
    have hrew : ∀ i : Fin m, (v i.succ - v i.castSucc) * (κ.bottleneckRatio π * π.real (U i)) =
        κ.bottleneckRatio π * ∑ x : S, π.real {x} *
          (if v i.castSucc < v (idx x) then v i.succ - v i.castSucc else 0) := fun i ↦ by
      have hUi : π.real (U i) = ∑ x : S, (U i).indicator (fun z ↦ π.real {z}) x := by
        rw [← Set.coe_toFinset (U i), ← MeasureTheory.sum_measureReal_singleton]
        simp [Set.indicator_apply, Finset.sum_ite]
      rw [hUi, ← mul_assoc, mul_comm (v i.succ - v i.castSucc),
        mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_iff : x ∈ U i ↔ v i.castSucc < v (idx x) := by simp [U, hv_idx]
      by_cases hx : x ∈ U i <;> simp [hx, hx_iff.mp, hx_iff.not.mp, mul_comm]
    simp_rw [hrew, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm, stationaryInner_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, fin_telescope_lt v hv_mono (idx x), hv_idx, hv0, sub_zero]; ring
  have hrhs : ∑ i : Fin m, (v i.succ - v i.castSucc) * κ.edgeFlow π (U i) (U i)ᶜ =
      (1 / 2) * ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * |g x ^ 2 - g y ^ 2| := by
    rw [show ∑ i : Fin m, (v i.succ - v i.castSucc) * κ.edgeFlow π (U i) (U i)ᶜ =
        (1 / 2) * ∑ i : Fin m, (v i.succ - v i.castSucc) *
          (κ.edgeFlow π (U i) (U i)ᶜ + κ.edgeFlow π (U i)ᶜ (U i)) by
      simp_rw [← hrev.invariant.edgeFlow_compl_eq]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1
    have hterm : ∀ i : Fin m, (v i.succ - v i.castSucc) *
        (κ.edgeFlow π (U i) (U i)ᶜ + κ.edgeFlow π (U i)ᶜ (U i)) =
        ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} *
          ((if v i.castSucc < v (idx x) ∧ ¬ v i.castSucc < v (idx y)
              then v i.succ - v i.castSucc else 0) +
           (if v i.castSucc < v (idx y) ∧ ¬ v i.castSucc < v (idx x)
              then v i.succ - v i.castSucc else 0)) := fun i ↦ by
      rw [edgeFlow_def, edgeFlow_def, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hx_iff : x ∈ U i ↔ v i.castSucc < v (idx x) := by simp [U, hv_idx]
      have hy_iff : y ∈ U i ↔ v i.castSucc < v (idx y) := by simp [U, hv_idx]
      by_cases hx : x ∈ U i <;> by_cases hy : y ∈ U i <;>
        simp [hx, hy, hx_iff.mp, hx_iff.not.mp, hy_iff.mp, hy_iff.not.mp] <;> ring
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 1
    have hzero_of_le : ∀ a b : Fin (m + 1), a ≤ b →
        ∑ i : Fin m, (if v i.castSucc < v a ∧ ¬ v i.castSucc < v b
          then v i.succ - v i.castSucc else 0) = 0 := fun a b hab ↦
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : v i.castSucc < v a <;> simp [hi, fun h : v i.castSucc < v a ↦
          h.trans_le (hv_mono.monotone hab)]
    rcases le_total (idx y) (idx x) with hyx | hxy
    · rw [fin_telescope_diff v hv_mono _ _ hyx, hzero_of_le _ _ hyx, add_zero, hv_idx, hv_idx,
        abs_of_nonneg (sub_nonneg.mpr (by rw [← hv_idx, ← hv_idx]; exact hv_mono.monotone hyx))]
    · rw [hzero_of_le _ _ hxy, fin_telescope_diff v hv_mono _ _ hxy, zero_add, hv_idx, hv_idx,
        abs_of_nonpos (sub_nonpos.mpr (by rw [← hv_idx, ← hv_idx]; exact hv_mono.monotone hxy))]
      ring
  linarith

private lemma IsReversible.half_sq_bottleneckRatio_mul_le_dirichletEnergy_of_nonneg
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {g : S → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hsupp : π.real {x : S | 0 < g x} ≤ 1 / 2) :
    (κ.bottleneckRatio π ^ 2 / 2) * stationaryInner π g g ≤ κ.dirichletEnergy π g := by
  have hπ := hrev.invariant
  have hcoarea := hrev.layer_cake_coarea hg hsupp
  have hfact : ∀ x y : S, |g x ^ 2 - g y ^ 2| = |g x - g y| * (g x + g y) := fun x y ↦ by
    rw [show g x ^ 2 - g y ^ 2 = (g x - g y) * (g x + g y) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hg x) (hg y))]
  simp_rw [hfact] at hcoarea
  have hcs := prod_weighted_cs κ π (fun x y ↦ |g x - g y|) (fun x y ↦ g x + g y)
  simp_rw [sq_abs] at hcs
  have hu2 : (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (g x - g y) ^ 2) =
      2 * κ.dirichletEnergy π g := by rw [hπ.dirichletEnergy_eq_half_sum_sq_sub]; ring
  have hw2 : (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (g x + g y) ^ 2) ≤
      4 * stationaryInner π g g := by
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (show (g x + g y) ^ 2 ≤ 2 * g x ^ 2 + 2 * g y ^ 2 by
        nlinarith [sq_nonneg (g x - g y)])
        (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans_eq ?_
    have hsplit : ∀ x y : S, π.real {x} * (κ x).real {y} * (2 * g x ^ 2 + 2 * g y ^ 2) =
        2 * (π.real {x} * (κ x).real {y} * (g x * g x)) +
          2 * (π.real {x} * (κ x).real {y} * (g y * g y)) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [double_sum_left_mul, hπ.double_sum_right_mul]; ring
  have hg_nn : 0 ≤ stationaryInner π g g := stationaryInner_self_nonneg π g
  have h1 := pow_le_pow_left₀ (mul_nonneg hπ.bottleneckRatio_nonneg hg_nn) hcoarea 2
  have h2 : (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (g x - g y) ^ 2) *
      (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (g x + g y) ^ 2) ≤
      (2 * κ.dirichletEnergy π g) * (4 * stationaryInner π g g) := by
    rw [hu2]
    exact mul_le_mul_of_nonneg_left hw2 (mul_nonneg (by norm_num) (hπ.dirichletEnergy_nonneg g))
  have hsq : (κ.bottleneckRatio π * stationaryInner π g g) ^ 2 ≤
      2 * κ.dirichletEnergy π g * stationaryInner π g g := by linarith
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · rw [← hg0, mul_zero]; exact hπ.dirichletEnergy_nonneg g
  · nlinarith

/-- Lower discrete Cheeger inequality $\frac{1}{2}\,\Phi_*(\kappa, \pi)^2 \le \gamma(\kappa, \pi)$
for a $\pi$-reversible Markov kernel $\kappa$. -/
theorem IsReversible.half_sq_bottleneckRatio_le_spectralGap {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    κ.bottleneckRatio π ^ 2 / 2 ≤ κ.spectralGap π := by
  classical
  have hπ := hrev.invariant
  by_cases hex : ∃ f : S → ℝ, 0 < stationaryVar π f
  · rw [hπ.le_spectralGap_iff_isPoincareConstant hex, isPoincareConstant_iff]; intro f
    obtain ⟨m, hm_gt, hm_lt⟩ := exists_median π f
    let g_pos : S → ℝ := fun x ↦ max (f x - m) 0
    let g_neg : S → ℝ := fun x ↦ max (m - f x) 0
    have hE_pos := hrev.half_sq_bottleneckRatio_mul_le_dirichletEnergy_of_nonneg
      (g := g_pos) (fun _ ↦ le_max_right _ _) (by simpa [g_pos, sub_pos] using hm_gt)
    have hE_neg := hrev.half_sq_bottleneckRatio_mul_le_dirichletEnergy_of_nonneg
      (g := g_neg) (fun _ ↦ le_max_right _ _) (by simpa [g_neg, sub_pos] using hm_lt)
    have hvar_le : stationaryVar π f ≤
        stationaryInner π g_pos g_pos + stationaryInner π g_neg g_neg := by
      refine (stationaryVar_le_sum_sq_sub π f m).trans_eq ?_
      rw [stationaryInner_self_eq_sum_sq, stationaryInner_self_eq_sum_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← mul_add]; congr 1
      by_cases hx : m ≤ f x
      · simp [g_pos, g_neg, max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
      · push Not at hx; simp [g_pos, g_neg, max_eq_right (sub_nonpos.mpr hx.le),
          max_eq_left (sub_nonneg.mpr hx.le)]; ring
    have hE_sum_le : κ.dirichletEnergy π g_pos + κ.dirichletEnergy π g_neg ≤
        κ.dirichletEnergy π f := by
      rw [hπ.dirichletEnergy_eq_half_sum_sq_sub, hπ.dirichletEnergy_eq_half_sum_sq_sub,
        hπ.dirichletEnergy_eq_half_sum_sq_sub, ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun y _ ↦ ?_; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (pos_neg_part_sq_le (f x) (f y) m)
        (mul_nonneg measureReal_nonneg measureReal_nonneg)
    have hmul := mul_le_mul_of_nonneg_left hvar_le
      (show 0 ≤ κ.bottleneckRatio π ^ 2 / 2 by positivity)
    linarith
  · have hne : ¬ {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty :=
      mt (exists_stationaryVar_pos_iff_nonempty_cut π).mpr hex
    rw [spectralGap_def κ π, ite_eq_right hex, bottleneckRatio_def κ π, ite_eq_right hne]; norm_num

/-- Two-sided discrete Cheeger inequality (Lawler–Sokal, Jerrum–Sinclair):
$\frac{1}{2}\,\Phi_*(\kappa, \pi)^2 \le \gamma(\kappa, \pi) \le 2\,\Phi_*(\kappa, \pi)$. -/
theorem IsReversible.cheeger_inequality {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    κ.bottleneckRatio π ^ 2 / 2 ≤ κ.spectralGap π ∧
      κ.spectralGap π ≤ 2 * κ.bottleneckRatio π :=
  ⟨hrev.half_sq_bottleneckRatio_le_spectralGap, hrev.spectralGap_le_two_mul_bottleneckRatio⟩

end CheegerInequality

section LazyVarianceAndTVMixing

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma IsReversible.stationaryInner_stdLazyKernel_eq_quarter_sum_sq_add
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsFiniteMeasure π]
    (hrev : κ.IsReversible π) (u : S → ℝ) :
    stationaryInner π u (markovStepOp κ.stdLazyKernel u) =
      (1 / 4) * ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (u x + u y) ^ 2 := by
  have hπ := hrev.invariant
  have hstep : stationaryInner π u (markovStepOp κ.stdLazyKernel u) =
      stationaryInner π u u - (1 / 2) * κ.dirichletEnergy π u := by
    have hL : markovStepOp κ.stdLazyKernel u =
        u - (1 / 2 : ℝ) • fun x ↦ u x - markovStepOp κ u x := by
      ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        markovStepOp_stdLazyKernel_of_finite]; ring
    rw [hL, stationaryInner_sub_right, stationaryInner_smul_right, dirichletEnergy_def,
      dirichletForm_def, stationaryInner_comm π u (fun x ↦ u x - markovStepOp κ u x)]
  rw [hstep, hπ.dirichletEnergy_eq_half_sum_sq_sub]
  have h1 : stationaryInner π u u =
      (1 / 2) * ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (u x ^ 2 + u y ^ 2) := by
    have hsplit : ∀ x y : S, π.real {x} * (κ x).real {y} * (u x ^ 2 + u y ^ 2) =
        π.real {x} * (κ x).real {y} * (u x * u x) +
          π.real {x} * (κ x).real {y} * (u y * u y) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [double_sum_left_mul, hπ.double_sum_right_mul]; ring
  rw [h1]
  have hcomb : (1 / 2) * (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (u x ^ 2 + u y ^ 2)) -
      (1 / 2) * ((1 / 2) * ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (u x - u y) ^ 2) =
      (1 / 4) * ∑ x : S, ∑ y : S, (2 * (π.real {x} * (κ x).real {y} * (u x ^ 2 + u y ^ 2)) -
        π.real {x} * (κ x).real {y} * (u x - u y) ^ 2) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hcomb]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma IsReversible.sq_stationaryInner_stdLazyKernel_le
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsFiniteMeasure π]
    (hrev : κ.IsReversible π) (u v : S → ℝ) :
    stationaryInner π u (markovStepOp κ.stdLazyKernel v) ^ 2 ≤
      stationaryInner π u (markovStepOp κ.stdLazyKernel u) *
        stationaryInner π v (markovStepOp κ.stdLazyKernel v) := by
  have hcs := prod_weighted_cs κ π (fun x y ↦ u x + u y) (fun x y ↦ v x + v y)
  have hpol : 4 * stationaryInner π u (markovStepOp κ.stdLazyKernel v) =
      stationaryInner π (u + v) (markovStepOp κ.stdLazyKernel (u + v)) -
        stationaryInner π (u - v) (markovStepOp κ.stdLazyKernel (u - v)) := by
    have hadd : markovStepOp κ.stdLazyKernel (u + v) =
        markovStepOp κ.stdLazyKernel u + markovStepOp κ.stdLazyKernel v := by
      ext x; exact markovStepOp_add _ Integrable.of_finite Integrable.of_finite
    have hsub : markovStepOp κ.stdLazyKernel (u - v) =
        markovStepOp κ.stdLazyKernel u - markovStepOp κ.stdLazyKernel v := by
      ext x; exact markovStepOp_sub _ Integrable.of_finite Integrable.of_finite
    have hsymm : stationaryInner π v (markovStepOp κ.stdLazyKernel u) =
        stationaryInner π u (markovStepOp κ.stdLazyKernel v) := by
      rw [stationaryInner_comm π v, hrev.stdLazyKernel.stationaryInner_markovStepOp]
    rw [hadd, hsub, stationaryInner_add_left, stationaryInner_add_right,
      stationaryInner_add_right, stationaryInner_sub_left, stationaryInner_sub_right,
      stationaryInner_sub_right, hsymm]; ring
  have hab : (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * ((u x + u y) * (v x + v y))) =
      4 * stationaryInner π u (markovStepOp κ.stdLazyKernel v) := by
    rw [hpol, hrev.stationaryInner_stdLazyKernel_eq_quarter_sum_sq_add (u + v),
      hrev.stationaryInner_stdLazyKernel_eq_quarter_sum_sq_add (u - v)]
    have hcomb : (1 / 4) * (∑ x : S, ∑ y : S,
          π.real {x} * (κ x).real {y} * ((u + v) x + (u + v) y) ^ 2) -
        (1 / 4) * (∑ x : S, ∑ y : S,
          π.real {x} * (κ x).real {y} * ((u - v) x + (u - v) y) ^ 2) =
        ∑ x : S, ∑ y : S, (1 / 4) * (π.real {x} * (κ x).real {y} *
          ((u x + v x + (u y + v y)) ^ 2 - (u x - v x + (u y - v y)) ^ 2)) := by
      simp_rw [Pi.add_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcomb]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu := hrev.stationaryInner_stdLazyKernel_eq_quarter_sum_sq_add u
  have hv := hrev.stationaryInner_stdLazyKernel_eq_quarter_sum_sq_add v
  rw [hab, show (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (u x + u y) ^ 2) =
      4 * stationaryInner π u (markovStepOp κ.stdLazyKernel u) by linarith,
    show (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (v x + v y) ^ 2) =
      4 * stationaryInner π v (markovStepOp κ.stdLazyKernel v) by linarith] at hcs
  linarith

private lemma IsReversible.stationaryVar_stdLazyKernel_step_le
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (g : S → ℝ) :
    stationaryVar π (markovStepOp κ.stdLazyKernel g) ≤
      (1 - κ.stdLazyKernel.spectralGap π) ^ 2 * stationaryVar π g := by
  have hπ := hrev.invariant
  obtain ⟨hh_mean, hvar_g, hvar_Lg, -⟩ := hπ.stdLazyKernel.center_stationaryVar_and_energy g
  let h : S → ℝ := fun x ↦ g x - stationaryMean π g
  let Lh := markovStepOp κ.stdLazyKernel h
  have hLh_mean : stationaryMean π Lh = 0 := by
    rw [hπ.stdLazyKernel.stationaryMean_markovStepOp, hh_mean]
  rw [hvar_g, hvar_Lg]
  have hcs := hrev.sq_stationaryInner_stdLazyKernel_le h Lh
  rw [← hrev.stdLazyKernel.stationaryInner_markovStepOp h Lh] at hcs
  have hpoinc : ∀ w : S → ℝ, stationaryMean π w = 0 →
      stationaryInner π w (markovStepOp κ.stdLazyKernel w) ≤
        (1 - κ.stdLazyKernel.spectralGap π) * stationaryInner π w w := fun w hw ↦ by
    have hp := hπ.stdLazyKernel.isPoincareConstant_spectralGap w
    have hvw : stationaryVar π w = stationaryInner π w w := by
      rw [stationaryVar_eq_sub_sq_mean, hw, sq, mul_zero, sub_zero]
    have hEw : κ.stdLazyKernel.dirichletEnergy π w =
        stationaryInner π w w - stationaryInner π w (markovStepOp κ.stdLazyKernel w) := by
      rw [dirichletEnergy_def, dirichletForm_def]
      change stationaryInner π (w - markovStepOp κ.stdLazyKernel w) w = _
      rw [stationaryInner_sub_left, stationaryInner_comm π (markovStepOp κ.stdLazyKernel w) w]
    rw [hvw, hEw] at hp; linarith
  have hnn_Lh : 0 ≤ stationaryInner π Lh (markovStepOp κ.stdLazyKernel Lh) := by
    rw [hrev.stationaryInner_stdLazyKernel_eq_quarter_sum_sq_add]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))
  have hprod := mul_le_mul (hpoinc h hh_mean) (hpoinc Lh hLh_mean) hnn_Lh
    (mul_nonneg (by linarith [hπ.spectralGap_stdLazyKernel_mem_Icc.2])
      (stationaryInner_self_nonneg π h))
  have hcomb : stationaryInner π Lh Lh ^ 2 ≤
      (1 - κ.stdLazyKernel.spectralGap π) ^ 2 * stationaryInner π h h *
        stationaryInner π Lh Lh := by linarith
  rcases eq_or_lt_of_le (stationaryInner_self_nonneg π Lh) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) (stationaryInner_self_nonneg π h)
  · nlinarith

/-- Exponential $\ell^2(\pi)$ variance decay $\mathrm{Var}_\pi(P_{\kappa_{\mathrm{lazy}}}^n f) \le
(1 - \gamma(\kappa_{\mathrm{lazy}}, \pi))^{2n}\,\mathrm{Var}_\pi(f)$. -/
theorem IsReversible.stationaryVar_iterate_stdLazyKernel_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (f : S → ℝ) (n : ℕ) :
    stationaryVar π ((markovStepOp κ.stdLazyKernel)^[n] f) ≤
      (1 - κ.stdLazyKernel.spectralGap π) ^ (2 * n) * stationaryVar π f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hrev.stationaryVar_stdLazyKernel_step_le _).trans
      ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq
        (by rw [← mul_assoc, ← _root_.pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]))

private lemma IsReversible.one_sub_spectralGap_stdLazyKernel_le_of_nonempty
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π)
    (hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty) :
    1 - κ.stdLazyKernel.spectralGap π ≤ 1 - κ.bottleneckRatio π ^ 2 / 4 := by
  rw [hrev.invariant.spectralGap_stdLazyKernel hne]
  linarith [hrev.half_sq_bottleneckRatio_le_spectralGap]

/-- Conductance variance-decay bound $\mathrm{Var}_\pi(P_{\kappa_{\mathrm{lazy}}}^n f) \le
(1 - \Phi_*(\kappa, \pi)^2 / 4)^{2n}\,\mathrm{Var}_\pi(f)$. -/
theorem IsReversible.stationaryVar_iterate_stdLazyKernel_le_of_bottleneckRatio
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (f : S → ℝ) (n : ℕ) :
    stationaryVar π ((markovStepOp κ.stdLazyKernel)^[n] f) ≤
      (1 - κ.bottleneckRatio π ^ 2 / 4) ^ (2 * n) * stationaryVar π f := by
  classical
  by_cases hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty
  · exact (hrev.stationaryVar_iterate_stdLazyKernel_le f n).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2])
        (hrev.one_sub_spectralGap_stdLazyKernel_le_of_nonempty hne) _) (stationaryVar_nonneg π f))
  · have hex : ¬ ∃ g : S → ℝ, 0 < stationaryVar π g :=
      mt (exists_stationaryVar_pos_iff_nonempty_cut π).mp hne
    push Not at hex
    have h0 : ∀ g : S → ℝ, stationaryVar π g = 0 := fun g ↦
      le_antisymm (hex g) (stationaryVar_nonneg π g)
    rw [h0, h0, mul_zero]

/-- Total-variation spectral-gap mixing bound for $x \in S$ with $\pi_{\mathbb{R}}(\{x\}) > 0$:
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^n(x, \cdot), \pi) \le
\sqrt{(1 - \pi_{\mathbb{R}}(\{x\})) / \pi_{\mathbb{R}}(\{x\})}\,
(1 - \gamma(\kappa_{\mathrm{lazy}}, \pi))^n$. -/
theorem IsReversible.tvDist_stdLazyKernel_pow_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {x : S} (hx : 0 < π.real {x}) (n : ℕ) :
    tvDist ((κ.stdLazyKernel ^ n) x) π ≤
      Real.sqrt ((1 - π.real {x}) / π.real {x}) * (1 - κ.stdLazyKernel.spectralGap π) ^ n := by
  let φ : S → ℝ := ({x} : Set S).indicator (fun _ ↦ (π.real {x})⁻¹)
  have hφ_bm : IsBoundedMeasurable φ := ⟨measurable_of_finite φ, (π.real {x})⁻¹, fun y ↦ by
    by_cases hy : y = x
    · subst hy; simp [φ, abs_of_pos (inv_pos.mpr hx)]
    · simp [φ, hy, inv_nonneg.mpr hx.le]⟩
  have hLn_eval : ∀ y : S, π.real {y} * ((markovStepOp κ.stdLazyKernel)^[n] φ y - 1) =
      ((κ.stdLazyKernel ^ n) x).real {y} - π.real {y} := fun y ↦ by
    rw [markovStepOp_iterate_eq_integral_pow κ.stdLazyKernel n hφ_bm y,
      ← stationaryMean_eq_integral ((κ.stdLazyKernel ^ n) y) φ, stationaryMean_def,
      Finset.sum_eq_single x (fun z _ hzx ↦ by simp [φ, hzx])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ x)))]
    simp only [φ, Set.mem_singleton_iff, Set.indicator_of_mem]
    have hrev_yx : π.real {y} * ((κ.stdLazyKernel ^ n) y).real {x} =
        π.real {x} * ((κ.stdLazyKernel ^ n) x).real {y} := by
      simpa only [Measure.real_def, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal (isReversible_iff_singleton.mp (hrev.stdLazyKernel.pow n) y x)
    linear_combination (π.real {x})⁻¹ * hrev_yx +
      ((κ.stdLazyKernel ^ n) x).real {y} * mul_inv_cancel₀ hx.ne'
  have hmean_φ : stationaryMean π φ = 1 := by
    rw [stationaryMean_def, Finset.sum_eq_single x (fun y _ hyx ↦ by simp [φ, hyx])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ x)))]; simp [φ, mul_inv_cancel₀ hx.ne']
  have hmean_Ln : stationaryMean π ((markovStepOp κ.stdLazyKernel)^[n] φ) = 1 := by
    suffices ∀ k : ℕ, stationaryMean π ((markovStepOp κ.stdLazyKernel)^[k] φ) = 1 from this n
    intro k; induction k with
    | zero => exact hmean_φ
    | succ j ih =>
      rw [Function.iterate_succ_apply', hrev.invariant.stdLazyKernel.stationaryMean_markovStepOp,
        ih]
  have hvar_φ : stationaryVar π φ = (1 - π.real {x}) / π.real {x} := by
    have hinner : stationaryInner π φ φ = (π.real {x})⁻¹ := by
      rw [stationaryInner_def, Finset.sum_eq_single x (fun y _ hyx ↦ by simp [φ, hyx])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ x)))]
      simp only [φ, Set.mem_singleton_iff, Set.indicator_of_mem]; field_simp [hx.ne']
    rw [stationaryVar_eq_sub_sq_mean, hinner, hmean_φ]; field_simp [hx.ne']
  have htv_sq : tvDist ((κ.stdLazyKernel ^ n) x) π ^ 2 ≤
      stationaryVar π ((markovStepOp κ.stdLazyKernel)^[n] φ) := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, stationaryVar_def, hmean_Ln]
    simpa [MeasureTheory.sum_measureReal_singleton] using
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun y : S ↦ |((κ.stdLazyKernel ^ n) x).real {y} - π.real {y}|)
        (f := fun y : S ↦ π.real {y})
        (g := fun y : S ↦ π.real {y} * ((markovStepOp κ.stdLazyKernel)^[n] φ y - 1) ^ 2)
        (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (fun y _ ↦ le_of_eq (by rw [← hLn_eval y, sq_abs]; ring))
  have hle1 : π.real {x} ≤ 1 := by
    have h := measureReal_mono (Set.subset_univ {x}) (μ := π); rwa [probReal_univ] at h
  have hbound : tvDist ((κ.stdLazyKernel ^ n) x) π ^ 2 ≤
      (Real.sqrt ((1 - π.real {x}) / π.real {x}) *
        (1 - κ.stdLazyKernel.spectralGap π) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hx.le), ← _root_.pow_mul, mul_comm n 2,
      mul_comm ((1 - π.real {x}) / _)]
    exact htv_sq.trans ((hrev.stationaryVar_iterate_stdLazyKernel_le φ n).trans_eq (by rw [hvar_φ]))
  exact le_of_sq_le_sq hbound (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (by linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2]) n))

/-- Conductance total-variation mixing bound for $x \in S$ with $\pi_{\mathbb{R}}(\{x\}) > 0$:
$\mathrm{d}_{\mathrm{TV}}(\kappa_{\mathrm{lazy}}^n(x, \cdot), \pi) \le
\pi_{\mathbb{R}}(\{x\})^{-1/2}\,(1 - \Phi_*(\kappa, \pi)^2 / 4)^n$. -/
theorem IsReversible.tvDist_stdLazyKernel_pow_le_of_bottleneckRatio
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {x : S} (hx : 0 < π.real {x}) (n : ℕ) :
    tvDist ((κ.stdLazyKernel ^ n) x) π ≤
      (1 / Real.sqrt (π.real {x})) * (1 - κ.bottleneckRatio π ^ 2 / 4) ^ n := by
  classical
  by_cases hne : {A : Set S | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty
  · refine (hrev.tvDist_stdLazyKernel_pow_le hx n).trans ?_
    have hle1 : π.real {x} ≤ 1 := by
      have h := measureReal_mono (Set.subset_univ {x}) (μ := π); rwa [probReal_univ] at h
    have hsqrt_le : Real.sqrt ((1 - π.real {x}) / π.real {x}) ≤ 1 / Real.sqrt (π.real {x}) := by
      rw [Real.sqrt_div (by linarith), div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hx)]
      exact Real.sqrt_le_one.mpr (by linarith [measureReal_nonneg (μ := π) (s := {x})])
    exact mul_le_mul hsqrt_le
      (pow_le_pow_left₀ (by linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2])
        (hrev.one_sub_spectralGap_stdLazyKernel_le_of_nonempty hne) n)
      (pow_nonneg (by linarith [hrev.invariant.spectralGap_stdLazyKernel_mem_Icc.2]) n)
      (by positivity)
  · have hx_gt : 1 / 2 < π.real {x} := by by_contra! hle; exact hne ⟨{x}, hx, hle⟩
    have hother : ∀ y : S, y ≠ x → π.real {y} = 0 := fun y hyx ↦ by
      by_contra hy0
      have hy_pos : 0 < π.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0)
      have hp : ∑ z ∈ ({x, y} : Finset S), π.real {z} ≤ ∑ z : S, π.real {z} :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      rw [Finset.sum_pair hyx.symm, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ,
        probReal_univ] at hp
      exact hne ⟨{y}, hy_pos, by linarith⟩
    have hx_eq_one : π.real {x} = 1 := by
      have hs : ∑ z : S, π.real {z} = 1 := by
        rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      rwa [Finset.sum_eq_single x (fun y _ hyx ↦ hother y hyx)
        (fun h ↦ False.elim (h (Finset.mem_univ x)))] at hs
    have h1 := hrev.tvDist_stdLazyKernel_pow_le hx n
    rw [hx_eq_one, sub_self, zero_div, Real.sqrt_zero, zero_mul] at h1
    rw [le_antisymm h1 tvDist_nonneg]
    have hphi := hrev.invariant.bottleneckRatio_mem_Icc
    exact mul_nonneg (by positivity) (pow_nonneg (by nlinarith [hphi.1, hphi.2]) n)

end LazyVarianceAndTVMixing

section Witnesses

/-- Sharpness witness for $\gamma \le 2\,\Phi_*$ on `Fin 2` (`\gamma = 2`). -/
theorem spectralGap_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).spectralGap
      (uniformOn (Set.univ : Set (Fin 2))) = 2 := by
  have hinv := isReversible_cycleKernel_two.invariant
  apply le_antisymm hinv.spectralGap_le_two
  have hex := (exists_stationaryVar_pos_iff_nonempty_cut _).mpr nonempty_cut_uniformOn_fin_two
  rw [hinv.le_spectralGap_iff_isPoincareConstant hex, isPoincareConstant_iff]; intro f
  rw [stationaryVar_eq_half_sum_sq_sub, hinv.dirichletEnergy_eq_half_sum_sq_sub]
  simp only [Fin.sum_univ_two, uniformOn_fin_two_real_singleton, cycleKernel_two_real_singleton]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide)]
  linarith [sq_nonneg (f 0 - f 1)]

/-- Non-vacuity witness on `Fin 2`: `(cycleKernel 2).stdLazyKernel` has $\Phi_* = 1 / 2$. -/
theorem bottleneckRatio_stdLazyKernel_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel.bottleneckRatio
      (uniformOn (Set.univ : Set (Fin 2))) = 1 / 2 := by
  rw [bottleneckRatio_stdLazyKernel _ _ nonempty_cut_uniformOn_fin_two,
    bottleneckRatio_cycleKernel_two, mul_one]

/-- Non-vacuity witness on `Fin 2`: `(cycleKernel 2).stdLazyKernel` has $\gamma = 1$. -/
theorem spectralGap_stdLazyKernel_cycleKernel_two :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel.spectralGap
      (uniformOn (Set.univ : Set (Fin 2))) = 1 := by
  rw [isReversible_cycleKernel_two.invariant.spectralGap_stdLazyKernel
    nonempty_cut_uniformOn_fin_two, spectralGap_cycleKernel_two]; norm_num

/-- Positive witness on `Fin 2`: $\gamma = 1$ is a Poincaré constant for `cycleKernel 2`. -/
theorem isPoincareConstant_cycleKernel_two_one :
    (TauCeti.Probability.cycleKernel 2).IsPoincareConstant
      (uniformOn (Set.univ : Set (Fin 2))) 1 := by
  have hex := (exists_stationaryVar_pos_iff_nonempty_cut _).mpr nonempty_cut_uniformOn_fin_two
  rw [← isReversible_cycleKernel_two.invariant.le_spectralGap_iff_isPoincareConstant hex,
    spectralGap_cycleKernel_two]; norm_num

/-- Negative witness on `Fin 2`: $\gamma = 3$ is not a Poincaré constant for `cycleKernel 2`. -/
theorem not_isPoincareConstant_cycleKernel_two_three :
    ¬ (TauCeti.Probability.cycleKernel 2).IsPoincareConstant
      (uniformOn (Set.univ : Set (Fin 2))) 3 := by
  have hex := (exists_stationaryVar_pos_iff_nonempty_cut _).mpr nonempty_cut_uniformOn_fin_two
  rw [← isReversible_cycleKernel_two.invariant.le_spectralGap_iff_isPoincareConstant hex,
    spectralGap_cycleKernel_two]; norm_num

end Witnesses

end ProbabilityTheory.Kernel
