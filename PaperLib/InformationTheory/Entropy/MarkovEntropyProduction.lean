module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropy Production, Coarse-Graining, and Cycle Affinities for Finite Markov Jump Processes

Finite-state continuous-time Markov entropy production, detailed balance characterization,
Schnakenberg's steady-state and cycle-affinity formulas, Kolmogorov's cycle criterion for
reversibility, and Esposito's three-term coarse-graining decomposition with monotonicity under
iterative state-space partitions.

## Main declarations

* `InformationTheory.edgeCurrent`, `InformationTheory.netCurrent`,
  `InformationTheory.fluxEntropyTerm`, `InformationTheory.IsBidirectionalFlux`.
* `InformationTheory.markovEntropyProduction`,
  `InformationTheory.markovEntropyProduction_nonneg`,
  `InformationTheory.markovEntropyProduction_eq_zero_iff_isJumpReversible`,
  `ProbabilityTheory.IsJumpInvariant.markovEntropyProduction_eq_sum_log_rate_div`.
* `InformationTheory.coarseGrainedCurrent`, `InformationTheory.coarseGrainedEntropyProduction`,
  `InformationTheory.intraMesostateEntropyProduction`,
  `InformationTheory.coarseGrainingFluxDivergence`,
  `InformationTheory.markovEntropyProduction_eq_esposito_sum`,
  `InformationTheory.coarseGrainedEntropyProduction_le`,
  `InformationTheory.coarseGrainedEntropyProduction_comp_le`.
* `InformationTheory.cycleEdges`, `InformationTheory.cycleAffinity`,
  `ProbabilityTheory.IsJumpReversible.cycleAffinity_eq_zero`,
  `InformationTheory.exists_isJumpReversible_of_cycleAffinity_eq_zero`.
* `InformationTheory.exists_fin_three_markovEntropyProduction_pos`,
  `InformationTheory.exists_fin_two_not_reversible_markovEntropyProduction_zero`.

## References

* Luca Cocconi, Guillaume Salbreux, Gunnar Pruessner, *Scaling of Entropy Production under
  Coarse Graining in Active Disordered Media*, arXiv:2109.05288 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Pairwise probability fluxes and entropy-production integrand -/

section Fluxes

variable {S : Type*} [MeasurableSpace S]

/-- One-way probability current $j_{xy} = \mu(\{x\}) q(x, y)$ from state $x$ to state $y$. -/
def edgeCurrent (μ : Measure S) (q : S → S → ℝ) (x y : S) : ℝ :=
  μ.real {x} * q x y

/-- Definitional expansion of `InformationTheory.edgeCurrent`. -/
theorem edgeCurrent_def (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    edgeCurrent μ q x y = μ.real {x} * q x y := by rfl

/-- Pointwise evaluation of `InformationTheory.edgeCurrent`. -/
@[simp, grind =] theorem edgeCurrent_apply (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    edgeCurrent μ q x y = μ.real {x} * q x y := by rfl

/-- Net probability current $J_{xy} = j_{xy} - j_{yx}$ from state $x$ to state $y$. -/
def netCurrent (μ : Measure S) (q : S → S → ℝ) (x y : S) : ℝ :=
  edgeCurrent μ q x y - edgeCurrent μ q y x

/-- Definitional expansion of `InformationTheory.netCurrent`. -/
theorem netCurrent_def (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    netCurrent μ q x y = edgeCurrent μ q x y - edgeCurrent μ q y x := by rfl

/-- Pointwise evaluation of `InformationTheory.netCurrent`. -/
@[simp, grind =] theorem netCurrent_apply (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    netCurrent μ q x y = edgeCurrent μ q x y - edgeCurrent μ q y x := by rfl

/-- Antisymmetry $J_{xy} = -J_{yx}$ of the net probability current. -/
theorem netCurrent_antisymm (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    netCurrent μ q x y = -netCurrent μ q y x := by
  simp [netCurrent_apply]

/-- Diagonal net probability current $J_{xx} = 0$. -/
theorem netCurrent_self (μ : Measure S) (q : S → S → ℝ) (x : S) :
    netCurrent μ q x x = 0 := by
  simp [netCurrent_apply]

/-- Off-diagonal one-way current nonnegativity when `q` has nonnegative off-diagonal entries. -/
theorem edgeCurrent_nonneg (μ : Measure S) {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {x y : S} (hxy : x ≠ y) : 0 ≤ edgeCurrent μ q x y :=
  mul_nonneg measureReal_nonneg (hq hxy)

/-- Under $\mu$-reversibility, the one-way current is symmetric off the diagonal. -/
theorem _root_.ProbabilityTheory.IsJumpReversible.edgeCurrent_symm {μ : Measure S}
    {q : S → S → ℝ} (hrev : IsJumpReversible μ q) {x y : S} (hxy : x ≠ y) :
    edgeCurrent μ q x y = edgeCurrent μ q y x :=
  hrev hxy

/-- Under $\mu$-reversibility, the net probability current vanishes identically. -/
theorem _root_.ProbabilityTheory.IsJumpReversible.netCurrent_eq_zero {μ : Measure S}
    {q : S → S → ℝ} (hrev : IsJumpReversible μ q) (x y : S) :
    netCurrent μ q x y = 0 := by
  by_cases hxy : x = y
  · subst hxy; simp [netCurrent_apply]
  · simp [netCurrent_apply, hrev hxy]

/-- Bidirectional flux support: $j_{xy} > 0 \iff j_{yx} > 0$ for all distinct states $x \ne y$. -/
def IsBidirectionalFlux (μ : Measure S) (q : S → S → ℝ) : Prop :=
  ∀ ⦃x y : S⦄, x ≠ y → (0 < edgeCurrent μ q x y ↔ 0 < edgeCurrent μ q y x)

/-- Definitional expansion of `InformationTheory.IsBidirectionalFlux`. -/
theorem isBidirectionalFlux_def (μ : Measure S) (q : S → S → ℝ) :
    IsBidirectionalFlux μ q =
      (∀ ⦃x y : S⦄, x ≠ y → (0 < edgeCurrent μ q x y ↔ 0 < edgeCurrent μ q y x)) := by rfl

/-- Characterization of `InformationTheory.IsBidirectionalFlux` via off-diagonal flux symmetry. -/
theorem isBidirectionalFlux_iff {μ : Measure S} {q : S → S → ℝ} :
    IsBidirectionalFlux μ q ↔
      ∀ ⦃x y : S⦄, x ≠ y → (0 < edgeCurrent μ q x y ↔ 0 < edgeCurrent μ q y x) := by rfl

/-- Symmetry of `IsBidirectionalFlux` in the two endpoints. -/
theorem IsBidirectionalFlux.symm {μ : Measure S} {q : S → S → ℝ}
    (hbi : IsBidirectionalFlux μ q) {x y : S} (hxy : x ≠ y) :
    0 < edgeCurrent μ q x y ↔ 0 < edgeCurrent μ q y x :=
  hbi hxy

end Fluxes

section FluxEntropyTerm

/-- Symmetrized logarithmic flux contribution $(a - b) \log(a / b)$.

Because this definition is totalized in `ℝ` using Lean's conventions `a / 0 = 0` and
`Real.log 0 = 0`, any boundary pair with `a = 0` or `b = 0` evaluates to `0` (rather than `+∞`
when exactly one of `a, b` is positive). It is therefore physically faithful to entropy
production only when `a` and `b` have the same positivity support (`0 < a ↔ 0 < b`). -/
def fluxEntropyTerm (a b : ℝ) : ℝ := (a - b) * Real.log (a / b)

/-- Definitional expansion of `InformationTheory.fluxEntropyTerm`. -/
theorem fluxEntropyTerm_def (a b : ℝ) :
    fluxEntropyTerm a b = (a - b) * Real.log (a / b) := by rfl

/-- Pointwise evaluation of `InformationTheory.fluxEntropyTerm`. -/
@[simp, grind =] theorem fluxEntropyTerm_apply (a b : ℝ) :
    fluxEntropyTerm a b = (a - b) * Real.log (a / b) := by rfl

/-- Vanishing of `fluxEntropyTerm` on equal arguments. -/
theorem fluxEntropyTerm_self (a : ℝ) : fluxEntropyTerm a a = 0 := by simp

private lemma mul_log_div_swap (a b : ℝ) :
    b * Real.log (a / b) = -(b * Real.log (b / a)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · rw [← inv_div b a, Real.log_inv]
      ring

/-- Symmetry `fluxEntropyTerm a b = fluxEntropyTerm b a`. -/
theorem fluxEntropyTerm_symm (a b : ℝ) : fluxEntropyTerm a b = fluxEntropyTerm b a := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · simp only [fluxEntropyTerm_apply]
      rw [← inv_div a b, Real.log_inv]
      ring

/-- Kullback-Leibler decomposition
$(a - b) \log(a / b) = a\,\mathrm{kl}(b / a) + b\,\mathrm{kl}(a / b)$ for $a, b > 0$. -/
theorem fluxEntropyTerm_eq_klFun {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    fluxEntropyTerm a b = a * klFun (b / a) + b * klFun (a / b) := by
  rw [fluxEntropyTerm_apply, klFun_apply, klFun_apply,
    Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
  field_simp [ha.ne', hb.ne']
  ring

/-- Nonnegativity of `fluxEntropyTerm a b` for all $a, b \ge 0$. -/
theorem fluxEntropyTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ fluxEntropyTerm a b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · rcases hb.eq_or_lt with rfl | hb'
    · simp
    · rw [fluxEntropyTerm_eq_klFun ha' hb']
      exact add_nonneg (mul_nonneg ha'.le (klFun_nonneg (div_pos hb' ha').le))
        (mul_nonneg hb'.le (klFun_nonneg (div_pos ha' hb').le))

/-- Zero characterization `fluxEntropyTerm a b = 0 ↔ a = b` for strictly positive $a, b > 0$. -/
theorem fluxEntropyTerm_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    fluxEntropyTerm a b = 0 ↔ a = b := by
  rw [fluxEntropyTerm_eq_klFun ha hb]
  have h1 : 0 ≤ a * klFun (b / a) := mul_nonneg ha.le (klFun_nonneg (div_pos hb ha).le)
  have h2 : 0 ≤ b * klFun (a / b) := mul_nonneg hb.le (klFun_nonneg (div_pos ha hb).le)
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero,
    or_iff_right ha.ne', or_iff_right hb.ne',
    klFun_eq_zero_iff (div_pos hb ha).le, klFun_eq_zero_iff (div_pos ha hb).le,
    div_eq_one_iff_eq ha.ne', div_eq_one_iff_eq hb.ne']
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h⟩⟩

private lemma mul_log_self_div_self (x : ℝ) : x * Real.log (x / x) = 0 := by
  by_cases hx : x = 0 <;> simp [hx]

private lemma sum_mul_log_div_sub_eq_sum_klFun {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hfg : ∀ i ∈ s, 0 ≤ f i ∧ 0 ≤ g i ∧ (0 < f i ↔ 0 < g i)) :
    (∑ i ∈ s, f i * Real.log (f i / g i)) -
        (∑ i ∈ s, f i) * Real.log ((∑ i ∈ s, f i) / (∑ i ∈ s, g i)) =
      ∑ i ∈ s,
        if ∑ j ∈ s, g j = 0 then 0
        else ((∑ j ∈ s, f j) / (∑ j ∈ s, g j)) * g i *
          klFun ((f i * ∑ j ∈ s, g j) / (g i * ∑ j ∈ s, f j)) := by
  set F := ∑ j ∈ s, f j
  set G := ∑ j ∈ s, g j
  have hFnn : 0 ≤ F := Finset.sum_nonneg fun i hi ↦ (hfg i hi).1
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun i hi ↦ (hfg i hi).2.1
  by_cases hG0 : G = 0
  · have hg0 : ∀ i ∈ s, g i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (hfg i hi).2.1).mp hG0
    have hf0 : ∀ i ∈ s, f i = 0 := fun i hi ↦ by
      rcases (hfg i hi).1.eq_or_lt with h0 | hpos
      · exact h0.symm
      · exfalso; have := (hfg i hi).2.2.mp hpos; linarith [hg0 i hi]
    have hF0 : F = 0 := Finset.sum_eq_zero hf0
    simp only [hG0, ↓reduceIte, Finset.sum_const_zero, sub_eq_zero]
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [hf0 i hi], hF0, zero_mul]
  · have hGpos : 0 < G := lt_of_le_of_ne hGnn (Ne.symm hG0)
    have hex : ∃ i ∈ s, 0 < g i := by
      by_contra hnone
      push Not at hnone
      exact hG0 (Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnone i hi) (hfg i hi).2.1)
    rcases hex with ⟨i₀, hi₀, hg₀⟩
    have hFpos : 0 < F := lt_of_lt_of_le ((hfg i₀ hi₀).2.2.mpr hg₀)
      (Finset.single_le_sum (fun i hi ↦ (hfg i hi).1) hi₀)
    have hterm : ∀ i ∈ s,
        (if G = 0 then 0 else (F / G) * g i * klFun ((f i * G) / (g i * F))) =
          f i * Real.log (f i / g i) - f i * Real.log (F / G) + (F / G) * g i - f i := by
      intro i hi
      simp only [hG0, ↓reduceIte]
      rcases (hfg i hi).2.1.eq_or_lt with hgi0 | hgipos
      · have hfi0 : f i = 0 := by
          rcases (hfg i hi).1.eq_or_lt with h0 | hpos
          · exact h0.symm
          · exfalso; have := (hfg i hi).2.2.mp hpos; linarith
        simp [← hgi0, hfi0]
      · have hfipos : 0 < f i := (hfg i hi).2.2.mpr hgipos
        rw [klFun_apply]
        have hratio : (f i * G) / (g i * F) = (f i / g i) / (F / G) := by
          field_simp [hgipos.ne', hFpos.ne', hGpos.ne']
        rw [hratio, Real.log_div (div_pos hfipos hgipos).ne' (div_pos hFpos hGpos).ne']
        field_simp [hgipos.ne', hFpos.ne', hGpos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change _ = _ - F * Real.log (F / G) + (F / G) * G - F
    rw [div_mul_cancel₀ _ hG0]
    ring

private lemma sum_mul_log_div_ge {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hfg : ∀ i ∈ s, 0 ≤ f i ∧ 0 ≤ g i ∧ (0 < f i ↔ 0 < g i)) :
    (∑ i ∈ s, f i) * Real.log ((∑ i ∈ s, f i) / (∑ i ∈ s, g i)) ≤
      ∑ i ∈ s, f i * Real.log (f i / g i) := by
  have heq := sum_mul_log_div_sub_eq_sum_klFun s f g hfg
  have hnonneg : 0 ≤ ∑ i ∈ s,
      if ∑ j ∈ s, g j = 0 then 0
      else ((∑ j ∈ s, f j) / (∑ j ∈ s, g j)) * g i *
        klFun ((f i * ∑ j ∈ s, g j) / (g i * ∑ j ∈ s, f j)) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    split_ifs with hG0
    · exact le_rfl
    · have hFnn : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg fun j hj ↦ (hfg j hj).1
      have hGnn : 0 ≤ ∑ j ∈ s, g j := Finset.sum_nonneg fun j hj ↦ (hfg j hj).2.1
      refine mul_nonneg (mul_nonneg (div_nonneg hFnn hGnn) (hfg i hi).2.1) (klFun_nonneg ?_)
      exact div_nonneg (mul_nonneg (hfg i hi).1 hGnn) (mul_nonneg (hfg i hi).2.1 hFnn)
  linarith

private lemma fluxEntropyTerm_sum_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hfg : ∀ i ∈ s, 0 ≤ f i ∧ 0 ≤ g i ∧ (0 < f i ↔ 0 < g i)) :
    fluxEntropyTerm (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤
      ∑ i ∈ s, fluxEntropyTerm (f i) (g i) := by
  have h1 := sum_mul_log_div_ge s f g hfg
  have h2 := sum_mul_log_div_ge s g f fun i hi ↦
    ⟨(hfg i hi).2.1, (hfg i hi).1, (hfg i hi).2.2.symm⟩
  have hsym_sum :
      (∑ i ∈ s, fluxEntropyTerm (f i) (g i)) =
        (∑ i ∈ s, f i * Real.log (f i / g i)) + (∑ i ∈ s, g i * Real.log (g i / f i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases (hfg i hi).1.eq_or_lt with hfi0 | hfipos
    · have hgi0 : g i = 0 := by
        rcases (hfg i hi).2.1.eq_or_lt with h0 | hgpos
        · exact h0.symm
        · exfalso; have := (hfg i hi).2.2.mpr hgpos; linarith
      simp [← hfi0, hgi0]
    · have hgipos : 0 < g i := (hfg i hi).2.2.mp hfipos
      rw [fluxEntropyTerm_apply, ← inv_div (f i) (g i), Real.log_inv]
      ring
  have hsym_tot :
      fluxEntropyTerm (∑ i ∈ s, f i) (∑ i ∈ s, g i) =
        (∑ i ∈ s, f i) * Real.log ((∑ i ∈ s, f i) / (∑ i ∈ s, g i)) +
          (∑ i ∈ s, g i) * Real.log ((∑ i ∈ s, g i) / (∑ i ∈ s, f i)) := by
    set F := ∑ i ∈ s, f i
    set G := ∑ i ∈ s, g i
    by_cases hF0 : F = 0
    · simp [hF0]
    · by_cases hG0 : G = 0
      · simp [hG0]
      · rw [fluxEntropyTerm_apply, ← inv_div F G, Real.log_inv]
        ring
  rw [hsym_sum, hsym_tot]
  exact add_le_add h1 h2

end FluxEntropyTerm

/-! ### 2. Microscopic entropy production, detailed balance, and Schnakenberg identity -/

section Microscopic

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Total microscopic internal entropy production rate
$\dot{S}_i = \frac{1}{2} \sum_{x, y \in S} (j_{xy} - j_{yx}) \log(j_{xy} / j_{yx})$.

Since `fluxEntropyTerm` is totalized in `ℝ` via `a / 0 = 0` and `Real.log 0 = 0`, strictly
one-way transitions (`j_{xy} > 0, j_{yx} = 0`) contribute `0` rather than `+∞`. Accordingly,
this `ℝ`-valued functional is physically meaningful under `IsBidirectionalFlux μ q`. -/
def markovEntropyProduction (μ : Measure S) (q : S → S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
    fluxEntropyTerm (edgeCurrent μ q x y) (edgeCurrent μ q y x)

/-- Definitional expansion of `InformationTheory.markovEntropyProduction`. -/
theorem markovEntropyProduction_def (μ : Measure S) (q : S → S → ℝ) :
    markovEntropyProduction μ q =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
        fluxEntropyTerm (edgeCurrent μ q x y) (edgeCurrent μ q y x) := by rfl

/-- Nonnegativity $\dot{S}_i(\mu, q) \ge 0$ for every rate kernel with nonnegative off-diagonal
entries. -/
theorem markovEntropyProduction_nonneg (μ : Measure S) {q : S → S → ℝ} (hq : HasNonnegOffDiag q) :
    0 ≤ markovEntropyProduction μ q := by
  rw [markovEntropyProduction_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · exact fluxEntropyTerm_nonneg (edgeCurrent_nonneg μ hq hxy)
      (edgeCurrent_nonneg μ hq (Ne.symm hxy))

/-- Equivalent one-way flux expansion
$\dot{S}_i = \sum_{x, y} j_{xy} \log(j_{xy} / j_{yx})$. -/
theorem markovEntropyProduction_eq_sum_edgeCurrent_log (μ : Measure S) (q : S → S → ℝ) :
    markovEntropyProduction μ q =
      ∑ x : S, ∑ y : S,
        edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x) := by
  rw [markovEntropyProduction_def]
  simp only [fluxEntropyTerm_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have hswap :
      (∑ x : S, ∑ y : S,
        edgeCurrent μ q y x * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) =
      -(∑ x : S, ∑ y : S,
        edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ mul_log_div_swap _ _
  linarith

/-- Characterization of zero entropy production as detailed balance (`IsJumpReversible`) when
off-diagonal rates are nonnegative and flux support is bidirectional. -/
theorem markovEntropyProduction_eq_zero_iff_isJumpReversible {μ : Measure S} {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hbi : IsBidirectionalFlux μ q) :
    markovEntropyProduction μ q = 0 ↔ IsJumpReversible μ q := by
  rw [markovEntropyProduction_def, mul_eq_zero, or_iff_right (by norm_num)]
  have hnonneg : ∀ x ∈ (Finset.univ : Finset S), ∀ y ∈ (Finset.univ : Finset S),
      0 ≤ fluxEntropyTerm (edgeCurrent μ q x y) (edgeCurrent μ q y x) := by
    intro x _ y _
    by_cases hxy : x = y
    · subst hxy; simp
    · exact fluxEntropyTerm_nonneg (edgeCurrent_nonneg μ hq hxy)
        (edgeCurrent_nonneg μ hq (Ne.symm hxy))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦ Finset.sum_nonneg (hnonneg x hx)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun y hy ↦ hnonneg _ (Finset.mem_univ _) y hy),
    Finset.mem_univ, forall_true_left]
  constructor
  · intro h x y hxy
    have hterm := h x y
    have hnn1 := edgeCurrent_nonneg μ hq hxy
    have hnn2 := edgeCurrent_nonneg μ hq (Ne.symm hxy)
    rcases hnn1.eq_or_lt with h1 | h1
    · have h2 : edgeCurrent μ q y x = 0 := by
        rcases hnn2.eq_or_lt with h2 | h2
        · exact h2.symm
        · exfalso; exact absurd ((hbi hxy).mpr h2) (by linarith)
      exact h1.symm.trans h2.symm
    · have h2 : 0 < edgeCurrent μ q y x := (hbi hxy).mp h1
      exact (fluxEntropyTerm_eq_zero_iff h1 h2).mp hterm
  · intro hrev x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hrev hxy]

section InvariantProperties

variable [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]

/-- Under a jump-invariant measure $\mu$, the outgoing net currents at each state sum to zero. -/
theorem _root_.ProbabilityTheory.IsJumpInvariant.sum_netCurrent_eq_zero {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (x : S) : ∑ y : S, netCurrent μ q x y = 0 := by
  simp only [netCurrent_apply, Finset.sum_sub_distrib, edgeCurrent_apply]
  rw [← Finset.mul_sum, hμ.sum_measureReal_mul_eq x, sub_self]

/-- Invariance plus symmetric positive rate support implies bidirectional flux support
(without requiring `μ` to be strictly positive on all states). -/
theorem isBidirectionalFlux_of_invariant {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hμ : IsJumpInvariant μ q) (hsym : ∀ ⦃x y : S⦄, x ≠ y → (0 < q x y ↔ 0 < q y x)) :
    IsBidirectionalFlux μ q := by
  intro x y hxy
  have aux : ∀ u v : S, u ≠ v → 0 < edgeCurrent μ q u v → 0 < edgeCurrent μ q v u := by
    intro u v huv huvpos
    simp only [edgeCurrent_apply] at huvpos ⊢
    have hμu : 0 < μ.real {u} := by
      by_contra hle
      have h0 : μ.real {u} = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      rw [h0, zero_mul] at huvpos; exact lt_irrefl 0 huvpos
    have hquv : 0 < q u v := by
      by_contra hle
      have h0 : q u v = 0 := le_antisymm (not_lt.mp hle) (hq huv)
      rw [h0, mul_zero] at huvpos; exact lt_irrefl 0 huvpos
    have hqvu : 0 < q v u := (hsym huv).mp hquv
    have hμv : 0 < μ.real {v} := by
      by_contra hle
      have h0 : μ.real {v} = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      have hbal := measureReal_mul_eq_zero_of_isJumpInvariant hq hμ h0 (Ne.symm huv)
      rw [hbal] at huvpos; exact lt_irrefl 0 huvpos
    exact mul_pos hμv hqvu
  exact ⟨aux x y hxy, aux y x (Ne.symm hxy)⟩

/-- **Schnakenberg steady-state identity**: at a strictly positive jump-invariant measure $\mu$
with nonnegative off-diagonal rates and bidirectional positive rate support, the entropy
production eliminates $\mu$:
$$\dot{S}_i = \frac{1}{2} \sum_{x, y \in S} J_{xy} \log \frac{q(x, y)}{q(y, x)}.$$ -/
theorem _root_.ProbabilityTheory.IsJumpInvariant.markovEntropyProduction_eq_sum_log_rate_div
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q)
    (hpos : ∀ x : S, 0 < μ.real {x}) (hsym : ∀ ⦃x y : S⦄, x ≠ y → (0 < q x y ↔ 0 < q y x)) :
    markovEntropyProduction μ q =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, netCurrent μ q x y * Real.log (q x y / q y x) := by
  rw [markovEntropyProduction_def]
  have hsplit :
      (∑ x : S, ∑ y : S, fluxEntropyTerm (edgeCurrent μ q x y) (edgeCurrent μ q y x)) =
        (∑ x : S, ∑ y : S, netCurrent μ q x y * Real.log (μ.real {x} / μ.real {y})) +
        (∑ x : S, ∑ y : S, netCurrent μ q x y * Real.log (q x y / q y x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [netCurrent_apply]
    · rcases (hq hxy).eq_or_lt with hq0 | hqpos
      · have hq0' : q y x = 0 := by
          rcases (hq (Ne.symm hxy)).eq_or_lt with h0 | hpos'
          · exact h0.symm
          · exfalso; have := (hsym hxy).mpr hpos'; linarith
        simp [netCurrent_apply, ← hq0, hq0']
      · have hqpos' : 0 < q y x := (hsym hxy).mp hqpos
        have hμx : 0 < μ.real {x} := hpos x
        have hμy : 0 < μ.real {y} := hpos y
        rw [fluxEntropyTerm_apply, ← netCurrent_apply]
        have hdiv :
            (edgeCurrent μ q x y / edgeCurrent μ q y x) =
              (μ.real {x} / μ.real {y}) * (q x y / q y x) := by
          simp only [edgeCurrent_apply]; ring
        rw [hdiv, Real.log_mul (div_pos hμx hμy).ne' (div_pos hqpos hqpos').ne']
        ring
  have hvanish :
      (∑ x : S, ∑ y : S, netCurrent μ q x y * Real.log (μ.real {x} / μ.real {y})) = 0 := by
    have hlog : ∀ x y : S,
        netCurrent μ q x y * Real.log (μ.real {x} / μ.real {y}) =
          netCurrent μ q x y * Real.log (μ.real {x}) -
            netCurrent μ q x y * Real.log (μ.real {y}) := fun x y ↦ by
      rw [Real.log_div (hpos x).ne' (hpos y).ne']; ring
    simp_rw [hlog, Finset.sum_sub_distrib]
    have h1 : (∑ x : S, ∑ y : S, netCurrent μ q x y * Real.log (μ.real {x})) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [← Finset.sum_mul, hμ.sum_netCurrent_eq_zero x, zero_mul]
    have h2 : (∑ x : S, ∑ y : S, netCurrent μ q x y * Real.log (μ.real {y})) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hnet : ∑ x : S, netCurrent μ q x y = -∑ x : S, netCurrent μ q y x := by
        simp_rw [netCurrent_antisymm μ q _ y, Finset.sum_neg_distrib]
      rw [← Finset.sum_mul, hnet, hμ.sum_netCurrent_eq_zero y, neg_zero, zero_mul]
    rw [h1, h2, sub_zero]
  rw [hsplit, hvanish, zero_add]

end InvariantProperties

end Microscopic

/-! ### 3. Coarse-graining, Esposito three-term decomposition, and monotonicity -/

section CoarseGraining

section Current

variable {S M : Type*} [Fintype S] [MeasurableSpace S]

/-- Coarse-grained one-way probability current from mesostate $\alpha$ to mesostate $\beta$
under a partition map $p : S \to M$:
$$j_{\alpha\beta}(p) = \sum_{x \in p^{-1}(\alpha)} \sum_{y \in p^{-1}(\beta)}
  \mu(\{x\}) q(x, y).$$ -/
def coarseGrainedCurrent (μ : Measure S) (q : S → S → ℝ) (p : S → M) (α β : M) : ℝ := by
  classical exact ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = β),
    edgeCurrent μ q x y

/-- Definitional expansion of `InformationTheory.coarseGrainedCurrent`. -/
theorem coarseGrainedCurrent_def [DecidableEq M] (μ : Measure S) (q : S → S → ℝ)
    (p : S → M) (α β : M) :
    coarseGrainedCurrent μ q p α β =
      ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = β),
        edgeCurrent μ q x y := by
  dsimp only [coarseGrainedCurrent]
  convert rfl

/-- Nonnegativity of off-diagonal coarse-grained currents ($\alpha \ne \beta$) when $q$ has
nonnegative off-diagonal entries. -/
theorem coarseGrainedCurrent_nonneg (μ : Measure S) {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (p : S → M) {α β : M} (hαβ : α ≠ β) :
    0 ≤ coarseGrainedCurrent μ q p α β := by
  classical
  rw [coarseGrainedCurrent_def]
  refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ hαβ <| by
    have hx' : p x = α := (Finset.mem_filter.mp hx).2
    have hy' : p y = β := (Finset.mem_filter.mp hy).2
    exact hx'.symm.trans (h ▸ hy')
  exact edgeCurrent_nonneg μ hq hxy

end Current

private lemma sum_comp_fiber_eq {S M N : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    [DecidableEq N] (p₁ : S → M) (p₂ : M → N) (γ : N) (f : S → ℝ) :
    ∑ x ∈ Finset.univ.filter ((p₂ ∘ p₁) · = γ), f x =
      ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ x ∈ Finset.univ.filter (p₁ · = α), f x := by
  simp only [Finset.sum_filter, Function.comp_apply]
  have h1 :
      (∑ α : M, if p₂ α = γ then ∑ x : S, (if p₁ x = α then f x else 0) else 0) =
        ∑ α : M, ∑ x : S, if p₁ x = α ∧ p₂ α = γ then f x else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : p₂ α = γ <;> simp [hα]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h2 : (∑ α : M, if p₁ x = α ∧ p₂ α = γ then f x else 0) =
      ∑ α : M, if α = p₁ x then (if p₂ (p₁ x) = γ then f x else 0) else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h : α = p₁ x
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h2, Finset.sum_ite_eq' Finset.univ (p₁ x) (fun _ ↦ if p₂ (p₁ x) = γ then f x else 0)]
  simp

private lemma sum_univ_fiber_eq {S M : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (p : S → M) (f : S → ℝ) :
    ∑ α : M, ∑ x ∈ Finset.univ.filter (p · = α), f x = ∑ x : S, f x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : (∑ α : M, if p x = α then f x else 0) = ∑ α : M, if α = p x then f x else 0 :=
    Finset.sum_congr rfl fun α _ ↦ by simp only [eq_comm]
  rw [h]
  simp

private lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hpos : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra h
  push Not at h
  linarith [Finset.sum_nonpos h]

/-- Composition of coarse-grained currents along `p₂ ∘ p₁`: the current between macro-states
is the double sum of intermediate mesostate currents. -/
theorem coarseGrainedCurrent_comp {S M N : Type*} [Fintype S] [Fintype M] [MeasurableSpace S]
    [DecidableEq N] (μ : Measure S) (q : S → S → ℝ) (p₁ : S → M) (p₂ : M → N) (γ δ : N) :
    coarseGrainedCurrent μ q (p₂ ∘ p₁) γ δ =
      ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ β ∈ Finset.univ.filter (p₂ · = δ),
        coarseGrainedCurrent μ q p₁ α β := by
  classical
  simp only [coarseGrainedCurrent_def]
  rw [sum_comp_fiber_eq p₁ p₂ γ]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hin : ∀ x ∈ Finset.univ.filter (p₁ · = α),
      (∑ y ∈ Finset.univ.filter ((p₂ ∘ p₁) · = δ), edgeCurrent μ q x y) =
        ∑ β ∈ Finset.univ.filter (p₂ · = δ),
          ∑ y ∈ Finset.univ.filter (p₁ · = β), edgeCurrent μ q x y :=
    fun x _ ↦ sum_comp_fiber_eq p₁ p₂ δ (edgeCurrent μ q x)
  rw [Finset.sum_congr rfl hin, Finset.sum_comm]

section Decomposition

variable {S M : Type*} [Fintype S] [Fintype M] [MeasurableSpace S]

/-- Effective mesoscopic entropy production rate under a partition $p : S \to M$:
$$\dot{S}_1(p) = \frac{1}{2} \sum_{\alpha, \beta \in M}
  \bigl(j_{\alpha\beta}(p) - j_{\beta\alpha}(p)\bigr)
  \log \frac{j_{\alpha\beta}(p)}{j_{\beta\alpha}(p)}.$$

As with `markovEntropyProduction`, this `ℝ`-valued definition relies on Lean's totalization
`a / 0 = 0` and `Real.log 0 = 0`, and is physically faithful under `IsBidirectionalFlux μ q`. -/
def coarseGrainedEntropyProduction (μ : Measure S) (q : S → S → ℝ) (p : S → M) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : M, ∑ β : M,
    fluxEntropyTerm (coarseGrainedCurrent μ q p α β) (coarseGrainedCurrent μ q p β α)

/-- Definitional expansion of `InformationTheory.coarseGrainedEntropyProduction`. -/
theorem coarseGrainedEntropyProduction_def (μ : Measure S) (q : S → S → ℝ) (p : S → M) :
    coarseGrainedEntropyProduction μ q p =
      (1 / 2 : ℝ) * ∑ α : M, ∑ β : M,
        fluxEntropyTerm (coarseGrainedCurrent μ q p α β) (coarseGrainedCurrent μ q p β α) := by
  rfl

/-- Nonnegativity of coarse-grained entropy production when `q` has nonnegative off-diagonal
entries. -/
theorem coarseGrainedEntropyProduction_nonneg (μ : Measure S) {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (p : S → M) :
    0 ≤ coarseGrainedEntropyProduction μ q p := by
  classical
  rw [coarseGrainedEntropyProduction_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ ?_)
  by_cases hαβ : α = β
  · subst hαβ; simp
  · exact fluxEntropyTerm_nonneg (coarseGrainedCurrent_nonneg μ hq p hαβ)
      (coarseGrainedCurrent_nonneg μ hq p (Ne.symm hαβ))

/-- Under the identity partition `id : S → S`, coarse-grained entropy production equals the full
microscopic entropy production. -/
theorem coarseGrainedEntropyProduction_id (μ : Measure S) (q : S → S → ℝ) :
    coarseGrainedEntropyProduction μ q id = markovEntropyProduction μ q := by
  classical
  rw [coarseGrainedEntropyProduction_def, markovEntropyProduction_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hcur (u v : S) : coarseGrainedCurrent μ q id u v = edgeCurrent μ q u v := by
    rw [coarseGrainedCurrent_def]
    simp [Finset.sum_filter]
  rw [hcur x y, hcur y x]

/-- Under a constant (single-mesostate) partition, coarse-grained entropy production vanishes. -/
theorem coarseGrainedEntropyProduction_const (μ : Measure S) (q : S → S → ℝ) (m₀ : M) :
    coarseGrainedEntropyProduction μ q (fun _ ↦ m₀) = 0 := by
  classical
  rw [coarseGrainedEntropyProduction_def]
  have hzero : ∀ α β : M,
      fluxEntropyTerm (coarseGrainedCurrent μ q (fun _ ↦ m₀) α β)
        (coarseGrainedCurrent μ q (fun _ ↦ m₀) β α) = 0 := by
    intro α β
    by_cases hα : α = m₀ <;> by_cases hβ : β = m₀
    · subst hα hβ; simp
    · have h0 : coarseGrainedCurrent μ q (fun _ ↦ m₀) α β = 0 := by
        rw [coarseGrainedCurrent_def]; simp [Ne.symm hβ]
      have h0' : coarseGrainedCurrent μ q (fun _ ↦ m₀) β α = 0 := by
        rw [coarseGrainedCurrent_def]; simp [Ne.symm hβ]
      simp [h0, h0']
    · have h0 : coarseGrainedCurrent μ q (fun _ ↦ m₀) α β = 0 := by
        rw [coarseGrainedCurrent_def]; simp [Ne.symm hα]
      have h0' : coarseGrainedCurrent μ q (fun _ ↦ m₀) β α = 0 := by
        rw [coarseGrainedCurrent_def]; simp [Ne.symm hα]
      simp [h0, h0']
    · have h0 : coarseGrainedCurrent μ q (fun _ ↦ m₀) α β = 0 := by
        rw [coarseGrainedCurrent_def]; simp [Ne.symm hα]
      have h0' : coarseGrainedCurrent μ q (fun _ ↦ m₀) β α = 0 := by
        rw [coarseGrainedCurrent_def]; simp [Ne.symm hβ]
      simp [h0, h0']
  simp_rw [hzero]
  simp

/-- Intra-mesostate entropy production contribution $\dot{S}_2(p)$ from transitions internal to
each mesostate block $p^{-1}(\alpha)$. -/
def intraMesostateEntropyProduction (μ : Measure S) (q : S → S → ℝ) (p : S → M) : ℝ := by
  classical exact (1 / 2 : ℝ) * ∑ α : M,
    ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α),
      fluxEntropyTerm (edgeCurrent μ q x y) (edgeCurrent μ q y x)

/-- Definitional expansion of `InformationTheory.intraMesostateEntropyProduction`. -/
theorem intraMesostateEntropyProduction_def [DecidableEq M] (μ : Measure S) (q : S → S → ℝ)
    (p : S → M) :
    intraMesostateEntropyProduction μ q p =
      (1 / 2 : ℝ) * ∑ α : M,
        ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α),
          fluxEntropyTerm (edgeCurrent μ q x y) (edgeCurrent μ q y x) := by
  dsimp only [intraMesostateEntropyProduction]
  convert rfl

/-- Nonnegativity of intra-mesostate entropy production when `q` has nonnegative off-diagonal
entries. -/
theorem intraMesostateEntropyProduction_nonneg (μ : Measure S) {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (p : S → M) :
    0 ≤ intraMesostateEntropyProduction μ q p := by
  classical
  rw [intraMesostateEntropyProduction_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · exact fluxEntropyTerm_nonneg (edgeCurrent_nonneg μ hq hxy)
      (edgeCurrent_nonneg μ hq (Ne.symm hxy))

/-- Inter-mesostate channel Kullback-Leibler divergence contribution $\dot{S}_3(p)$ measuring
dissipation lost to aggregating distinct microscopic transition channels between distinct
mesostates $\alpha \ne \beta$. -/
def coarseGrainingFluxDivergence (μ : Measure S) (q : S → S → ℝ) (p : S → M) : ℝ := by
  classical exact ∑ α : M, ∑ β ∈ Finset.univ.erase α,
    ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = β),
      if coarseGrainedCurrent μ q p β α = 0 then 0
      else (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α) *
        edgeCurrent μ q y x *
        klFun ((edgeCurrent μ q x y * coarseGrainedCurrent μ q p β α) /
          (edgeCurrent μ q y x * coarseGrainedCurrent μ q p α β))

/-- Definitional expansion of `InformationTheory.coarseGrainingFluxDivergence`. -/
theorem coarseGrainingFluxDivergence_def [DecidableEq M] (μ : Measure S) (q : S → S → ℝ)
    (p : S → M) :
    coarseGrainingFluxDivergence μ q p =
      ∑ α : M, ∑ β ∈ Finset.univ.erase α,
        ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = β),
          if coarseGrainedCurrent μ q p β α = 0 then 0
          else (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α) *
            edgeCurrent μ q y x *
            klFun ((edgeCurrent μ q x y * coarseGrainedCurrent μ q p β α) /
              (edgeCurrent μ q y x * coarseGrainedCurrent μ q p α β)) := by
  dsimp only [coarseGrainingFluxDivergence]
  convert rfl

/-- Nonnegativity of `coarseGrainingFluxDivergence` when `q` has nonnegative off-diagonal
entries. -/
theorem coarseGrainingFluxDivergence_nonneg (μ : Measure S) {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (p : S → M) :
    0 ≤ coarseGrainingFluxDivergence μ q p := by
  classical
  rw [coarseGrainingFluxDivergence_def]
  refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β hβ ↦
    Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦ ?_
  have hαβ : α ≠ β := (Finset.ne_of_mem_erase hβ).symm
  have hxy : x ≠ y := fun h ↦ hαβ <|
    ((Finset.mem_filter.mp hx).2).symm.trans (h ▸ (Finset.mem_filter.mp hy).2)
  split_ifs with h0
  · exact le_rfl
  · have h1 := coarseGrainedCurrent_nonneg μ hq p hαβ
    have h2 := coarseGrainedCurrent_nonneg μ hq p (Ne.symm hαβ)
    have h3 := edgeCurrent_nonneg μ hq hxy
    have h4 := edgeCurrent_nonneg μ hq (Ne.symm hxy)
    refine mul_nonneg (mul_nonneg (div_nonneg h1 h2) h4) (klFun_nonneg ?_)
    exact div_nonneg (mul_nonneg h3 h2) (mul_nonneg h4 h1)

/-- **Esposito three-term decomposition**: under nonnegative off-diagonal rates and bidirectional
flux support, microscopic entropy production splits into the coarse-grained entropy production
$\dot{S}_1(p)$, intra-mesostate entropy production $\dot{S}_2(p)$, and inter-mesostate channel
Kullback-Leibler divergence $\dot{S}_3(p)$:
$$\dot{S}_i = \dot{S}_1(p) + \dot{S}_2(p) + \dot{S}_3(p).$$ -/
theorem markovEntropyProduction_eq_esposito_sum {μ : Measure S} {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hbi : IsBidirectionalFlux μ q) (p : S → M) :
    markovEntropyProduction μ q =
      coarseGrainedEntropyProduction μ q p +
        intraMesostateEntropyProduction μ q p +
        coarseGrainingFluxDivergence μ q p := by
  classical
  have hdiv :
      coarseGrainingFluxDivergence μ q p =
        (∑ α : M, ∑ β ∈ Finset.univ.erase α,
          ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = β),
            edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) -
        (∑ α : M, ∑ β ∈ Finset.univ.erase α,
          coarseGrainedCurrent μ q p α β *
            Real.log (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α)) := by
    rw [coarseGrainingFluxDivergence_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hαβ : α ≠ β := (Finset.ne_of_mem_erase hβ).symm
    let s : Finset (S × S) :=
      Finset.univ.filter (p · = α) ×ˢ Finset.univ.filter (p · = β)
    have hs_fg : ∀ e ∈ s, 0 ≤ edgeCurrent μ q e.1 e.2 ∧ 0 ≤ edgeCurrent μ q e.2 e.1 ∧
        (0 < edgeCurrent μ q e.1 e.2 ↔ 0 < edgeCurrent μ q e.2 e.1) := by
      intro ⟨x, y⟩ he
      have hx : p x = α := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
      have hy : p y = β := (Finset.mem_filter.mp (Finset.mem_product.mp he).2).2
      have hxy : x ≠ y := fun h ↦ hαβ (hx.symm.trans (h ▸ hy))
      exact ⟨edgeCurrent_nonneg μ hq hxy, edgeCurrent_nonneg μ hq (Ne.symm hxy), hbi hxy⟩
    have hkl := sum_mul_log_div_sub_eq_sum_klFun s
      (fun e ↦ edgeCurrent μ q e.1 e.2) (fun e ↦ edgeCurrent μ q e.2 e.1) hs_fg
    have hsF : ∑ e ∈ s, edgeCurrent μ q e.1 e.2 = coarseGrainedCurrent μ q p α β := by
      rw [coarseGrainedCurrent_def, Finset.sum_product]
    have hsG : ∑ e ∈ s, edgeCurrent μ q e.2 e.1 = coarseGrainedCurrent μ q p β α := by
      rw [coarseGrainedCurrent_def, Finset.sum_product, Finset.sum_comm]
    rw [hsF, hsG] at hkl
    dsimp only [s] at hkl
    rw [Finset.sum_product, Finset.sum_product] at hkl
    exact hkl.symm
  have hS1 :
      coarseGrainedEntropyProduction μ q p =
        ∑ α : M, ∑ β ∈ Finset.univ.erase α,
          coarseGrainedCurrent μ q p α β *
            Real.log (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α) := by
    rw [coarseGrainedEntropyProduction_def]
    have hfull :
        (1 / 2 : ℝ) * ∑ α : M, ∑ β : M,
            fluxEntropyTerm (coarseGrainedCurrent μ q p α β) (coarseGrainedCurrent μ q p β α) =
          ∑ α : M, ∑ β : M,
            coarseGrainedCurrent μ q p α β *
              Real.log (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α) := by
      simp only [fluxEntropyTerm_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
      have hswap :
          (∑ α : M, ∑ β : M,
            coarseGrainedCurrent μ q p β α *
              Real.log (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α)) =
          -(∑ α : M, ∑ β : M,
            coarseGrainedCurrent μ q p α β *
              Real.log (coarseGrainedCurrent μ q p α β / coarseGrainedCurrent μ q p β α)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun β _ ↦ mul_log_div_swap _ _
      linarith
    rw [hfull]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), mul_log_self_div_self, zero_add]
  have hS2 :
      intraMesostateEntropyProduction μ q p =
        ∑ α : M, ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α),
          edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x) := by
    rw [intraMesostateEntropyProduction_def]
    have hswap :
        (∑ α : M, ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α),
          edgeCurrent μ q y x * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) =
        -(∑ α : M, ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α),
          edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ mul_log_div_swap _ _
    simp only [fluxEntropyTerm_apply, sub_mul, Finset.sum_sub_distrib, mul_sub] at *
    linarith
  have htot :
      markovEntropyProduction μ q =
        (∑ α : M, ∑ β ∈ Finset.univ.erase α,
          ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = β),
            edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) +
        (∑ α : M, ∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α),
          edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)) := by
    rw [markovEntropyProduction_eq_sum_edgeCurrent_log, ← sum_univ_fiber_eq p]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ.erase α)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← sum_univ_fiber_eq p fun y ↦
      edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x)]
    rw [add_comm]
    exact (Finset.add_sum_erase (Finset.univ : Finset M) (fun β ↦
      ∑ y ∈ Finset.univ.filter (p · = β),
        edgeCurrent μ q x y * Real.log (edgeCurrent μ q x y / edgeCurrent μ q y x))
      (Finset.mem_univ α)).symm
  linarith [hdiv, hS1, hS2, htot]

/-- **Esposito coarse-graining inequality**: coarse-grained entropy production never exceeds the
microscopic entropy production under nonnegative off-diagonal rates and bidirectional flux
support. -/
theorem coarseGrainedEntropyProduction_le {μ : Measure S} {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hbi : IsBidirectionalFlux μ q) (p : S → M) :
    coarseGrainedEntropyProduction μ q p ≤ markovEntropyProduction μ q := by
  rw [markovEntropyProduction_eq_esposito_sum hq hbi p]
  have h2 := intraMesostateEntropyProduction_nonneg μ hq p
  have h3 := coarseGrainingFluxDivergence_nonneg μ hq p
  linarith

end Decomposition

/-- **Iterative coarse-graining monotonicity**: successively coarse-graining via $p_2 \circ p_1$
never increases the effective entropy production compared to $p_1$:
$$\dot{S}_1(p_2 \circ p_1) \le \dot{S}_1(p_1).$$ -/
theorem coarseGrainedEntropyProduction_comp_le {S M N : Type*} [Fintype S] [Fintype M] [Fintype N]
    [MeasurableSpace S] {μ : Measure S} {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hbi : IsBidirectionalFlux μ q) (p₁ : S → M) (p₂ : M → N) :
    coarseGrainedEntropyProduction μ q (p₂ ∘ p₁) ≤ coarseGrainedEntropyProduction μ q p₁ := by
  classical
  have hbij₁ : ∀ ⦃α β : M⦄, α ≠ β →
      0 ≤ coarseGrainedCurrent μ q p₁ α β ∧ 0 ≤ coarseGrainedCurrent μ q p₁ β α ∧
        (0 < coarseGrainedCurrent μ q p₁ α β ↔ 0 < coarseGrainedCurrent μ q p₁ β α) := by
    intro α β hαβ
    refine ⟨coarseGrainedCurrent_nonneg μ hq p₁ hαβ,
      coarseGrainedCurrent_nonneg μ hq p₁ (Ne.symm hαβ), ?_⟩
    suffices hdir : ∀ u v : M, u ≠ v →
        0 < coarseGrainedCurrent μ q p₁ u v → 0 < coarseGrainedCurrent μ q p₁ v u by
      exact ⟨hdir α β hαβ, hdir β α (Ne.symm hαβ)⟩
    intro u v huv hpos
    rw [coarseGrainedCurrent_def] at hpos ⊢
    obtain ⟨x, hx, hsumx⟩ := exists_pos_of_sum_pos hpos
    obtain ⟨y, hy, hxy_pos⟩ := exists_pos_of_sum_pos hsumx
    have hx' : p₁ x = u := (Finset.mem_filter.mp hx).2
    have hy' : p₁ y = v := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := fun h ↦ huv (hx'.symm.trans (h ▸ hy'))
    have hyx_pos : 0 < edgeCurrent μ q y x := (hbi hxy).mp hxy_pos
    have hsumy : edgeCurrent μ q y x ≤
        ∑ b ∈ Finset.univ.filter (p₁ · = u), edgeCurrent μ q y b :=
      Finset.single_le_sum (f := fun b ↦ edgeCurrent μ q y b)
        (fun b hb ↦ edgeCurrent_nonneg μ hq fun h ↦ by
          subst h
          exact huv ((Finset.mem_filter.mp hb).2.symm.trans hy')) hx
    refine (lt_of_lt_of_le hyx_pos hsumy).trans_le ?_
    exact Finset.single_le_sum
      (f := fun a ↦ ∑ b ∈ Finset.univ.filter (p₁ · = u), edgeCurrent μ q a b)
      (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ edgeCurrent_nonneg μ hq fun h ↦ by
        subst h
        exact huv ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp ha).2)) hy
  rw [coarseGrainedEntropyProduction_def, coarseGrainedEntropyProduction_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hterm : ∀ γ δ : N,
      fluxEntropyTerm (coarseGrainedCurrent μ q (p₂ ∘ p₁) γ δ)
        (coarseGrainedCurrent μ q (p₂ ∘ p₁) δ γ) ≤
      ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ β ∈ Finset.univ.filter (p₂ · = δ),
        fluxEntropyTerm (coarseGrainedCurrent μ q p₁ α β) (coarseGrainedCurrent μ q p₁ β α) := by
    intro γ δ
    by_cases hγδ : γ = δ
    · subst hγδ
      simp only [fluxEntropyTerm_self]
      refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ ?_
      by_cases hαβ : α = β
      · subst hαβ; simp
      · exact fluxEntropyTerm_nonneg (coarseGrainedCurrent_nonneg μ hq p₁ hαβ)
          (coarseGrainedCurrent_nonneg μ hq p₁ (Ne.symm hαβ))
    · rw [coarseGrainedCurrent_comp μ q p₁ p₂ γ δ, coarseGrainedCurrent_comp μ q p₁ p₂ δ γ]
      have hswap_rhs :
          (∑ α ∈ Finset.univ.filter (p₂ · = δ), ∑ β ∈ Finset.univ.filter (p₂ · = γ),
            coarseGrainedCurrent μ q p₁ α β) =
          ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ β ∈ Finset.univ.filter (p₂ · = δ),
            coarseGrainedCurrent μ q p₁ β α := Finset.sum_comm
      rw [hswap_rhs]
      let t : Finset (M × M) :=
        Finset.univ.filter (p₂ · = γ) ×ˢ Finset.univ.filter (p₂ · = δ)
      have hsub := fluxEntropyTerm_sum_le t
        (fun e ↦ coarseGrainedCurrent μ q p₁ e.1 e.2)
        (fun e ↦ coarseGrainedCurrent μ q p₁ e.2 e.1) fun ⟨α, β⟩ he ↦ by
          have hα : p₂ α = γ := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
          have hβ : p₂ β = δ := (Finset.mem_filter.mp (Finset.mem_product.mp he).2).2
          have hne : α ≠ β := fun h ↦ hγδ (hα.symm.trans (h ▸ hβ))
          exact hbij₁ hne
      simpa only [t, Finset.sum_product] using hsub
  calc ∑ γ : N, ∑ δ : N,
        fluxEntropyTerm (coarseGrainedCurrent μ q (p₂ ∘ p₁) γ δ)
          (coarseGrainedCurrent μ q (p₂ ∘ p₁) δ γ)
      ≤ ∑ γ : N, ∑ δ : N,
          ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ β ∈ Finset.univ.filter (p₂ · = δ),
            fluxEntropyTerm (coarseGrainedCurrent μ q p₁ α β) (coarseGrainedCurrent μ q p₁ β α) :=
        Finset.sum_le_sum fun γ _ ↦ Finset.sum_le_sum fun δ _ ↦ hterm γ δ
    _ = ∑ α : M, ∑ β : M,
          fluxEntropyTerm (coarseGrainedCurrent μ q p₁ α β) (coarseGrainedCurrent μ q p₁ β α) := by
        have hswap_in : ∀ γ : N,
            (∑ δ : N, ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ β ∈ Finset.univ.filter (p₂ · = δ),
              fluxEntropyTerm (coarseGrainedCurrent μ q p₁ α β)
                (coarseGrainedCurrent μ q p₁ β α)) =
            ∑ α ∈ Finset.univ.filter (p₂ · = γ), ∑ δ : N, ∑ β ∈ Finset.univ.filter (p₂ · = δ),
              fluxEntropyTerm (coarseGrainedCurrent μ q p₁ α β)
                (coarseGrainedCurrent μ q p₁ β α) := fun γ ↦ Finset.sum_comm
        simp_rw [hswap_in, sum_univ_fiber_eq p₂]

end CoarseGraining

/-! ### 4. Schnakenberg cycle affinities and Kolmogorov's cycle criterion -/

section CycleAffinity

variable {S : Type*}

/-- Directed edge sequence `[(c₀, c₁), (c₁, c₂), …, (c_{m-1}, c₀)]` of a finite cycle
represented as a vertex list `c : List S`. -/
def cycleEdges (c : List S) : List (S × S) :=
  match c with
  | [] => []
  | a :: rest => (a :: rest).zip (rest ++ [a])

/-- Definitional expansion of `InformationTheory.cycleEdges`. -/
theorem cycleEdges_def (c : List S) :
    cycleEdges c =
      match c with | [] => [] | a :: rest => (a :: rest).zip (rest ++ [a]) := by
  rfl

/-- The empty vertex list has empty cycle edge list. -/
@[simp, grind =] theorem cycleEdges_nil : cycleEdges ([] : List S) = [] := by rfl

/-- A singleton vertex list `[a]` has the single self-loop `(a, a)`. -/
@[simp, grind =] theorem cycleEdges_singleton (a : S) : cycleEdges [a] = [(a, a)] := by rfl

/-- Length of `cycleEdges c` equals `c.length`. -/
theorem cycleEdges_length (c : List S) : (cycleEdges c).length = c.length := by
  cases c with
  | nil => rfl
  | cons a rest => simp [cycleEdges_def]

/-- Schnakenberg cycle affinity of a closed vertex cycle $c = [n_1, \dots, n_M]$ for rate
kernel $q$:
$$A(q; c) = \log \frac{\prod_{e \in \mathrm{cycleEdges}(c)} q(e_1, e_2)}
  {\prod_{e \in \mathrm{cycleEdges}(c)} q(e_2, e_1)}.$$ -/
def cycleAffinity (q : S → S → ℝ) (c : List S) : ℝ :=
  Real.log (((cycleEdges c).map (fun e ↦ q e.1 e.2)).prod /
    ((cycleEdges c).map (fun e ↦ q e.2 e.1)).prod)

/-- Definitional expansion of `InformationTheory.cycleAffinity`. -/
theorem cycleAffinity_def (q : S → S → ℝ) (c : List S) :
    cycleAffinity q c =
      Real.log (((cycleEdges c).map (fun e ↦ q e.1 e.2)).prod /
        ((cycleEdges c).map (fun e ↦ q e.2 e.1)).prod) := by
  rfl

/-- Cycle affinity of the empty cycle vanishes. -/
@[simp, grind =] theorem cycleAffinity_nil (q : S → S → ℝ) :
    cycleAffinity q [] = 0 := by
  simp [cycleAffinity_def]

/-- Cycle affinity of a singleton self-loop vanishes. -/
@[simp, grind =] theorem cycleAffinity_singleton (q : S → S → ℝ) (a : S) :
    cycleAffinity q [a] = 0 := by
  rw [cycleAffinity_def, cycleEdges_singleton]
  by_cases h : q a a = 0 <;> simp [h]

private lemma list_prod_pos {l : List ℝ} (hl : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact mul_pos (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))

private lemma list_sum_log_eq_log_prod {l : List ℝ} (hl : ∀ x ∈ l, 0 < x) :
    (l.map Real.log).sum = Real.log l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have ha : a ≠ 0 := (hl a (by simp)).ne'
    have ht : t.prod ≠ 0 := (list_prod_pos fun x hx ↦ hl x (by simp [hx])).ne'
    rw [Real.log_mul ha ht, ih fun x hx ↦ hl x (by simp [hx])]

private lemma list_log_sub_log_eq_sum_log_div {S : Type*} (q : S → S → ℝ) (l : List (S × S))
    (hpos : ∀ e ∈ l, 0 < q e.1 e.2 ∧ 0 < q e.2 e.1) :
    (l.map (fun e ↦ Real.log (q e.1 e.2))).sum - (l.map (fun e ↦ Real.log (q e.2 e.1))).sum =
      (l.map fun e ↦ Real.log (q e.1 e.2 / q e.2 e.1)).sum := by
  induction l with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons]
    have he := hpos e (by simp)
    rw [Real.log_div he.1.ne' he.2.ne', ← ih fun e' he' ↦ hpos e' (by simp [he'])]
    ring

private lemma list_prod_mul {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun e ↦ f e * g e).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons e t ih => simp only [List.map_cons, List.prod_cons, ih]; ring

/-- Additive log-ratio decomposition of `cycleAffinity` along cycles with strictly positive
forward and backward transition rates. -/
theorem cycleAffinity_eq_sum_log (q : S → S → ℝ) (c : List S)
    (hpos : ∀ e ∈ cycleEdges c, 0 < q e.1 e.2 ∧ 0 < q e.2 e.1) :
    cycleAffinity q c = ((cycleEdges c).map fun e ↦ Real.log (q e.1 e.2 / q e.2 e.1)).sum := by
  rw [cycleAffinity_def]
  have hnum : 0 < ((cycleEdges c).map (fun e ↦ q e.1 e.2)).prod :=
    list_prod_pos fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hpos e he).1
  have hden : 0 < ((cycleEdges c).map (fun e ↦ q e.2 e.1)).prod :=
    list_prod_pos fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hpos e he).2
  rw [Real.log_div hnum.ne' hden.ne',
    ← list_sum_log_eq_log_prod (l := (cycleEdges c).map (fun e ↦ q e.1 e.2)) (fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hpos e he).1),
    ← list_sum_log_eq_log_prod (l := (cycleEdges c).map (fun e ↦ q e.2 e.1)) (fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hpos e he).2)]
  simpa [List.map_map, Function.comp_def] using
    list_log_sub_log_eq_sum_log_div q (cycleEdges c) hpos

/-- **Cycle vanishing under detailed balance**: if $q$ is $\mu$-reversible and all states along
$c$ carry positive $\mu$-mass with positive cycle edge rates, then $A(q; c) = 0$. -/
theorem _root_.ProbabilityTheory.IsJumpReversible.cycleAffinity_eq_zero [MeasurableSpace S]
    {μ : Measure S} {q : S → S → ℝ} (hrev : IsJumpReversible μ q) (c : List S)
    (hμ : ∀ x ∈ c, 0 < μ.real {x})
    (hpos : ∀ e ∈ cycleEdges c, 0 < q e.1 e.2 ∧ 0 < q e.2 e.1) :
    cycleAffinity q c = 0 := by
  rw [cycleAffinity_def]
  have heq : ∀ e ∈ cycleEdges c, μ.real {e.1} * q e.1 e.2 = μ.real {e.2} * q e.2 e.1 := by
    intro ⟨u, v⟩ _
    by_cases huv : u = v
    · subst huv; rfl
    · exact hrev huv
  have hmem : ∀ e ∈ cycleEdges c, e.1 ∈ c ∧ e.2 ∈ c := by
    intro e he
    cases c with
    | nil => simp at he
    | cons a rest =>
      rw [cycleEdges_def] at he
      have := List.of_mem_zip he
      exact ⟨this.1, by
        rcases List.mem_append.mp this.2 with h | h
        · exact List.mem_cons_of_mem a h
        · simp only [List.mem_singleton] at h; rw [h]; simp⟩
  have hprod_eq :
      ((cycleEdges c).map (fun e ↦ μ.real {e.1} * q e.1 e.2)).prod =
        ((cycleEdges c).map (fun e ↦ μ.real {e.2} * q e.2 e.1)).prod := by
    congr 1
    exact List.map_congr_left fun e he ↦ heq e he
  have hsplit₁ :
      ((cycleEdges c).map (fun e ↦ μ.real {e.1} * q e.1 e.2)).prod =
        ((cycleEdges c).map (fun e ↦ μ.real {e.1})).prod *
          ((cycleEdges c).map (fun e ↦ q e.1 e.2)).prod :=
    list_prod_mul (cycleEdges c) (fun e ↦ μ.real {e.1}) (fun e ↦ q e.1 e.2)
  have hsplit₂ :
      ((cycleEdges c).map (fun e ↦ μ.real {e.2} * q e.2 e.1)).prod =
        ((cycleEdges c).map (fun e ↦ μ.real {e.2})).prod *
          ((cycleEdges c).map (fun e ↦ q e.2 e.1)).prod :=
    list_prod_mul (cycleEdges c) (fun e ↦ μ.real {e.2}) (fun e ↦ q e.2 e.1)
  have hμ_perm :
      ((cycleEdges c).map (fun e ↦ μ.real {e.1})).prod =
        ((cycleEdges c).map (fun e ↦ μ.real {e.2})).prod := by
    cases c with
    | nil => simp
    | cons a rest =>
      rw [cycleEdges_def]
      have hlen1 : (a :: rest).length = (rest ++ [a]).length := by simp
      have h1 : ((a :: rest).zip (rest ++ [a])).map Prod.fst = a :: rest :=
        List.map_fst_zip (le_of_eq hlen1)
      have h2 : ((a :: rest).zip (rest ++ [a])).map Prod.snd = rest ++ [a] :=
        List.map_snd_zip (le_of_eq hlen1.symm)
      have hm1 : (((a :: rest).zip (rest ++ [a])).map (fun e ↦ μ.real {e.1})) =
          (a :: rest).map (fun x ↦ μ.real {x}) := by
        simpa [List.map_map, Function.comp_def] using
          congrArg (List.map fun x ↦ μ.real {x}) h1
      have hm2 : (((a :: rest).zip (rest ++ [a])).map (fun e ↦ μ.real {e.2})) =
          (rest ++ [a]).map (fun x ↦ μ.real {x}) := by
        simpa [List.map_map, Function.comp_def] using
          congrArg (List.map fun x ↦ μ.real {x}) h2
      rw [hm1, hm2]
      simp [mul_comm]
  have hμ_pos : 0 < ((cycleEdges c).map (fun e ↦ μ.real {e.1})).prod :=
    list_prod_pos fun r hr ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact hμ e.1 (hmem e he).1
  rw [hsplit₁, hsplit₂, hμ_perm] at hprod_eq
  rw [← hμ_perm] at hprod_eq
  have hq_eq : ((cycleEdges c).map (fun e ↦ q e.1 e.2)).prod =
      ((cycleEdges c).map (fun e ↦ q e.2 e.1)).prod :=
    mul_left_cancel₀ hμ_pos.ne' hprod_eq
  have hden_pos : 0 < ((cycleEdges c).map (fun e ↦ q e.2 e.1)).prod :=
    list_prod_pos fun r hr ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact (hpos e he).2
  rw [hq_eq, div_self hden_pos.ne', Real.log_one]

section KolmogorovCriterion

private inductive PosPath (q : S → S → ℝ) : S → S → Type _
  | nil (x : S) : PosPath q x x
  | cons {x y z : S} (hne : x ≠ y) (hpos : 0 < q x y) (rest : PosPath q y z) : PosPath q x z

private def PosPath.nodes {q : S → S → ℝ} : ∀ {x y : S}, PosPath q x y → List S
  | _, _, .nil _ => []
  | x, _, .cons _ _ rest => x :: rest.nodes

private def PosPath.edges {q : S → S → ℝ} : ∀ {x y : S}, PosPath q x y → List (S × S)
  | _, _, .nil _ => []
  | x, _, .cons (y := w) _ _ rest => (x, w) :: rest.edges

private def PosPath.weight (q : S → S → ℝ) : ∀ {x y : S}, PosPath q x y → ℝ
  | _, _, .nil _ => 1
  | x, _, .cons (y := w) _ _ rest => (q x w / q w x) * weight q rest

private def PosPath.append {q : S → S → ℝ} :
    ∀ {x y z : S}, PosPath q x y → PosPath q y z → PosPath q x z
  | _, _, _, .nil _, p₂ => p₂
  | _, _, _, .cons hne hpos rest, p₂ => .cons hne hpos (rest.append p₂)

private def PosPath.reverse {q : S → S → ℝ}
    (hsym : ∀ ⦃u v : S⦄, u ≠ v → (0 < q u v ↔ 0 < q v u)) :
    ∀ {x y : S}, PosPath q x y → PosPath q y x
  | x, _, .nil _ => .nil x
  | x, _, .cons hne hpos rest =>
    (reverse hsym rest).append (.cons (Ne.symm hne) ((hsym hne).mp hpos) (.nil x))

private lemma PosPath.weight_pos {q : S → S → ℝ}
    (hsym : ∀ ⦃u v : S⦄, u ≠ v → (0 < q u v ↔ 0 < q v u)) :
    ∀ {x y : S} (p : PosPath q x y), 0 < p.weight q
  | _, _, .nil _ => one_pos
  | _, _, .cons hne hpos rest =>
    mul_pos (div_pos hpos ((hsym hne).mp hpos)) (weight_pos hsym rest)

private lemma PosPath.weight_append {q : S → S → ℝ} :
    ∀ {x y z : S} (p₁ : PosPath q x y) (p₂ : PosPath q y z),
      (p₁.append p₂).weight q = p₁.weight q * p₂.weight q
  | _, _, _, .nil _, p₂ => by simp [PosPath.append, PosPath.weight]
  | _, _, _, .cons hne hpos rest, p₂ => by
    simp [PosPath.append, PosPath.weight, weight_append rest p₂, mul_assoc]

private lemma PosPath.weight_reverse {q : S → S → ℝ}
    (hsym : ∀ ⦃u v : S⦄, u ≠ v → (0 < q u v ↔ 0 < q v u)) :
    ∀ {x y : S} (p : PosPath q x y), (p.reverse hsym).weight q = (p.weight q)⁻¹
  | _, _, .nil _ => by simp [PosPath.reverse, PosPath.weight]
  | x, _, .cons (y := w) hne hpos rest => by
    simp only [PosPath.reverse, PosPath.weight, PosPath.weight_append,
      weight_reverse hsym rest, mul_one]
    rw [mul_inv, mul_comm, inv_div]

private lemma PosPath.zip_nodes_tail {q : S → S → ℝ} :
    ∀ {x y : S} (p : PosPath q x y),
      p.nodes.zip (p.nodes ++ [y]).tail = p.edges
  | _, _, .nil _ => rfl
  | x, z, .cons (y := w) _ _ rest => by
    cases rest with
    | nil => simp [PosPath.nodes, PosPath.edges]
    | cons hne' hpos' rest' =>
      have ih := zip_nodes_tail (.cons hne' hpos' rest')
      simpa [PosPath.nodes, PosPath.edges] using ih

private lemma PosPath.cycleEdges_nodes {q : S → S → ℝ} {x : S} (p : PosPath q x x) :
    cycleEdges p.nodes = p.edges := by
  cases p with
  | nil => rfl
  | cons hne hpos rest =>
    simpa [cycleEdges_def, PosPath.nodes] using zip_nodes_tail (.cons hne hpos rest)

private lemma PosPath.edges_valid {q : S → S → ℝ}
    (hsym : ∀ ⦃u v : S⦄, u ≠ v → (0 < q u v ↔ 0 < q v u)) :
    ∀ {x y : S} (p : PosPath q x y) (e : S × S), e ∈ p.edges →
      e.1 ≠ e.2 ∧ 0 < q e.1 e.2 ∧ 0 < q e.2 e.1
  | _, _, .nil _, _, he => by simp [PosPath.edges] at he
  | _, _, .cons hne hpos rest, e, he => by
    simp only [PosPath.edges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨hne, hpos, (hsym hne).mp hpos⟩
    · exact edges_valid hsym rest e he'

private lemma PosPath.prod_edges_div_eq_weight {q : S → S → ℝ}
    (hsym : ∀ ⦃u v : S⦄, u ≠ v → (0 < q u v ↔ 0 < q v u)) :
    ∀ {x y : S} (p : PosPath q x y),
      (p.edges.map (fun e ↦ q e.1 e.2)).prod / (p.edges.map (fun e ↦ q e.2 e.1)).prod =
        p.weight q
  | _, _, .nil _ => by simp [PosPath.edges, PosPath.weight]
  | x, _, .cons (y := w) hne hpos rest => by
    simp only [PosPath.edges, List.map_cons, List.prod_cons, PosPath.weight,
      ← prod_edges_div_eq_weight hsym rest]
    ring

private lemma nonempty_posPath_of_reflTransGen {q : S → S → ℝ} {x y : S}
    (h : Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) x y) :
    Nonempty (PosPath q x y) := by
  induction h with
  | refl => exact ⟨.nil x⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨p⟩
    exact ⟨p.append (.cons hbc.1 hbc.2 (.nil c))⟩

/-- **Kolmogorov cycle criterion** (Schnakenberg equilibrium criterion): on a nonempty finite
connected bidirectional state space where every simple/closed cycle has zero cycle affinity,
there exists a strictly positive probability measure $\mu$ satisfying detailed balance
(`IsJumpReversible μ q`). -/
theorem exists_isJumpReversible_of_cycleAffinity_eq_zero [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hsym : ∀ ⦃x y : S⦄, x ≠ y → (0 < q x y ↔ 0 < q y x))
    (hconn : ∀ x y : S, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < q u v) x y)
    (hcyc : ∀ c : List S, (∀ e ∈ cycleEdges c, e.1 ≠ e.2 ∧ 0 < q e.1 e.2 ∧ 0 < q e.2 e.1) →
      cycleAffinity q c = 0) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ (∀ x : S, 0 < μ.real {x}) ∧ IsJumpReversible μ q := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let x₀ : S := Classical.arbitrary S
  have hpath : ∀ y : S, Nonempty (PosPath q x₀ y) := fun y ↦
    nonempty_posPath_of_reflTransGen (hconn x₀ y)
  have hloop_one : ∀ {x : S} (s : PosPath q x x), s.weight q = 1 := fun s ↦ by
    have haff : cycleAffinity q s.nodes = 0 := hcyc s.nodes fun e he ↦ by
      rw [s.cycleEdges_nodes] at he
      exact PosPath.edges_valid hsym s e he
    rw [cycleAffinity_def, s.cycleEdges_nodes, s.prod_edges_div_eq_weight hsym] at haff
    exact (Real.log_eq_zero.mp haff).resolve_left (s.weight_pos hsym).ne' |>
      fun h ↦ h.resolve_right (by linarith [s.weight_pos hsym])
  have hpath_eq : ∀ {x y : S} (p₁ p₂ : PosPath q x y), p₁.weight q = p₂.weight q :=
    fun p₁ p₂ ↦ by
      have h1 : (p₁.append (p₂.reverse hsym)).weight q = 1 := hloop_one _
      rw [PosPath.weight_append, PosPath.weight_reverse] at h1
      have hw₂ := (p₂.weight_pos hsym).ne'
      calc p₁.weight q = p₁.weight q * (p₂.weight q)⁻¹ * p₂.weight q := by
            field_simp [hw₂]
        _ = 1 * p₂.weight q := by rw [h1]
        _ = p₂.weight q := one_mul _
  let W : S → ℝ := fun y ↦ (Classical.choice (hpath y)).weight q
  have hW_pos : ∀ y : S, 0 < W y := fun y ↦ (Classical.choice (hpath y)).weight_pos hsym
  let Z : ℝ := ∑ y : S, W y
  have hZ_pos : 0 < Z := lt_of_lt_of_le (hW_pos x₀)
    (Finset.single_le_sum (fun y _ ↦ (hW_pos y).le) (Finset.mem_univ x₀))
  let μ : Measure S := Measure.sum (fun y : S ↦ ENNReal.ofReal (W y / Z) • Measure.dirac y)
  have hμ_single : ∀ x : S, μ {x} = ENNReal.ofReal (W x / Z) := fun x ↦ by
    rw [show μ {x} = (Measure.sum fun y : S ↦ ENNReal.ofReal (W y / Z) • Measure.dirac y) {x}
        from rfl,
      Measure.sum_apply _ (measurableSet_singleton x)]
    have hdirac : ∀ y : S, (ENNReal.ofReal (W y / Z) • Measure.dirac y) {x} =
        if y = x then ENNReal.ofReal (W x / Z) else 0 := fun y ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    simp_rw [hdirac]
    rw [tsum_eq_single x]
    · simp
    · intro y hy; simp [hy]
  have hμ_real : ∀ x : S, μ.real {x} = W x / Z := fun x ↦ by
    rw [Measure.real_def, hμ_single x, ENNReal.toReal_ofReal (div_nonneg (hW_pos x).le hZ_pos.le)]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [show μ univ = (Measure.sum fun y : S ↦ ENNReal.ofReal (W y / Z) • Measure.dirac y) univ
        from rfl,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hsum_nn : ∀ y ∈ (Finset.univ : Finset S), 0 ≤ W y / Z :=
      fun y _ ↦ div_nonneg (hW_pos y).le hZ_pos.le
    rw [← ENNReal.ofReal_sum_of_nonneg hsum_nn, ← Finset.sum_div, div_self hZ_pos.ne',
      ENNReal.ofReal_one]
  refine ⟨μ, hprob, fun x ↦ by rw [hμ_real]; exact div_pos (hW_pos x) hZ_pos, fun x y hxy ↦ ?_⟩
  rw [hμ_real x, hμ_real y]
  rcases (hq hxy).eq_or_lt with hq0 | hqpos
  · have hq0' : q y x = 0 := by
      rcases (hq (Ne.symm hxy)).eq_or_lt with h0 | hpos'
      · exact h0.symm
      · exfalso; have := (hsym hxy).mpr hpos'; linarith
    simp [← hq0, hq0']
  · have hqpos' : 0 < q y x := (hsym hxy).mp hqpos
    have hxy_w : W y = W x * (q x y / q y x) := by
      have hp : ((Classical.choice (hpath x)).append (.cons hxy hqpos (.nil y))).weight q = W y :=
        hpath_eq _ (Classical.choice (hpath y))
      simpa [W, PosPath.weight_append, PosPath.weight] using hp.symm
    rw [hxy_w]
    field_simp [hZ_pos.ne', hqpos'.ne']

end KolmogorovCriterion

end CycleAffinity

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private def finThreeCycleKernel (x y : Fin 3) : ℝ :=
  if y = x + 1 then 2 else if x = y + 1 then 1 else 0

private lemma finThreeCycleKernel_hasNonnegOffDiag : HasNonnegOffDiag finThreeCycleKernel := by
  intro x y _
  dsimp only [finThreeCycleKernel]
  split_ifs <;> norm_num

private lemma finThreeUniform_apply (x : Fin 3) :
    ((1 / 3 : ENNReal) • (Measure.dirac (0 : Fin 3) + Measure.dirac 1 + Measure.dirac 2)).real {x} =
      1 / 3 := by
  fin_cases x <;>
    simp [Measure.real_def, smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- **Positive witness for nonzero entropy production, cycle affinity, and strict coarse-graining
drop**: on a biased 3-state ring with uniform invariant measure $\mu$, $\dot{S}_i(\mu, q) = \log 2
> 0$ and cycle affinity $A(q; [0, 1, 2]) = \log 8 > 0$, while merging states $\{0, 1\}$ into one
mesostate yields $\dot{S}_1(p) = 0 < \dot{S}_i(\mu, q)$. -/
theorem exists_fin_three_markovEntropyProduction_pos :
    ∃ (μ : Measure (Fin 3)) (q : Fin 3 → Fin 3 → ℝ) (p : Fin 3 → Fin 2),
      IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ IsJumpInvariant μ q ∧
        0 < cycleAffinity q [0, 1, 2] ∧ 0 < markovEntropyProduction μ q ∧
        coarseGrainedEntropyProduction μ q p < markovEntropyProduction μ q := by
  let μ : Measure (Fin 3) :=
    (1 / 3 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
  let p : Fin 3 → Fin 2 := fun x ↦ if x = 2 then 1 else 0
  have hμ : ∀ x : Fin 3, μ.real {x} = 1 / 3 := finThreeUniform_apply
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 = 3 by norm_num, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hinv : IsJumpInvariant μ finThreeCycleKernel := by
    rw [isJumpInvariant_iff_sum]
    intro g
    simp only [Fin.sum_univ_three, hμ, jumpGenerator_apply, finThreeCycleKernel]
    norm_num
    ring
  have haff : 0 < cycleAffinity finThreeCycleKernel [0, 1, 2] := by
    rw [cycleAffinity_def, cycleEdges_def]
    norm_num [finThreeCycleKernel]
    exact Real.log_pos (by norm_num)
  have hep_eq : markovEntropyProduction μ finThreeCycleKernel = Real.log 2 := by
    rw [markovEntropyProduction_def]
    simp only [Fin.sum_univ_three, fluxEntropyTerm_apply, edgeCurrent_apply, hμ,
      finThreeCycleKernel]
    norm_num
    rw [one_div, Real.log_inv]
    ring
  have hcg_eq : coarseGrainedEntropyProduction μ finThreeCycleKernel p = 0 := by
    rw [coarseGrainedEntropyProduction_def]
    have hj01 : coarseGrainedCurrent μ finThreeCycleKernel p 0 1 = 1 := by
      rw [coarseGrainedCurrent_def]
      simp only [Finset.sum_filter, Fin.sum_univ_three, p, edgeCurrent_apply, hμ,
        finThreeCycleKernel]
      norm_num
    have hj10 : coarseGrainedCurrent μ finThreeCycleKernel p 1 0 = 1 := by
      rw [coarseGrainedCurrent_def]
      simp only [Finset.sum_filter, Fin.sum_univ_three, p, edgeCurrent_apply, hμ,
        finThreeCycleKernel]
      norm_num
    simp [Fin.sum_univ_two, hj01, hj10]
  refine ⟨μ, finThreeCycleKernel, p, hprob, finThreeCycleKernel_hasNonnegOffDiag, hinv, haff,
    by rw [hep_eq]; exact Real.log_pos one_lt_two,
    by rw [hcg_eq, hep_eq]; exact Real.log_pos one_lt_two⟩

/-- **Sharpness counterexample for bidirectional support**: an irreversible one-way jump on
`Fin 2` out of `Measure.dirac 0` fails detailed balance (`IsJumpReversible`) yet yields
`markovEntropyProduction μ q = 0` under the totalized convention `Real.log (x / 0) = 0`, showing
that `IsBidirectionalFlux` cannot be dropped from
`markovEntropyProduction_eq_zero_iff_isJumpReversible`. -/
theorem exists_fin_two_not_reversible_markovEntropyProduction_zero :
    ∃ (μ : Measure (Fin 2)) (q : Fin 2 → Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ ¬ IsJumpReversible μ q ∧
        markovEntropyProduction μ q = 0 := by
  let q : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = 0 ∧ y = 1 then 1 else 0
  refine ⟨Measure.dirac 0, q, inferInstance,
    fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num,
    fun hrev ↦ ?_, ?_⟩
  · have h := hrev (by decide : (0 : Fin 2) ≠ 1)
    simp [q, Measure.real_def] at h
  · rw [markovEntropyProduction_def]
    simp [Fin.sum_univ_two, q, Measure.real_def]

end Witnesses

end InformationTheory

end
