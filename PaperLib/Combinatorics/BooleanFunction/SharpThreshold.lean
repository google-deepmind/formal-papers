module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import PaperLib.Combinatorics.BooleanFunction.FriedgutJunta
import PaperLib.Combinatorics.BooleanFunction.GlobalHypercontractivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp Thresholds, Small-Witness Boosters, and $p$-Biased Junta Approximation

Sharp-threshold theory for monotone set families $\mathcal{F} \subseteq \mathcal{P}(X)$ on a
finite ground type $X$: proved under standard Lean axioms, Mean Value Theorem bridges via Russo's
formula relating additive
and multiplicative threshold windows to total influence, (under standard Lean axioms) base-case
witnesses and
hypothesis-sharpness counterexamples, the canonical Friedgut–Bourgain sharp-threshold witness
theorem, and Friedgut's $p$-biased junta theorem with its monotone-junta and threshold-width
corollaries.

## Main declarations

- `BooleanFunction.exists_pBiasedTotalInf_eq_slope`,
  `BooleanFunction.exists_mul_pBiasedTotalInf_eq_log_slope`
- `BooleanFunction.friedgut_bourgain_principalUpper`,
  `BooleanFunction.friedgut_junta_principalUpper`, `BooleanFunction.friedgut_bourgain_dictator`,
  `BooleanFunction.friedgut_junta_dictator`, `BooleanFunction.friedgut_bourgain_hittingFamily`,
  `BooleanFunction.friedgut_junta_hittingFamily`,
  `BooleanFunction.friedgut_bourgain_cliqueFamily_of_card_eq`,
  `BooleanFunction.friedgut_junta_cliqueFamily_of_card_eq`
- `BooleanFunction.friedgut_bourgain_influence_bound_necessary`,
  `BooleanFunction.friedgut_bourgain_monotonicity_necessary`,
  `BooleanFunction.friedgut_junta_unweighted_influence_necessary`, `BooleanFunction.parityFamily`,
  `BooleanFunction.pBiasedTotalInf_parityFamily`,
  `BooleanFunction.friedgut_pBiased_junta_influence_bound_necessary`
- `BooleanFunction.friedgut_bourgain_sharp_threshold`, `BooleanFunction.friedgut_pBiased_junta`,
  `BooleanFunction.friedgut_pBiased_junta_monotone`,
  `BooleanFunction.friedgut_bourgain_at_criticalProb`,
  `BooleanFunction.friedgut_coarse_ratio_exists_witness`,
  `BooleanFunction.friedgut_sharp_threshold_ratio_bound`,
  `BooleanFunction.friedgut_coarse_width_exists_monotone_junta`
-/

public section
noncomputable section

namespace BooleanFunction

/-! ### standard Lean axioms Mean Value Theorem Bridges via Russo's Formula -/

section RussoMVTBridges

variable {X : Type*} [Fintype X]

/-- **Mean Value Theorem bridge via Russo's formula (additive window)**: for a nontrivial upper
set $\mathcal{F}$ and $0 < \alpha_1 < \alpha_2 < 1$, there exists
$p \in (p_{\alpha_1}(\mathcal{F}), p_{\alpha_2}(\mathcal{F})) \subseteq (0, 1)$ with
$\alpha_1 < \mu_p(\mathcal{F}) < \alpha_2$ and
$I_p(\mathcal{F}) = (\alpha_2 - \alpha_1) / (p_{\alpha_2}(\mathcal{F}) -
p_{\alpha_1}(\mathcal{F}))$. -/
theorem exists_pBiasedTotalInf_eq_slope {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hα₂ : α₂ < 1) :
    ∃ p ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ α₁ < pBiasedMeasure p ℱ ∧ pBiasedMeasure p ℱ < α₂ ∧
      pBiasedTotalInf p ℱ = (α₂ - α₁) / (thresholdProb α₂ ℱ - thresholdProb α₁ ℱ) := by
  have h₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα₁, hα.trans hα₂⟩
  have h₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα₁.trans hα, hα₂⟩
  have hp₁ := thresholdProb_mem_Ioo hℱ h₁
  have hp₂ := thresholdProb_mem_Ioo hℱ h₂
  have hp12 : thresholdProb α₁ ℱ < thresholdProb α₂ ℱ := thresholdProb_strictMono_alpha hℱ h₁ h₂ hα
  obtain ⟨p, hpIoo, hDeriv⟩ := exists_deriv_eq_slope (fun t ↦ pBiasedMeasure t ℱ) hp12
    (continuous_pBiasedMeasure ℱ).continuousOn
    fun t _ ↦ (hasDerivAt_pBiasedMeasure hℱ.isUpperSet t).differentiableAt.differentiableWithinAt
  have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₁.1.trans hpIoo.1, hpIoo.2.trans hp₂.2⟩
  have hμ₁ : α₁ < pBiasedMeasure p ℱ := by
    rw [← pBiasedMeasure_thresholdProb hℱ h₁]
    exact strictMonoOn_pBiasedMeasure hℱ ⟨hp₁.1.le, hp₁.2.le⟩ ⟨hp01.1.le, hp01.2.le⟩ hpIoo.1
  have hμ₂ : pBiasedMeasure p ℱ < α₂ := by
    rw [← pBiasedMeasure_thresholdProb hℱ h₂]
    exact strictMonoOn_pBiasedMeasure hℱ ⟨hp01.1.le, hp01.2.le⟩ ⟨hp₂.1.le, hp₂.2.le⟩ hpIoo.2
  rw [(hasDerivAt_pBiasedMeasure hℱ.isUpperSet p).deriv,
    pBiasedMeasure_thresholdProb hℱ h₁, pBiasedMeasure_thresholdProb hℱ h₂] at hDeriv
  exact ⟨p, hpIoo, hp01, hμ₁, hμ₂, hDeriv⟩

/-- **Mean Value Theorem bridge via Russo's formula (multiplicative window)**: for a nontrivial
upper set $\mathcal{F}$ and $0 < \alpha_1 < \alpha_2 < 1$, there exists
$p \in (p_{\alpha_1}(\mathcal{F}), p_{\alpha_2}(\mathcal{F})) \subseteq (0, 1)$ with
$\alpha_1 < \mu_p(\mathcal{F}) < \alpha_2$ and
$p \cdot I_p(\mathcal{F}) = (\alpha_2 - \alpha_1) /
\log(p_{\alpha_2}(\mathcal{F}) / p_{\alpha_1}(\mathcal{F}))$. -/
theorem exists_mul_pBiasedTotalInf_eq_log_slope {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hα₂ : α₂ < 1) :
    ∃ p ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ α₁ < pBiasedMeasure p ℱ ∧ pBiasedMeasure p ℱ < α₂ ∧
      p * pBiasedTotalInf p ℱ =
        (α₂ - α₁) / Real.log (thresholdProb α₂ ℱ / thresholdProb α₁ ℱ) := by
  have h₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα₁, hα.trans hα₂⟩
  have h₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα₁.trans hα, hα₂⟩
  have hp₁ := thresholdProb_mem_Ioo hℱ h₁
  have hp₂ := thresholdProb_mem_Ioo hℱ h₂
  have hp12 : thresholdProb α₁ ℱ < thresholdProb α₂ ℱ := thresholdProb_strictMono_alpha hℱ h₁ h₂ hα
  have hlog : Real.log (thresholdProb α₁ ℱ) < Real.log (thresholdProb α₂ ℱ) :=
    Real.log_lt_log hp₁.1 hp12
  have hDerivAt : ∀ t : ℝ, HasDerivAt (fun s ↦ pBiasedMeasure (Real.exp s) ℱ)
      (pBiasedTotalInf (Real.exp t) ℱ * Real.exp t) t := fun t ↦
    (hasDerivAt_pBiasedMeasure hℱ.isUpperSet (Real.exp t)).comp t (Real.hasDerivAt_exp t)
  obtain ⟨t, htIoo, hDeriv⟩ := exists_deriv_eq_slope (fun s ↦ pBiasedMeasure (Real.exp s) ℱ) hlog
    ((continuous_pBiasedMeasure ℱ).comp Real.continuous_exp).continuousOn
    fun s _ ↦ (hDerivAt s).differentiableAt.differentiableWithinAt
  have hpIoo : Real.exp t ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ) :=
    ⟨by simpa [Real.exp_log hp₁.1] using Real.exp_lt_exp.mpr htIoo.1,
     by simpa [Real.exp_log hp₂.1] using Real.exp_lt_exp.mpr htIoo.2⟩
  have hp01 : Real.exp t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₁.1.trans hpIoo.1, hpIoo.2.trans hp₂.2⟩
  have hμ₁ : α₁ < pBiasedMeasure (Real.exp t) ℱ := by
    rw [← pBiasedMeasure_thresholdProb hℱ h₁]
    exact strictMonoOn_pBiasedMeasure hℱ ⟨hp₁.1.le, hp₁.2.le⟩ ⟨hp01.1.le, hp01.2.le⟩ hpIoo.1
  have hμ₂ : pBiasedMeasure (Real.exp t) ℱ < α₂ := by
    rw [← pBiasedMeasure_thresholdProb hℱ h₂]
    exact strictMonoOn_pBiasedMeasure hℱ ⟨hp01.1.le, hp01.2.le⟩ ⟨hp₂.1.le, hp₂.2.le⟩ hpIoo.2
  rw [(hDerivAt t).deriv, Real.exp_log hp₁.1, Real.exp_log hp₂.1,
    pBiasedMeasure_thresholdProb hℱ h₁, pBiasedMeasure_thresholdProb hℱ h₂,
    ← Real.log_div hp₂.1.ne' hp₁.1.ne', mul_comm] at hDeriv
  exact ⟨Real.exp t, hpIoo, hp01, hμ₁, hμ₂, hDeriv⟩

end RussoMVTBridges

/-! ### Base-Case (under standard Lean axioms) Witnesses -/

section BaseCaseWitnesses

variable {X : Type*} [Fintype X]

/-- standard Lean axioms Friedgut–Bourgain witness for a nonempty principal upper set
$\mathcal{U}_S$:
conditioning on $B = S$ boosts the measure to $1$. -/
theorem friedgut_bourgain_principalUpper {S : Finset X} (hS : S.Nonempty) {p τ : ℝ}
    (hμ : pBiasedMeasure p (principalUpper S) ≤ 1 - τ) :
    ∃ B : Finset X, B.Nonempty ∧ B.card = S.card ∧
      pBiasedMeasure p (principalUpper S) + τ ≤ pBiasedCondMeasure p (principalUpper S) B := by
  refine ⟨S, hS, rfl, ?_⟩
  rw [pBiasedCondMeasure_eq_one_of_mem (isUpperSet_principalUpper S)
    (mem_principalUpper_iff.mpr subset_rfl)]
  linarith

/-- Under standard Lean axioms, exact junta witness for a principal upper set $\mathcal{U}_S$: it
is an upper-set
$S$-junta with zero approximation error. -/
theorem friedgut_junta_principalUpper (p : ℝ) (S : Finset X) :
    ∃ (J : Finset X) (𝒢 : Set (Finset X)),
      J.card = S.card ∧ IsUpperSet 𝒢 ∧ FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff (principalUpper S) 𝒢) = 0 :=
  ⟨S, principalUpper S, rfl, isUpperSet_principalUpper S, familyDependsOnlyOn_principalUpper S,
    by simp⟩

/-- standard Lean axioms Friedgut–Bourgain witness for a dictator family $\{A \mid x_0 \in
A\}$: the
singleton $B = \{x_0\}$ boosts the conditioned measure by at least $\tau$. -/
theorem friedgut_bourgain_dictator (x₀ : X) {p τ : ℝ}
    (hμ : pBiasedMeasure p (principalUpper ({x₀} : Finset X)) ≤ 1 - τ) :
    ∃ B : Finset X, B.Nonempty ∧ B.card = 1 ∧
      pBiasedMeasure p (principalUpper ({x₀} : Finset X)) + τ ≤
        pBiasedCondMeasure p (principalUpper ({x₀} : Finset X)) B := by
  simpa using friedgut_bourgain_principalUpper (Finset.singleton_nonempty x₀) hμ

/-- Under standard Lean axioms, exact junta witness for a dictator family $\{A \mid x_0 \in A\}$:
it is an exact
$1$-junta with zero symmetric-difference measure. -/
theorem friedgut_junta_dictator (p : ℝ) (x₀ : X) :
    ∃ (J : Finset X) (𝒢 : Set (Finset X)),
      J.card = 1 ∧ IsUpperSet 𝒢 ∧ FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff (principalUpper ({x₀} : Finset X)) 𝒢) = 0 := by
  simpa using friedgut_junta_principalUpper p ({x₀} : Finset X)

/-- standard Lean axioms Friedgut–Bourgain witness for a hitting family $\mathcal{H}_T$
containing $x_0$:
conditioning on the singleton $B = \{x_0\}$ boosts the measure to $1$. -/
theorem friedgut_bourgain_hittingFamily {T : Finset X} {x₀ : X} (hx₀ : x₀ ∈ T) {p τ : ℝ}
    (hμ : pBiasedMeasure p (hittingFamily T) ≤ 1 - τ) :
    ∃ B : Finset X, B.Nonempty ∧ B.card = 1 ∧
      pBiasedMeasure p (hittingFamily T) + τ ≤ pBiasedCondMeasure p (hittingFamily T) B := by
  refine ⟨{x₀}, Finset.singleton_nonempty x₀, Finset.card_singleton x₀, ?_⟩
  rw [pBiasedCondMeasure_eq_one_of_mem (isUpperSet_hittingFamily T)
    ⟨x₀, hx₀, Finset.mem_singleton_self x₀⟩]
  linarith

/-- Under standard Lean axioms, monotone junta witness for a hitting family $\mathcal{H}_T$:
whenever $p \in [0, 1]$,
$\varepsilon > 0$, and $I_p(\mathcal{H}_T) \le C$, $\mathcal{H}_T$ is $\varepsilon$-approximated
by an upper-set junta of size at most $\lfloor C / \varepsilon \rfloor$. -/
theorem friedgut_junta_hittingFamily {p C ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (T : Finset X) (hInf : pBiasedTotalInf p (hittingFamily T) ≤ C) :
    ∃ (J : Finset X) (𝒢 : Set (Finset X)),
      J.card ≤ Nat.floor (C / ε) ∧ IsUpperSet 𝒢 ∧ FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff (hittingFamily T) 𝒢) ≤ ε := by
  by_cases hSmall : (1 - p) ^ T.card ≤ ε
  · refine ⟨∅, Set.univ, Nat.zero_le _, isUpperSet_univ, familyDependsOnlyOn_univ ∅, ?_⟩
    rw [show symmDiff (hittingFamily T) Set.univ = (hittingFamily T)ᶜ by
        ext A; simp [Set.mem_symmDiff],
      pBiasedMeasure_compl, pBiasedMeasure_hittingFamily]
    linarith
  · push Not at hSmall
    refine ⟨T, hittingFamily T, ?_, isUpperSet_hittingFamily T,
      familyDependsOnlyOn_hittingFamily T, by simp [hε.le]⟩
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact Nat.zero_le _
    · have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      have h1pLe : 1 - p ≤ 1 := sub_le_self 1 hp.1
      have hPow : (1 - p) ^ T.card ≤ (1 - p) ^ (T.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hT.card_pos, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg h1p _) h1pLe
      have hBound : (T.card : ℝ) * ε ≤ C := by
        calc (T.card : ℝ) * ε ≤ (T.card : ℝ) * (1 - p) ^ T.card :=
              mul_le_mul_of_nonneg_left hSmall.le (Nat.cast_nonneg _)
          _ ≤ (T.card : ℝ) * (1 - p) ^ (T.card - 1) :=
              mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg _)
          _ = pBiasedTotalInf p (hittingFamily T) := (pBiasedTotalInf_hittingFamily p T).symm
          _ ≤ C := hInf
      exact Nat.le_floor ((le_div_iff₀ hε).mpr hBound)

/-- standard Lean axioms Friedgut–Bourgain witness for the spanning $r$-clique family on $|V| =
r \ge 2$:
conditioning on the $\binom{r}{2}$ edges of $K_r$ boosts the measure to $1$. -/
theorem friedgut_bourgain_cliqueFamily_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr2 : 2 ≤ r) (hr : r = Fintype.card V) {p τ : ℝ}
    (hμ : pBiasedMeasure p (cliqueFamily V r) ≤ 1 - τ) :
    ∃ B : Finset (GraphEdge V), B.Nonempty ∧ B.card = r.choose 2 ∧
      pBiasedMeasure p (cliqueFamily V r) + τ ≤ pBiasedCondMeasure p (cliqueFamily V r) B := by
  rw [cliqueFamily_eq_principalUpper_of_card_eq hr] at hμ ⊢
  have hNe : (cliqueEdges (Finset.univ : Finset V)).Nonempty := by
    rw [← Finset.card_pos, card_cliqueEdges, Finset.card_univ, ← hr]
    exact Nat.choose_pos hr2
  simpa [card_cliqueEdges, Finset.card_univ, ← hr] using friedgut_bourgain_principalUpper hNe hμ

/-- Under standard Lean axioms, exact junta witness for the spanning $r$-clique family on $|V| =
r$: it is an
upper-set junta on the $\binom{r}{2}$ edges of $K_r$ with zero error. -/
theorem friedgut_junta_cliqueFamily_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : r = Fintype.card V) (p : ℝ) :
    ∃ (J : Finset (GraphEdge V)) (𝒢 : Set (Finset (GraphEdge V))),
      J.card = r.choose 2 ∧ IsUpperSet 𝒢 ∧ FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff (cliqueFamily V r) 𝒢) = 0 := by
  rw [cliqueFamily_eq_principalUpper_of_card_eq hr]
  simpa [card_cliqueEdges, Finset.card_univ, ← hr] using
    friedgut_junta_principalUpper p (cliqueEdges (Finset.univ : Finset V))

end BaseCaseWitnesses

/-! ### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma half_rpow_inv_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    ((1 / 2 : ℝ) ^ (1 / (n : ℝ))) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _,
   Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr (Nat.cast_pos.mpr hn))⟩

private lemma half_rpow_inv_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ((1 / 2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 1 / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    one_div_mul_cancel hn0, Real.rpow_one]

private lemma one_sub_mul_log_two_div_le_half_rpow_pow (n k : ℕ) :
    1 - (k : ℝ) * Real.log 2 / (n : ℝ) ≤ ((1 / 2 : ℝ) ^ (1 / (n : ℝ))) ^ k := by
  have hPow : ((1 / 2 : ℝ) ^ (1 / (n : ℝ))) ^ k =
      Real.exp (-((k : ℝ) * Real.log 2 / (n : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  rw [hPow]
  linarith [Real.add_one_le_exp (-((k : ℝ) * Real.log 2 / (n : ℝ)))]

/-- **Influence-bound necessity for Friedgut–Bourgain**: for every $k \in \mathbb{N}$ and
$\delta > 0$, for all sufficiently large $n \ge 1$ the all-ones conjunction $\mathcal{U}_{[n]}$ at
$p_n = (1/2)^{1/n}$ has measure $1/2$, weighted total influence
$p_n \cdot I_{p_n}(\mathcal{U}_{[n]}) = n/2$, and exact conditioned measure
$\mu_{p_n}(\mathcal{U}_{[n]} \mid B) = \frac{1}{2}\,2^{|B|/n} < 1/2 + \delta$ for every
$B \subseteq [n]$ with $|B| \le k$. -/
theorem friedgut_bourgain_influence_bound_necessary (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let p : ℝ := (1 / 2 : ℝ) ^ (1 / (n : ℝ))
      0 < p ∧ p < 1 ∧
      pBiasedMeasure p (principalUpper (Finset.univ : Finset (Fin n))) = 1 / 2 ∧
      p * pBiasedTotalInf p (principalUpper (Finset.univ : Finset (Fin n))) = (n : ℝ) / 2 ∧
      ∀ B : Finset (Fin n), B.card ≤ k →
        pBiasedCondMeasure p (principalUpper (Finset.univ : Finset (Fin n))) B =
            (1 / 2 : ℝ) * (2 : ℝ) ^ ((B.card : ℝ) / (n : ℝ)) ∧
        pBiasedCondMeasure p (principalUpper (Finset.univ : Finset (Fin n))) B <
          pBiasedMeasure p (principalUpper (Finset.univ : Finset (Fin n))) + δ := by
  let N : ℕ := Nat.floor ((k : ℝ) * Real.log 2 * (1 + 2 * δ) / (2 * δ)) + 1
  refine ⟨N, Nat.succ_le_succ (Nat.zero_le _), fun n hNn ↦ ?_⟩
  have hn : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le _)).trans hNn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIoo := half_rpow_inv_mem_Ioo hn; have hPow := half_rpow_inv_pow_eq hn
  let p : ℝ := (1 / 2 : ℝ) ^ (1 / (n : ℝ))
  have hMeas : pBiasedMeasure p (principalUpper (Finset.univ : Finset (Fin n))) = 1 / 2 := by
    rw [pBiasedMeasure_principalUpper, Finset.card_univ, Fintype.card_fin]; exact hPow
  have hInf : p * pBiasedTotalInf p (principalUpper (Finset.univ : Finset (Fin n))) =
      (n : ℝ) / 2 := by
    rw [pBiasedTotalInf_principalUpper, Finset.card_univ, Fintype.card_fin]
    have hMul : p * p ^ (n - 1) = 1 / 2 := by rw [← pow_succ', Nat.sub_add_cancel hn]; exact hPow
    calc p * ((n : ℝ) * p ^ (n - 1)) = (n : ℝ) * (p * p ^ (n - 1)) := by ring
      _ = (n : ℝ) / 2 := by rw [hMul]; ring
  refine ⟨hIoo.1, hIoo.2, hMeas, hInf, fun B hBk ↦ ?_⟩
  have hCondEq : pBiasedCondMeasure p (principalUpper (Finset.univ : Finset (Fin n))) B =
      p ^ (n - B.card) := by
    rw [pBiasedCondMeasure_principalUpper, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  have hBLeN : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hExact : pBiasedCondMeasure p (principalUpper (Finset.univ : Finset (Fin n))) B =
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((B.card : ℝ) / (n : ℝ)) := by
    rw [hCondEq, ← Real.rpow_natCast p (n - B.card)]
    have hP2 : p = (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      dsimp [p]
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
    rw [hP2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_sub hBLeN]
    have hExp : -(1 / (n : ℝ)) * ((n : ℝ) - (B.card : ℝ)) = -1 + (B.card : ℝ) / (n : ℝ) := by
      field_simp [hnPos.ne']; ring
    rw [hExp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
  refine ⟨hExact, ?_⟩
  rw [hMeas, hCondEq]
  have h2δ : (0 : ℝ) < 2 * δ := by linarith
  have h12δ : (0 : ℝ) < 1 + 2 * δ := by linarith
  have hNGt : (k : ℝ) * Real.log 2 * (1 + 2 * δ) / (2 * δ) < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one ((k : ℝ) * Real.log 2 * (1 + 2 * δ) / (2 * δ))
  have hnGt : (k : ℝ) * Real.log 2 * (1 + 2 * δ) / (2 * δ) < (n : ℝ) :=
    hNGt.trans_le (Nat.cast_le.mpr hNn)
  have hFracLt : (k : ℝ) * Real.log 2 / (n : ℝ) < 2 * δ / (1 + 2 * δ) := by
    rw [div_lt_div_iff₀ hnPos h12δ]; have hMul := (div_lt_iff₀ h2δ).mp hnGt; linarith
  have hPkGt : 1 / (1 + 2 * δ) < p ^ k := by
    have hLe := one_sub_mul_log_two_div_le_half_rpow_pow n k
    have hEq : (1 : ℝ) - 2 * δ / (1 + 2 * δ) = 1 / (1 + 2 * δ) := by field_simp [h12δ.ne']; ring
    linarith
  have hPkLe : p ^ k ≤ p ^ B.card := pow_le_pow_of_le_one hIoo.1.le hIoo.2.le hBk
  have hHalfLt : (1 / 2 : ℝ) < (1 / 2 + δ) * p ^ B.card := by
    have hStep : (1 / 2 : ℝ) < (1 / 2 + δ) * p ^ k := by
      have hMul := mul_lt_mul_of_pos_left hPkGt (show (0 : ℝ) < 1 / 2 + δ by linarith)
      have hLHS : (1 / 2 + δ) * (1 / (1 + 2 * δ)) = 1 / 2 := by field_simp [h12δ.ne']
      linarith
    exact hStep.trans_le (mul_le_mul_of_nonneg_left hPkLe (by linarith))
  have hProd : p ^ (n - B.card) * p ^ B.card = 1 / 2 := by
    rw [← pow_add, Nat.sub_add_cancel hBLeN]; exact hPow
  have hBpos : 0 < p ^ B.card := pow_pos hIoo.1 _
  nlinarith

/-- **Monotonicity necessity for Friedgut–Bourgain**: on `Fin 2`, the anti-dictator
$\{A \mid 0 \notin A\}$ at $p = 1/2$ has measure $1/2$ and weighted total influence $1/2$, yet no
subset $B \subseteq \mathrm{Fin}\ 2$ increases its conditioned measure above $1/2$. -/
theorem friedgut_bourgain_monotonicity_necessary :
    let ℱ : Set (Finset (Fin 2)) := {A | (0 : Fin 2) ∉ A}
    ¬ IsUpperSet ℱ ∧
      pBiasedMeasure (1 / 2 : ℝ) ℱ = 1 / 2 ∧
      (1 / 2 : ℝ) * pBiasedTotalInf (1 / 2 : ℝ) ℱ = 1 / 2 ∧
      ∀ (B : Finset (Fin 2)) {δ : ℝ}, 0 < δ →
        pBiasedCondMeasure (1 / 2 : ℝ) ℱ B < pBiasedMeasure (1 / 2 : ℝ) ℱ + δ := by
  dsimp only
  set ℱ : Set (Finset (Fin 2)) := {A | (0 : Fin 2) ∉ A}
  have hCompl : ℱ = (principalUpper ({(0 : Fin 2)} : Finset (Fin 2)))ᶜ := by ext A; simp [ℱ]
  refine ⟨?_, ?_, ?_, fun B δ hδ ↦ ?_⟩
  · intro hUp
    have hMem : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ ℱ := hUp (Finset.empty_subset _) (by simp [ℱ])
    simp [ℱ] at hMem
  · rw [hCompl, pBiasedMeasure_compl, pBiasedMeasure_principalUpper]; norm_num
  · rw [hCompl, pBiasedTotalInf_compl, pBiasedTotalInf_principalUpper]; norm_num
  · rw [pBiasedCondMeasure_def]
    have hSub : {A : Finset (Fin 2) | A ∪ B ∈ ℱ} ⊆ ℱ := fun _ hA h0 ↦
      hA (Finset.mem_union_left B h0)
    have hLe := pBiasedMeasure_mono (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hSub
    linarith

/-- **Unweighted total-influence necessity for $O(1)$-junta approximation**: for every $K \in
\mathbb{N}$ and $\varepsilon < 1/2$, for all sufficiently large $n \ge 1$ the hitting family
$\mathcal{H}_{[n]}$ at $p_n = 1 - (1/2)^{1/n}$ has measure $1/2$ and bounded weighted influence
$p_n \cdot I_{p_n}(\mathcal{H}_{[n]}) \le 1/2$, yet every $J$-junta with $|J| \le K$ has
symmetric-difference measure strictly greater than $\varepsilon$. -/
theorem friedgut_junta_unweighted_influence_necessary (K : ℕ) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let p : ℝ := 1 - (1 / 2 : ℝ) ^ (1 / (n : ℝ))
      let ℱ : Set (Finset (Fin n)) := hittingFamily (Finset.univ : Finset (Fin n))
      0 < p ∧ p < 1 ∧ pBiasedMeasure p ℱ = 1 / 2 ∧ p * pBiasedTotalInf p ℱ ≤ 1 / 2 ∧
        ∀ (J : Finset (Fin n)) (𝒢 : Set (Finset (Fin n))),
          J.card ≤ K → FamilyDependsOnlyOn J 𝒢 →
          ε < pBiasedMeasure p (symmDiff ℱ 𝒢) := by
  let δ : ℝ := 1 / 2 - ε
  have hδ : 0 < δ := sub_pos.mpr hε
  let N : ℕ := Nat.floor ((K : ℝ) * Real.log 2 / δ) + 1
  refine ⟨N, Nat.succ_le_succ (Nat.zero_le _), fun n hNn ↦ ?_⟩
  have hn : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le _)).trans hNn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqIoo := half_rpow_inv_mem_Ioo hn; have hqPow := half_rpow_inv_pow_eq hn
  let q : ℝ := (1 / 2 : ℝ) ^ (1 / (n : ℝ))
  let p : ℝ := 1 - q
  have hp0 : 0 < p := sub_pos.mpr hqIoo.2
  have hp1 : p < 1 := sub_lt_self 1 hqIoo.1
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have h1p : 1 - p = q := sub_sub_cancel 1 q
  have hMeas : pBiasedMeasure p (hittingFamily (Finset.univ : Finset (Fin n))) = 1 / 2 := by
    rw [pBiasedMeasure_hittingFamily, Finset.card_univ, Fintype.card_fin, h1p, hqPow]; norm_num
  have hInf : p * pBiasedTotalInf p (hittingFamily (Finset.univ : Finset (Fin n))) ≤ 1 / 2 := by
    rw [pBiasedTotalInf_hittingFamily, Finset.card_univ, Fintype.card_fin, h1p]
    have hBern : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
      have h1 := one_add_mul_le_pow
        (by linarith [div_nonneg zero_le_one hnPos.le] : (-2 : ℝ) ≤ 1 / (n : ℝ)) n
      have hMul : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hnPos.ne'
      linarith
    have hqMul : (1 : ℝ) ≤ ((1 + 1 / (n : ℝ)) * q) ^ n := by
      rw [mul_pow, hqPow]; linarith
    have hqProd : (1 : ℝ) ≤ (1 + 1 / (n : ℝ)) * q := by
      by_contra hLt
      push Not at hLt
      have hNonneg : 0 ≤ (1 + 1 / (n : ℝ)) * q := by positivity
      have hPowLt : ((1 + 1 / (n : ℝ)) * q) ^ n < 1 :=
        pow_lt_one₀ hNonneg hLt (Nat.pos_iff_ne_zero.mp hn)
      linarith
    have hnp : (n : ℝ) * p ≤ q := by
      have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) * q := by
        have hM := mul_le_mul_of_nonneg_left hqProd hnPos.le
        have hEq : (n : ℝ) * ((1 + 1 / (n : ℝ)) * q) = ((n : ℝ) + 1) * q := by
          field_simp [hnPos.ne']
        linarith
      dsimp [p]; linarith
    have hqPowSplit : q * q ^ (n - 1) = 1 / 2 := by
      rw [← pow_succ', Nat.sub_add_cancel hn]; exact hqPow
    calc p * ((n : ℝ) * q ^ (n - 1)) = ((n : ℝ) * p) * q ^ (n - 1) := by ring
      _ ≤ q * q ^ (n - 1) := mul_le_mul_of_nonneg_right hnp (pow_nonneg hqIoo.1.le _)
      _ = 1 / 2 := hqPowSplit
  refine ⟨hp0, hp1, hMeas, hInf, fun J 𝒢 hJK h𝒢 ↦ ?_⟩
  have hEmptyMeas : pBiasedMeasure p ({(∅ : Finset (Fin n))} : Set (Finset (Fin n))) = 1 / 2 := by
    rw [pBiasedMeasure_singleton, pBiasedWeight_def, Finset.card_empty, pow_zero, one_mul,
      Nat.sub_zero, Fintype.card_fin, h1p]; exact hqPow
  by_cases hE : (∅ : Finset (Fin n)) ∈ 𝒢
  · have hSub : ({(∅ : Finset (Fin n))} : Set (Finset (Fin n))) ⊆
        symmDiff (hittingFamily (Finset.univ : Finset (Fin n))) 𝒢 := fun A hA ↦ by
      rw [Set.mem_singleton_iff.mp hA]; exact Or.inr ⟨hE, by simp⟩
    linarith [pBiasedMeasure_mono hpIcc hSub, hEmptyMeas]
  · let 𝒮 : Set (Finset (Fin n)) := {A : Finset (Fin n) | Disjoint A J}
    have hSub : 𝒮 \ {(∅ : Finset (Fin n))} ⊆
        symmDiff (hittingFamily (Finset.univ : Finset (Fin n))) 𝒢 := fun A ⟨hDisj, hNe⟩ ↦ by
      have hNotG : A ∉ 𝒢 := by
        rw [h𝒢 (B := ∅) fun x hxJ ↦ by simp [Finset.disjoint_right.mp hDisj hxJ]]; exact hE
      obtain ⟨x, hxA⟩ := Finset.ne_empty_iff_nonempty.mp (Set.mem_singleton_iff.not.mp hNe)
      exact Or.inl ⟨⟨x, Finset.mem_univ x, hxA⟩, hNotG⟩
    have hUnion : (𝒮 \ {(∅ : Finset (Fin n))}) ∪ {(∅ : Finset (Fin n))} = 𝒮 := by
      ext A; by_cases hA : A = ∅ <;> simp [𝒮, hA]
    have hInter : (𝒮 \ {(∅ : Finset (Fin n))}) ∩ {(∅ : Finset (Fin n))} = ∅ := by ext A; simp
    have hDiffMeas : pBiasedMeasure p (𝒮 \ {(∅ : Finset (Fin n))}) = q ^ J.card - 1 / 2 := by
      have hAdd := pBiasedMeasure_union_add_inter p (𝒮 \ {(∅ : Finset (Fin n))})
        ({(∅ : Finset (Fin n))} : Set (Finset (Fin n)))
      rw [hUnion, hInter, pBiasedMeasure_empty, add_zero, hEmptyMeas,
        pBiasedMeasure_disjoint_from, h1p] at hAdd
      linarith
    have hNGt : (K : ℝ) * Real.log 2 / δ < (N : ℝ) := by
      simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((K : ℝ) * Real.log 2 / δ)
    have hnGt : (K : ℝ) * Real.log 2 / δ < (n : ℝ) := hNGt.trans_le (Nat.cast_le.mpr hNn)
    have hFracLt : (K : ℝ) * Real.log 2 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hnPos]; have hMul := (div_lt_iff₀ hδ).mp hnGt; linarith
    have hQkGt : 1 / 2 + ε < q ^ K := by
      have hLe : 1 - (K : ℝ) * Real.log 2 / (n : ℝ) ≤ q ^ K :=
        one_sub_mul_log_two_div_le_half_rpow_pow n K
      have hδEq : δ = 1 / 2 - ε := rfl
      linarith
    have hQkLe : q ^ K ≤ q ^ J.card := pow_le_pow_of_le_one hqIoo.1.le hqIoo.2.le hJK
    linarith [pBiasedMeasure_mono hpIcc hSub]

/-- The odd-cardinality parity family $\{A \subseteq \mathrm{Fin}\ n \mid |A| \text{ is odd}\}$. -/
@[expose] def parityFamily (n : ℕ) : Set (Finset (Fin n)) := {A | Odd A.card}

/-- Definitional unfolding of `BooleanFunction.parityFamily`. -/
lemma parityFamily_def (n : ℕ) : parityFamily n = {A | Odd A.card} := rfl

/-- Membership characterization for `BooleanFunction.parityFamily`. -/
@[simp, grind =] lemma mem_parityFamily_iff {n : ℕ} {A : Finset (Fin n)} :
    A ∈ parityFamily n ↔ Odd A.card := Iff.rfl

/-- Every coordinate has $p$-biased influence $1$ on the global parity family. -/
lemma pBiasedCoordInf_parityFamily (p : ℝ) (n : ℕ) (x : Fin n) :
    pBiasedCoordInf p x (parityFamily n) = 1 := by
  rw [pBiasedCoordInf_def,
    show {A : Finset (Fin n) | (insert x A ∈ parityFamily n) ≠ (A.erase x ∈ parityFamily n)} =
        Set.univ by
      ext A
      simp only [Set.mem_ofPred_eq, mem_parityFamily_iff, ne_eq, eq_iff_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ A
      · rw [Finset.insert_eq_of_mem hx, ← Finset.card_erase_add_one hx]
        simp only [Nat.odd_iff]; omega
      · rw [Finset.erase_eq_of_notMem hx, Finset.card_insert_of_notMem hx]
        simp only [Nat.odd_iff]; omega,
    pBiasedMeasure_univ]

/-- The $p$-biased total influence of the global parity family on `Fin n` equals $n$. -/
theorem pBiasedTotalInf_parityFamily (p : ℝ) (n : ℕ) :
    pBiasedTotalInf p (parityFamily n) = n := by
  simp [pBiasedTotalInf_def, pBiasedCoordInf_parityFamily]

/-- **Bounded-influence necessity at $p = 1/2$**: on `Fin n`, every $J$-junta $\mathcal{G}$ with
$|J| < n$ disagrees with `parityFamily n` on exactly half of the hypercube under $\mu_{1/2}$. -/
theorem friedgut_pBiased_junta_influence_bound_necessary {n : ℕ}
    {J : Finset (Fin n)} (hJ : J.card < n) {𝒢 : Set (Finset (Fin n))}
    (h𝒢 : FamilyDependsOnlyOn J 𝒢) :
    pBiasedMeasure (1 / 2 : ℝ) (symmDiff (parityFamily n) 𝒢) = 1 / 2 := by
  classical
  have hNeUniv : J ≠ Finset.univ := fun hEq ↦ by
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hJ; exact lt_irrefl n hJ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n, x₀ ∉ J := by
    by_contra hAll; push Not at hAll; exact hNeUniv (Finset.eq_univ_iff_forall.mpr hAll)
  let τ : Finset (Fin n) → Finset (Fin n) := fun A ↦ symmDiff A {x₀}
  have hτInv : ∀ A : Finset (Fin n), τ (τ A) = A := fun A ↦ symmDiff_symmDiff_cancel_right {x₀} A
  have hτG : ∀ A : Finset (Fin n), τ A ∈ 𝒢 ↔ A ∈ 𝒢 := fun A ↦
    h𝒢 fun x hxJ ↦ by
      have hNe : x ≠ x₀ := fun hEq ↦ hx₀ (hEq ▸ hxJ)
      simp [τ, Finset.mem_symmDiff, hNe]
  have hτPar : ∀ A : Finset (Fin n), τ A ∈ parityFamily n ↔ A ∉ parityFamily n := fun A ↦ by
    simp only [mem_parityFamily_iff]
    by_cases hx : x₀ ∈ A
    · have hEq : τ A = A.erase x₀ := by
        ext y; by_cases hy : y = x₀ <;> simp [τ, Finset.mem_symmDiff, hx, hy]
      rw [hEq, ← Finset.card_erase_add_one hx]; simp only [Nat.odd_iff]; omega
    · have hEq : τ A = insert x₀ A := by
        ext y; by_cases hy : y = x₀ <;> simp [τ, Finset.mem_symmDiff, hx, hy]
      rw [hEq, Finset.card_insert_of_notMem hx]; simp only [Nat.odd_iff]; omega
  let 𝒮 : Set (Finset (Fin n)) := symmDiff (parityFamily n) 𝒢
  have hτFlip : ∀ A : Finset (Fin n), τ A ∈ 𝒮 ↔ A ∉ 𝒮 := fun A ↦ by
    have h1 := hτPar A; have h2 := hτG A; simp only [𝒮, Set.mem_symmDiff]; tauto
  have hCard : (Finset.univ.filter (· ∈ 𝒮)).card = (Finset.univ.filter (· ∈ 𝒮ᶜ)).card := by
    refine Finset.card_bij (fun A _ ↦ τ A) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hA ⊢
      exact (hτFlip A).not.mpr (not_not.mpr hA)
    · intro A₁ _ A₂ _ hEq; simpa [hτInv] using congrArg τ hEq
    · intro B hB
      refine ⟨τ B, ?_, hτInv B⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hB ⊢
      exact (hτFlip B).mpr hB
  have hEqMeas : pBiasedMeasure (1 / 2 : ℝ) 𝒮 = pBiasedMeasure (1 / 2 : ℝ) 𝒮ᶜ := by
    rw [pBiasedMeasure_half, pBiasedMeasure_half, hCard]
  rw [pBiasedMeasure_compl] at hEqMeas; linarith

end SharpnessCounterexamples

/-! ### Canonical Sharp-Threshold and $p$-Biased Junta Theorems -/

/-- **Friedgut–Bourgain Sharp-Threshold Witness Theorem** (Bourgain, Appendix to Friedgut 1999):
for every $C > 0$ and $\tau \in (0, 1/2]$, there exist $k \in \mathbb{N}$ and $\delta > 0$ such
that every upper set $\mathcal{F} \subseteq \mathcal{P}(X)$ on a finite type $X$ at bias
$p \in (0, 1)$ with $\tau \le \mu_p(\mathcal{F}) \le 1 - \tau$ and
$p \cdot I_p(\mathcal{F}) \le C$ admits a nonempty witness $B \subseteq X$ with $|B| \le k$ and
$\mu_p(\mathcal{F} \mid B) \ge \mu_p(\mathcal{F}) + \delta$. -/
theorem friedgut_bourgain_sharp_threshold.{u} :
    ∀ {C τ : ℝ}, 0 < C → 0 < τ → τ ≤ 1 / 2 →
      ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
          ∀ (ℱ : Set (Finset X)), IsUpperSet ℱ →
            τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ →
            p * pBiasedTotalInf p ℱ ≤ C →
            ∃ B : Finset X, B.Nonempty ∧ B.card ≤ k ∧
              pBiasedMeasure p ℱ + δ ≤ pBiasedCondMeasure p ℱ B :=
  GlobalHypercontractivity.friedgut_bourgain_sharp_threshold_proof.{u}

/-- **Friedgut's $p$-Biased Junta Theorem** (Friedgut 1998, 1999): for every $C > 0$ and
$\varepsilon > 0$, there exists $K \in \mathbb{N}$ such that every set family
$\mathcal{F} \subseteq \mathcal{P}(X)$ on a finite type $X$ at bias $p \in (0, 1)$ with
$I_p(\mathcal{F}) \le C$ is $\varepsilon$-approximated in $\mu_p$ by a $J$-junta $\mathcal{G}$
with $|J| \le K$. -/
theorem friedgut_pBiased_junta.{u} :
    ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∃ K : ℕ, ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
        ∀ (ℱ : Set (Finset X)),
          pBiasedTotalInf p ℱ ≤ C →
          ∃ (J : Finset X) (𝒢 : Set (Finset X)),
            J.card ≤ K ∧ FamilyDependsOnlyOn J 𝒢 ∧
            pBiasedMeasure p (symmDiff ℱ 𝒢) ≤ ε :=
  fun hC hε ↦ friedgut_pBiased_junta_aux.{u} hC hε

/-! ### Corollaries: Monotone Juntas and Threshold-Width Criteria -/

/-- **Monotone $p$-biased junta approximation**: when $\mathcal{F}$ is an upper set with
$I_p(\mathcal{F}) \le C$, the approximating $J$-junta $\mathcal{G}$ in Friedgut's junta theorem
can be taken to be an upper set via Bayes-optimal monotone rounding. -/
theorem friedgut_pBiased_junta_monotone.{u} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
      ∀ (ℱ : Set (Finset X)), IsUpperSet ℱ →
        pBiasedTotalInf p ℱ ≤ C →
        ∃ (J : Finset X) (𝒢 : Set (Finset X)),
          J.card ≤ K ∧ IsUpperSet 𝒢 ∧ FamilyDependsOnlyOn J 𝒢 ∧
          pBiasedMeasure p (symmDiff ℱ 𝒢) ≤ ε := by
  obtain ⟨K, hK⟩ := friedgut_pBiased_junta.{u} hC hε
  refine ⟨K, fun {X} _ {p} hp0 hp1 ℱ hℱ hInf ↦ ?_⟩
  obtain ⟨J, 𝒢₀, hJ, hDep, hErr⟩ := hK hp0 hp1 ℱ hInf
  exact ⟨J, monotoneJuntaRound p J ℱ, hJ,
    isUpperSet_monotoneJuntaRound ⟨hp0.le, hp1.le⟩ J hℱ,
    familyDependsOnlyOn_monotoneJuntaRound p J ℱ,
    (pBiasedMeasure_symmDiff_monotoneJuntaRound_le ⟨hp0.le, hp1.le⟩ J ℱ 𝒢₀ hDep).trans hErr⟩

/-- **Friedgut–Bourgain witness at the critical probability**: specializing to $\tau = 1/2$ at
$p = p_c(\mathcal{F})$, bounded weighted critical influence forces a bounded nonempty witness
boosting the critical conditioned measure above $1/2 + \delta$. -/
theorem friedgut_bourgain_at_criticalProb.{u} {C : ℝ} (hC : 0 < C) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        criticalProb ℱ * pBiasedTotalInf (criticalProb ℱ) ℱ ≤ C →
        ∃ B : Finset X, B.Nonempty ∧ B.card ≤ k ∧
          1 / 2 + δ ≤ pBiasedCondMeasure (criticalProb ℱ) ℱ B := by
  obtain ⟨k, δ, hδ, hk⟩ :=
    friedgut_bourgain_sharp_threshold.{u} hC (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  refine ⟨k, δ, hδ, fun ℱ hℱ hInf ↦ ?_⟩
  have hμ := pBiasedMeasure_criticalProb hℱ
  simpa [hμ] using hk (criticalProb_pos hℱ) (criticalProb_lt_one hℱ) ℱ hℱ.isUpperSet
    hμ.ge (by rw [hμ]; norm_num) hInf

/-- **Multiplicatively coarse threshold implies small booster witness**: for $\tau \in (0, 1/2)$
and $\lambda > 1$, any nontrivial upper set with $p_{1-\tau}(\mathcal{F}) \ge
\lambda\,p_\tau(\mathcal{F})$ admits $p \in (p_\tau(\mathcal{F}), p_{1-\tau}(\mathcal{F}))$ with
$p \cdot I_p(\mathcal{F}) \le (1 - 2\tau) / \log \lambda$ and a nonempty witness $B$ of bounded
size boosting $\mu_p(\mathcal{F} \mid B)$ by at least $\delta$. -/
theorem friedgut_coarse_ratio_exists_witness.{u} {τ lam : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hlam : 1 < lam) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        lam * thresholdProb τ ℱ ≤ thresholdProb (1 - τ) ℱ →
        ∃ p ∈ Set.Ioo (thresholdProb τ ℱ) (thresholdProb (1 - τ) ℱ),
          p * pBiasedTotalInf p ℱ ≤ (1 - 2 * τ) / Real.log lam ∧
          ∃ B : Finset X, B.Nonempty ∧ B.card ≤ k ∧
            pBiasedMeasure p ℱ + δ ≤ pBiasedCondMeasure p ℱ B := by
  have hLogPos : 0 < Real.log lam := Real.log_pos hlam
  have hC : 0 < (1 - 2 * τ) / Real.log lam := div_pos (by linarith) hLogPos
  obtain ⟨k, δ, hδ, hk⟩ := friedgut_bourgain_sharp_threshold.{u} hC hτ0 hτ1.le
  refine ⟨k, δ, hδ, fun ℱ hℱ hRatio ↦ ?_⟩
  obtain ⟨p, hpIoo, hp01, hμ1, hμ2, hSlope⟩ :=
    exists_mul_pBiasedTotalInf_eq_log_slope hℱ (α₁ := τ) (α₂ := 1 - τ) hτ0 (by linarith)
      (by linarith)
  have hpτPos : 0 < thresholdProb τ ℱ := (thresholdProb_mem_Ioo hℱ ⟨hτ0, by linarith⟩).1
  have hDivGe : lam ≤ thresholdProb (1 - τ) ℱ / thresholdProb τ ℱ :=
    (le_div_iff₀ hpτPos).mpr hRatio
  have hLogGe : Real.log lam ≤ Real.log (thresholdProb (1 - τ) ℱ / thresholdProb τ ℱ) :=
    Real.log_le_log (by linarith) hDivGe
  have hInf : p * pBiasedTotalInf p ℱ ≤ (1 - 2 * τ) / Real.log lam := by
    rw [hSlope, show (1 - τ) - τ = 1 - 2 * τ by ring]
    exact div_le_div_of_nonneg_left (by linarith) hLogPos hLogGe
  obtain ⟨B, hBne, hBcard, hBoost⟩ := hk hp01.1 hp01.2 ℱ hℱ.isUpperSet hμ1.le hμ2.le hInf
  exact ⟨p, hpIoo, hInf, B, hBne, hBcard, hBoost⟩

/-- **Sharp-threshold criterion (contrapositive of Friedgut–Bourgain)**: for $\tau \in (0, 1/2)$
and $\lambda > 1$, there exist $k \in \mathbb{N}$ and $\delta > 0$ such that any nontrivial upper
set admitting no nonempty booster of size at most $k$ across $(p_\tau(\mathcal{F}),
p_{1-\tau}(\mathcal{F}))$ satisfies $p_{1-\tau}(\mathcal{F}) < \lambda\,p_\tau(\mathcal{F})$. -/
theorem friedgut_sharp_threshold_ratio_bound.{u} {τ lam : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hlam : 1 < lam) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        (∀ p ∈ Set.Ioo (thresholdProb τ ℱ) (thresholdProb (1 - τ) ℱ),
          ∀ B : Finset X, B.Nonempty → B.card ≤ k →
            pBiasedCondMeasure p ℱ B < pBiasedMeasure p ℱ + δ) →
        thresholdProb (1 - τ) ℱ < lam * thresholdProb τ ℱ := by
  obtain ⟨k, δ, hδ, hk⟩ := friedgut_coarse_ratio_exists_witness.{u} hτ0 hτ1 hlam
  refine ⟨k, δ, hδ, fun ℱ hℱ hNo ↦ ?_⟩
  by_contra hGe
  push Not at hGe
  obtain ⟨p, hpIoo, _, B, hBne, hBcard, hBoost⟩ := hk ℱ hℱ hGe
  exact (hNo p hpIoo B hBne hBcard).not_ge hBoost

/-- **Additively coarse threshold implies monotone junta**: for $\tau \in (0, 1/2)$ and
$\gamma, \varepsilon > 0$, any nontrivial upper set with
$p_{1-\tau}(\mathcal{F}) - p_\tau(\mathcal{F}) \ge \gamma$ is $\varepsilon$-approximated at some
$p \in (p_\tau(\mathcal{F}), p_{1-\tau}(\mathcal{F}))$ by an upper-set $J$-junta of bounded
size. -/
theorem friedgut_coarse_width_exists_monotone_junta.{u} {τ γ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      γ ≤ thresholdProb (1 - τ) ℱ - thresholdProb τ ℱ →
      ∃ p ∈ Set.Ioo (thresholdProb τ ℱ) (thresholdProb (1 - τ) ℱ),
        ∃ (J : Finset X) (𝒢 : Set (Finset X)),
          J.card ≤ K ∧ IsUpperSet 𝒢 ∧ FamilyDependsOnlyOn J 𝒢 ∧
          pBiasedMeasure p (symmDiff ℱ 𝒢) ≤ ε := by
  have hC : 0 < (1 - 2 * τ) / γ := div_pos (by linarith) hγ
  obtain ⟨K, hK⟩ := friedgut_pBiased_junta_monotone.{u} hC hε
  refine ⟨K, fun ℱ hℱ hWidth ↦ ?_⟩
  obtain ⟨p, hpIoo, hp01, _, _, hSlope⟩ :=
    exists_pBiasedTotalInf_eq_slope hℱ (α₁ := τ) (α₂ := 1 - τ) hτ0 (by linarith) (by linarith)
  have hInf : pBiasedTotalInf p ℱ ≤ (1 - 2 * τ) / γ := by
    rw [hSlope, show (1 - τ) - τ = 1 - 2 * τ by ring]
    exact div_le_div_of_nonneg_left (by linarith) hγ hWidth
  obtain ⟨J, 𝒢, hJ, hUp, hDep, hErr⟩ := hK hp01.1 hp01.2 ℱ hℱ.isUpperSet hInf
  exact ⟨p, hpIoo, J, 𝒢, hJ, hUp, hDep, hErr⟩

end BooleanFunction
