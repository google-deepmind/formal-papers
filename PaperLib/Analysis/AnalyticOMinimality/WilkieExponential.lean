/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
import PaperLib.Analysis.AnalyticOMinimality.WilkieExpProof
import PaperLib.Analysis.AnalyticOMinimality.ExponentialElimination

/-!
# Wilkie's Theorem for $\mathbb{R}_{\exp}$ and O-Minimality of $\mathbb{R}_{\mathrm{an},\exp}$

Declares the canonical missing-pillar `megatheorem`s for:
1. **Wilkie's Model Completeness and O-Minimality Theorem for $\mathbb{R}_{\exp}$**
   (`Real.wilkie_exponential_oMinimal`); and
2. **Van den Dries–Macintyre–Marker's O-Minimality, Model Completeness, and
   $(\mathcal{F}_{\mathrm{an},\exp}, \log)$-Quantifier Elimination Theorem**
   (`Real.vanDenDriesMacintyreMarker_anExp`);
derives their standard consequences (existential definable-set
elimination, definability of `Real.log` on `{x : Fin 1 → ℝ | 0 < x 0}`, compact-box analytic
definability in $\mathbb{R}_{\mathrm{an},\exp}$, failure of polynomial boundedness, full real
exponent field `Set.univ`, expansion of `Real.powerFunctionFamily K` for every subfield
`K : Subfield ℝ`, reduct inclusions $\mathbb{R}_{\exp} \le \mathbb{R}_{\mathrm{an},\exp}$,
$\mathbb{R}_{\mathrm{an}} < \mathbb{R}_{\mathrm{an},\exp}$,
$\mathbb{R}^K < \mathbb{R}_{\mathrm{an},\exp}$, and
$\mathbb{R}_{\mathrm{an}}^K < \mathbb{R}_{\mathrm{an},\exp}$, separation from every polynomially
bounded o-minimal structure, and sublevel quantifier elimination in
$\mathbb{R}_{\mathrm{an},\exp}$ via $\mathcal{F}_{\mathrm{an},\exp,\log}$-terms), and proves
unmarked (under standard Lean axioms) base-case and hypothesis-sharpness witnesses.

## Main declarations

* `Real.wilkie_exponential_oMinimal`, `Real.vanDenDriesMacintyreMarker_anExp`: canonical
  `megatheorem` pillars.
* `Real.isModelComplete_exp`, `Real.isOMinimal_exp`, `Real.expOMinimalStructure`,
  `Real.expOMinimalStructure_def`, `Real.mem_expOMinimalStructure_definableSets_iff`,
  `Real.expOMinimalStructure_isDefinable_iff`, `Real.isExpansion_expOMinimalStructure`,
  `Real.isDefinableFun_log_expOMinimalStructure`, `Real.hasExistentialDefinableElimination_exp`,
  `Real.not_isPolynomiallyBounded_expOMinimalStructure`,
  `Real.definableExponents_expOMinimalStructure`,
  `Real.isExpansion_powerFunctionFamily_expOMinimalStructure`,
  `Real.expOMinimalStructure_ne_of_isPolynomiallyBounded`,
  `Real.expOMinimalStructure_ne_restrictedAnalytic`,
  `Real.expOMinimalStructure_ne_anPower`: standard consequences of
  Wilkie's theorem for $\mathbb{R}_{\exp}$.
* `Real.isModelComplete_anExp`, `Real.isOMinimal_anExp`, `Real.isOMinimal_anExpLog`,
  `Real.anExpOMinimalStructure`, `Real.anExpOMinimalStructure_def`,
  `Real.mem_anExpOMinimalStructure_definableSets_iff`,
  `Real.anExpOMinimalStructure_isDefinable_iff`, `Real.isExpansion_anExpOMinimalStructure`,
  `Real.isExpansion_exp_anExpOMinimalStructure`,
  `Real.isExpansion_restrictedAnalytic_anExpOMinimalStructure`,
  `Real.isDefinableFun_log_anExpOMinimalStructure`,
  `Real.isDefinableFun_compactBox_anExpOMinimalStructure`,
  `Real.hasQuantifierElimination_anExpLog`, `Real.isModelComplete_anExpLog`,
  `Real.hasExistentialDefinableElimination_anExp`,
  `Real.not_isPolynomiallyBounded_anExpOMinimalStructure`,
  `Real.definableExponents_anExpOMinimalStructure`,
  `Real.isExpansion_powerFunctionFamily_anExpOMinimalStructure`,
  `Real.expOMinimalStructure_le_anExp`, `Real.expOMinimalStructure_definableSets_subset_anExp`,
  `Real.restrictedAnalyticOMinimalStructure_le_anExp`,
  `Real.anPowerOMinimalStructure_le_anExp`,
  `Real.anPowerOMinimalStructure_definableSets_subset_anExp`,
  `Real.anExpOMinimalStructure_ne_of_isPolynomiallyBounded`,
  `Real.anExpOMinimalStructure_ne_anPower`, `Real.restrictedAnalyticOMinimalStructure_lt_anExp`,
  `Real.powerFieldOMinimalStructure_lt_anExp`, `Real.anPowerOMinimalStructure_lt_anExp`,
  `Real.anExpOMinimalStructure_isDefinable_iff_isQFDefinableIn_anExpLog`: standard
  consequences of the van den Dries–Macintyre–Marker theorem.
* `Real.wilkie_baseCase_exp_level_and_sublevel`, `Real.wilkie_baseCase_exp_affine_intersection`,
  `Real.wilkie_sharpness_imaginary_exponential_sin`: unmarked (under standard Lean axioms) base-case
  and
  hypothesis-sharpness witnesses.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language

/-! ### Section 1: Canonical Wilkie and van den Dries–Macintyre–Marker Megatheorems -/

/-- **Wilkie's Model Completeness and O-Minimality Theorem for $\mathbb{R}_{\exp}$**
(Wilkie 1996, *J. Amer. Math. Soc.* 9(4), 1051–1094):
1. existentially definable subsets of $\mathbb{R}^n$ in `Real.expFunctionFamily` are closed under
   complement, and `realExpansionTheory expFunctionFamily` is model-complete;
2. `realExpansion expFunctionFamily` is first-order o-minimal on `ℝ`. -/
theorem wilkie_exponential_oMinimal :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn expFunctionFamily S →
        IsExistentialDefinableIn expFunctionFamily Sᶜ) ∧
    (realExpansionTheory expFunctionFamily).IsModelComplete ∧
    (realExpansion expFunctionFamily).IsOMinimal ℝ :=
  wilkie_exponential_oMinimal_proof

/-- **Van den Dries–Macintyre–Marker O-Minimality, Model Completeness, and
$(\mathcal{F}_{\mathrm{an},\exp}, \log)$-Quantifier Elimination Theorem**
(van den Dries–Macintyre–Marker 1994, *Ann. of Math.* 140(1), 183–205):
1. existentially definable subsets of $\mathbb{R}^n$ in `Real.anExpFamily` are closed under
   complement, and `realExpansionTheory anExpFamily` is model-complete;
2. both `realExpansion anExpFamily` and `realExpansion anExpLogFamily` are first-order o-minimal
   on `ℝ` and induce the identical geometric o-minimal structure on `ℝ`;
3. `realExpansionTheory anExpLogFamily` admits full quantifier elimination. -/
theorem vanDenDriesMacintyreMarker_anExp :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn anExpFamily S →
        IsExistentialDefinableIn anExpFamily Sᶜ) ∧
    (realExpansionTheory anExpFamily).IsModelComplete ∧
    (∃ (hOmin : (realExpansion anExpFamily).IsOMinimal ℝ)
        (hOminLog : (realExpansion anExpLogFamily).IsOMinimal ℝ),
      toOMinimalStructureOfRealExpansion hOmin =
        toOMinimalStructureOfRealExpansion hOminLog) ∧
    (realExpansionTheory anExpLogFamily).HasQuantifierElimination :=
  vanDenDriesMacintyreMarker_anExp_proof

/-! ### Section 2: Standard Corollaries for $\mathbb{R}_{\exp}$ (Wilkie) -/

section WilkieCorollaries

/-- The complete first-order theory of $\mathbb{R}_{\exp}$ is model-complete. -/
theorem isModelComplete_exp :
    (realExpansionTheory expFunctionFamily).IsModelComplete :=
  wilkie_exponential_oMinimal.2.1

/-- First-order o-minimality of $\mathbb{R}_{\exp}$ on `ℝ`. -/
theorem isOMinimal_exp :
    (realExpansion expFunctionFamily).IsOMinimal ℝ :=
  wilkie_exponential_oMinimal.2.2

/-- The canonical geometric o-minimal structure $\mathbb{R}_{\exp}$ on `ℝ`. -/
noncomputable def expOMinimalStructure : Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion isOMinimal_exp

/-- Defining equation of `Real.expOMinimalStructure`. -/
lemma expOMinimalStructure_def :
    expOMinimalStructure = toOMinimalStructureOfRealExpansion isOMinimal_exp := rfl

/-- Membership in `expOMinimalStructure.definableSets n` coincides with `ℝ`-definability in
`realExpansion expFunctionFamily`. -/
@[simp, grind =]
lemma mem_expOMinimalStructure_definableSets_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    S ∈ expOMinimalStructure.definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion expFunctionFamily) S := by
  rw [expOMinimalStructure_def, mem_toOMinimalStructureOfRealExpansion_definableSets_iff]

/-- Definability in `Real.expOMinimalStructure` coincides with `ℝ`-definability in
`realExpansion expFunctionFamily`. -/
theorem expOMinimalStructure_isDefinable_iff {n : ℕ}
    {S : Set (Fin n → ℝ)} :
    expOMinimalStructure.IsDefinable S ↔
      (Set.univ : Set ℝ).Definable (realExpansion expFunctionFamily) S := by
  rw [expOMinimalStructure_def, toOMinimalStructureOfRealExpansion_isDefinable_iff]

/-- The geometric o-minimal structure $\mathbb{R}_{\exp}$ expands `Real.expFunctionFamily`. -/
theorem isExpansion_expOMinimalStructure :
    expOMinimalStructure.IsExpansion expFunctionFamily :=
  isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_exp

/-- The natural logarithm `x ↦ Real.log (x 0)` is definable on `{x : Fin 1 → ℝ | 0 < x 0}` in
$\mathbb{R}_{\exp}$. -/
theorem isDefinableFun_log_expOMinimalStructure :
    expOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ Real.log (x 0)) :=
  OMinimalStructure.isDefinableFun_log_Ioi_of_isExpansion_exp isExpansion_expOMinimalStructure

/-- Every `ℝ`-definable subset of `Fin n → ℝ` in $\mathbb{R}_{\exp}$ is existentially
definable (`HasExistentialDefinableElimination`). -/
theorem hasExistentialDefinableElimination_exp :
    HasExistentialDefinableElimination expFunctionFamily :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr wilkie_exponential_oMinimal.1

/-- $\mathbb{R}_{\exp}$ is not polynomially bounded. -/
theorem not_isPolynomiallyBounded_expOMinimalStructure :
    ¬ expOMinimalStructure.IsPolynomiallyBounded :=
  fun hpoly ↦ OMinimalStructure.not_isExpansion_exp_of_isPolynomiallyBounded hpoly
    isExpansion_expOMinimalStructure

/-- $\mathbb{R}_{\exp}$ has full real exponent field `Set.univ`. -/
theorem definableExponents_expOMinimalStructure :
    expOMinimalStructure.definableExponents = Set.univ :=
  OMinimalStructure.definableExponents_eq_univ_of_isExpansion_exp isExpansion_expOMinimalStructure

/-- $\mathbb{R}_{\exp}$ expands `Real.powerFunctionFamily K` for every subfield
`K : Subfield ℝ`. -/
theorem isExpansion_powerFunctionFamily_expOMinimalStructure
    (K : Subfield ℝ) : expOMinimalStructure.IsExpansion (powerFunctionFamily K) :=
  OMinimalStructure.isExpansion_powerFunctionFamily_of_isExpansion_exp
    isExpansion_expOMinimalStructure K

/-- $\mathbb{R}_{\exp}$ is distinct from every polynomially bounded o-minimal structure on `ℝ`. -/
theorem expOMinimalStructure_ne_of_isPolynomiallyBounded
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded) :
    expOMinimalStructure ≠ D :=
  fun heq ↦ not_isPolynomiallyBounded_expOMinimalStructure (heq ▸ hpoly)

/-- $\mathbb{R}_{\exp} \ne \mathbb{R}_{\mathrm{an}}$. -/
theorem expOMinimalStructure_ne_restrictedAnalytic :
    expOMinimalStructure ≠ restrictedAnalyticOMinimalStructure :=
  expOMinimalStructure_ne_of_isPolynomiallyBounded
    isPolynomiallyBounded_restrictedAnalyticOMinimalStructure

/-- $\mathbb{R}_{\exp} \ne \mathbb{R}_{\mathrm{an}}^K$ for every subfield `K : Subfield ℝ`. -/
theorem expOMinimalStructure_ne_anPower (K : Subfield ℝ) :
    expOMinimalStructure ≠ anPowerOMinimalStructure K :=
  expOMinimalStructure_ne_of_isPolynomiallyBounded
    (isPolynomiallyBounded_anPowerOMinimalStructure K)

end WilkieCorollaries

/-! ### Section 3: Standard Corollaries for $\mathbb{R}_{\mathrm{an},\exp}$ and
$\mathbb{R}_{\mathrm{an},\exp,\log}$ (van den Dries–Macintyre–Marker) -/

section AnExpCorollaries

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an},\exp}$ is model-complete. -/
theorem isModelComplete_anExp :
    (realExpansionTheory anExpFamily).IsModelComplete :=
  vanDenDriesMacintyreMarker_anExp.2.1

/-- First-order o-minimality of $\mathbb{R}_{\mathrm{an},\exp}$ on `ℝ`. -/
theorem isOMinimal_anExp :
    (realExpansion anExpFamily).IsOMinimal ℝ :=
  vanDenDriesMacintyreMarker_anExp.2.2.1.choose

/-- First-order o-minimality of $\mathbb{R}_{\mathrm{an},\exp,\log}$ on `ℝ`. -/
theorem isOMinimal_anExpLog :
    (realExpansion anExpLogFamily).IsOMinimal ℝ :=
  vanDenDriesMacintyreMarker_anExp.2.2.1.choose_spec.choose

/-- The canonical geometric o-minimal structure $\mathbb{R}_{\mathrm{an},\exp}$ on `ℝ`. -/
noncomputable def anExpOMinimalStructure : Real.OMinimalStructure :=
  toOMinimalStructureOfRealExpansion isOMinimal_anExp

/-- Defining equation of `Real.anExpOMinimalStructure`. -/
lemma anExpOMinimalStructure_def :
    anExpOMinimalStructure = toOMinimalStructureOfRealExpansion isOMinimal_anExp := rfl

/-- Membership in `anExpOMinimalStructure.definableSets n` coincides with `ℝ`-definability in
`realExpansion anExpFamily`. -/
@[simp, grind =]
lemma mem_anExpOMinimalStructure_definableSets_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    S ∈ anExpOMinimalStructure.definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion anExpFamily) S := by
  rw [anExpOMinimalStructure_def, mem_toOMinimalStructureOfRealExpansion_definableSets_iff]

/-- Definability in `Real.anExpOMinimalStructure` coincides with `ℝ`-definability in
`realExpansion anExpFamily`. -/
theorem anExpOMinimalStructure_isDefinable_iff {n : ℕ}
    {S : Set (Fin n → ℝ)} :
    anExpOMinimalStructure.IsDefinable S ↔
      (Set.univ : Set ℝ).Definable (realExpansion anExpFamily) S := by
  rw [anExpOMinimalStructure_def, toOMinimalStructureOfRealExpansion_isDefinable_iff]

/-- The geometric o-minimal structure $\mathbb{R}_{\mathrm{an},\exp}$ expands
`Real.anExpFamily`. -/
theorem isExpansion_anExpOMinimalStructure :
    anExpOMinimalStructure.IsExpansion anExpFamily :=
  isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_anExp

/-- The geometric o-minimal structure $\mathbb{R}_{\mathrm{an},\exp}$ expands
`Real.expFunctionFamily`. -/
theorem isExpansion_exp_anExpOMinimalStructure :
    anExpOMinimalStructure.IsExpansion expFunctionFamily :=
  isExpansion_anExpOMinimalStructure.mono fun _ _ hf ↦ mem_anExpFamily_iff.mpr (Or.inr hf)

/-- The geometric o-minimal structure $\mathbb{R}_{\mathrm{an},\exp}$ expands
`Real.restrictedAnalyticFamily`. -/
theorem isExpansion_restrictedAnalytic_anExpOMinimalStructure :
    anExpOMinimalStructure.IsExpansion restrictedAnalyticFamily :=
  isExpansion_anExpOMinimalStructure.mono fun _ _ hf ↦ mem_anExpFamily_iff.mpr (Or.inl hf)

/-- The natural logarithm `x ↦ Real.log (x 0)` is definable on `{x : Fin 1 → ℝ | 0 < x 0}` in
$\mathbb{R}_{\mathrm{an},\exp}$. -/
theorem isDefinableFun_log_anExpOMinimalStructure :
    anExpOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ Real.log (x 0)) :=
  OMinimalStructure.isDefinableFun_log_Ioi_of_isExpansion_exp
    isExpansion_exp_anExpOMinimalStructure

/-- Every function real-analytic on an open neighborhood of a compact box `Real.compactBox a b`
is definable on that box in $\mathbb{R}_{\mathrm{an},\exp}$. -/
theorem isDefinableFun_compactBox_anExpOMinimalStructure
    {n : ℕ} {a b : Fin n → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hBox : compactBox a b ⊆ U) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) :
    anExpOMinimalStructure.IsDefinableFun (compactBox a b) f := by
  by_cases hle : ∀ i, a i ≤ b i
  · have hcomp : IsCompact (compactBox a b) := by
      rw [compactBox_def]
      exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hU hBox
    let a' : Fin n → ℝ := fun i ↦ a i - δ / 2
    let b' : Fin n → ℝ := fun i ↦ b i + δ / 2
    have hab' : ∀ i, a' i < b' i := fun i ↦ by
      dsimp only [a', b']
      linarith [hle i]
    have hsub_box : compactBox a b ⊆ compactBox a' b' := fun x hx ↦ by
      rw [mem_compactBox_iff] at hx ⊢
      intro i
      dsimp only [a', b']
      constructor <;> linarith [(hx i).1, (hx i).2]
    have hBox' : compactBox a' b' ⊆ U := fun x hx ↦ hthick <| Metric.mem_thickening_iff.mpr <| by
      let y : Fin n → ℝ := fun i ↦ max (a i) (min (b i) (x i))
      have hy : y ∈ compactBox a b := mem_compactBox_iff.mpr fun i ↦
        ⟨le_max_left _ _, max_le (hle i) (min_le_left _ _)⟩
      refine ⟨y, hy, (dist_pi_lt_iff hδ).mpr fun i ↦ ?_⟩
      rcases (mem_compactBox_iff.mp hx) i with ⟨hxi₁, hxi₂⟩
      dsimp only [a', b'] at hxi₁ hxi₂
      rw [Real.dist_eq, abs_lt]
      rcases le_or_gt (x i) (a i) with hxa | hxa
      · have hyi : y i = a i := by
          dsimp only [y]
          rw [min_eq_right (hxa.trans (hle i)), max_eq_left hxa]
        rw [hyi]
        constructor <;> linarith
      · rcases le_or_gt (x i) (b i) with hxb | hxb
        · have hyi : y i = x i := by
            dsimp only [y]
            rw [min_eq_right hxb, max_eq_right hxa.le]
          rw [hyi, sub_self]
          constructor <;> linarith
        · have hyi : y i = b i := by
            dsimp only [y]
            rw [min_eq_left hxb.le, max_eq_right (hle i)]
          rw [hyi]
          constructor <;> linarith
    have hBox_def : anExpOMinimalStructure.IsDefinable (compactBox a b) := by
      rw [compactBox_def]
      exact OMinimalStructure.isDefinable_pi_Icc anExpOMinimalStructure a b
    exact (OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
      isExpansion_restrictedAnalytic_anExpOMinimalStructure hab' hU hBox' hf).mono
      hBox_def hsub_box
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    rw [OMinimalStructure.isDefinableFun_iff]
    refine (OMinimalStructure.IsDefinable.empty anExpOMinimalStructure (n + 1)).of_eq ?_
    ext z
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    intro hz
    have hzi := (mem_compactBox_iff.mp hz) i
    exact False.elim (hi.not_ge (hzi.1.trans hzi.2))

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an},\exp,\log}$ admits full quantifier
elimination. -/
theorem hasQuantifierElimination_anExpLog :
    (realExpansionTheory anExpLogFamily).HasQuantifierElimination :=
  vanDenDriesMacintyreMarker_anExp.2.2.2

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an},\exp,\log}$ is model-complete. -/
theorem isModelComplete_anExpLog :
    (realExpansionTheory anExpLogFamily).IsModelComplete :=
  isModelComplete_of_hasQuantifierElimination_realExpansionTheory
    hasQuantifierElimination_anExpLog

/-- Every `ℝ`-definable subset of `Fin n → ℝ` in $\mathbb{R}_{\mathrm{an},\exp}$ is
existentially definable (`HasExistentialDefinableElimination`). -/
theorem hasExistentialDefinableElimination_anExp :
    HasExistentialDefinableElimination anExpFamily :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr vanDenDriesMacintyreMarker_anExp.1

/-- $\mathbb{R}_{\mathrm{an},\exp}$ is not polynomially bounded. -/
theorem not_isPolynomiallyBounded_anExpOMinimalStructure :
    ¬ anExpOMinimalStructure.IsPolynomiallyBounded :=
  fun hpoly ↦ OMinimalStructure.not_isExpansion_exp_of_isPolynomiallyBounded hpoly
    isExpansion_exp_anExpOMinimalStructure

/-- $\mathbb{R}_{\mathrm{an},\exp}$ has full real exponent field `Set.univ`. -/
theorem definableExponents_anExpOMinimalStructure :
    anExpOMinimalStructure.definableExponents = Set.univ :=
  OMinimalStructure.definableExponents_eq_univ_of_isExpansion_exp
    isExpansion_exp_anExpOMinimalStructure

/-- $\mathbb{R}_{\mathrm{an},\exp}$ expands `Real.powerFunctionFamily K` for every subfield
`K : Subfield ℝ`. -/
theorem isExpansion_powerFunctionFamily_anExpOMinimalStructure
    (K : Subfield ℝ) : anExpOMinimalStructure.IsExpansion (powerFunctionFamily K) :=
  OMinimalStructure.isExpansion_powerFunctionFamily_of_isExpansion_exp
    isExpansion_exp_anExpOMinimalStructure K

/-- Reduct inclusion $\mathbb{R}_{\exp} \le \mathbb{R}_{\mathrm{an},\exp}$: every definable set in
$\mathbb{R}_{\exp}$ is definable in $\mathbb{R}_{\mathrm{an},\exp}$. -/
theorem expOMinimalStructure_le_anExp :
    expOMinimalStructure ≤ anExpOMinimalStructure := by
  rw [OMinimalStructure.le_def]
  intro n S hS
  rw [mem_expOMinimalStructure_definableSets_iff] at hS
  rw [mem_anExpOMinimalStructure_definableSets_iff]
  exact realExpansion_definable_mono (fun _ _ hf ↦ mem_anExpFamily_iff.mpr (Or.inr hf)) hS

/-- Arity-wise subset form of `Real.expOMinimalStructure_le_anExp`. -/
theorem expOMinimalStructure_definableSets_subset_anExp (n : ℕ) :
    expOMinimalStructure.definableSets n ⊆ anExpOMinimalStructure.definableSets n :=
  (OMinimalStructure.le_def _ _ ▸ expOMinimalStructure_le_anExp) n

/-- Reduct inclusion $\mathbb{R}_{\mathrm{an}} \le \mathbb{R}_{\mathrm{an},\exp}$: every
restricted subanalytic set is definable in $\mathbb{R}_{\mathrm{an},\exp}$. -/
theorem restrictedAnalyticOMinimalStructure_le_anExp :
    restrictedAnalyticOMinimalStructure ≤ anExpOMinimalStructure := by
  rw [OMinimalStructure.le_def]
  intro n S hS
  rw [mem_restrictedAnalyticOMinimalStructure_definableSets_iff] at hS
  rw [mem_anExpOMinimalStructure_definableSets_iff]
  exact realExpansion_definable_mono (fun _ _ hf ↦ mem_anExpFamily_iff.mpr (Or.inl hf)) hS

/-- Reduct inclusion $\mathbb{R}_{\mathrm{an}}^K \le \mathbb{R}_{\mathrm{an},\exp}$ for every
subfield `K : Subfield ℝ`. -/
theorem anPowerOMinimalStructure_le_anExp (K : Subfield ℝ) :
    anPowerOMinimalStructure K ≤ anExpOMinimalStructure := by
  rw [OMinimalStructure.le_def]
  intro n S hS
  rw [mem_anPowerOMinimalStructure_definableSets_iff] at hS
  have hExp : anExpOMinimalStructure.IsExpansion (anPowerFamily K) := by
    rw [OMinimalStructure.isExpansion_iff]
    intro m f hf
    rcases mem_anPowerFamily_iff.mp hf with han | hpow
    · exact isExpansion_restrictedAnalytic_anExpOMinimalStructure han
    · exact isExpansion_powerFunctionFamily_anExpOMinimalStructure K hpow
  exact OMinimalStructure.isDefinable_iff.mp
    (isDefinable_of_hasExistentialDefinableElimination
      (hasExistentialDefinableElimination_anPower K) hExp hS)

/-- Arity-wise subset form of `Real.anPowerOMinimalStructure_le_anExp`. -/
theorem anPowerOMinimalStructure_definableSets_subset_anExp
    (K : Subfield ℝ) (n : ℕ) :
    (anPowerOMinimalStructure K).definableSets n ⊆ anExpOMinimalStructure.definableSets n :=
  (OMinimalStructure.le_def _ _ ▸ anPowerOMinimalStructure_le_anExp K) n

/-- $\mathbb{R}_{\mathrm{an},\exp}$ is distinct from every polynomially bounded o-minimal
structure on `ℝ`. -/
theorem anExpOMinimalStructure_ne_of_isPolynomiallyBounded
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded) :
    anExpOMinimalStructure ≠ D :=
  fun heq ↦ not_isPolynomiallyBounded_anExpOMinimalStructure (heq ▸ hpoly)

/-- $\mathbb{R}_{\mathrm{an},\exp} \ne \mathbb{R}_{\mathrm{an}}^K$ for every subfield
`K : Subfield ℝ`. -/
theorem anExpOMinimalStructure_ne_anPower (K : Subfield ℝ) :
    anExpOMinimalStructure ≠ anPowerOMinimalStructure K :=
  anExpOMinimalStructure_ne_of_isPolynomiallyBounded
    (isPolynomiallyBounded_anPowerOMinimalStructure K)

/-- Strict inclusion $\mathbb{R}_{\mathrm{an}} < \mathbb{R}_{\mathrm{an},\exp}$. -/
theorem restrictedAnalyticOMinimalStructure_lt_anExp :
    restrictedAnalyticOMinimalStructure < anExpOMinimalStructure :=
  lt_of_le_of_ne restrictedAnalyticOMinimalStructure_le_anExp
    (anExpOMinimalStructure_ne_of_isPolynomiallyBounded
      isPolynomiallyBounded_restrictedAnalyticOMinimalStructure).symm

/-- Strict inclusion $\mathbb{R}_{\mathrm{an}}^K < \mathbb{R}_{\mathrm{an},\exp}$ for every
subfield `K : Subfield ℝ`. -/
theorem anPowerOMinimalStructure_lt_anExp (K : Subfield ℝ) :
    anPowerOMinimalStructure K < anExpOMinimalStructure :=
  lt_of_le_of_ne (anPowerOMinimalStructure_le_anExp K) (anExpOMinimalStructure_ne_anPower K).symm

/-- Strict inclusion $\mathbb{R}^K < \mathbb{R}_{\mathrm{an},\exp}$ for every subfield
`K : Subfield ℝ`. -/
theorem powerFieldOMinimalStructure_lt_anExp (K : Subfield ℝ) :
    powerFieldOMinimalStructure K < anExpOMinimalStructure :=
  lt_of_le_of_lt (powerFieldOMinimalStructure_le_anPower K) (anPowerOMinimalStructure_lt_anExp K)

/-- Sublevel quantifier elimination in $\mathbb{R}_{\mathrm{an},\exp}$: a subset
`S : Set (Fin n → ℝ)` is definable in `Real.anExpOMinimalStructure` if and only if it belongs to
the Boolean algebra `IsQFDefinableIn anExpLogFamily` of
$\mathcal{L}_{\mathcal{F}_{\mathrm{an},\exp,\log}}$-term sublevel sets. -/
theorem anExpOMinimalStructure_isDefinable_iff_isQFDefinableIn_anExpLog
    {n : ℕ} {S : Set (Fin n → ℝ)} :
    anExpOMinimalStructure.IsDefinable S ↔ IsQFDefinableIn anExpLogFamily S := by
  have hEq : anExpOMinimalStructure = toOMinimalStructureOfRealExpansion isOMinimal_anExpLog := by
    rw [anExpOMinimalStructure_def]
    exact vanDenDriesMacintyreMarker_anExp.2.2.1.choose_spec.choose_spec
  rw [hEq, toOMinimalStructureOfRealExpansion_isDefinable_iff]
  exact isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
    hasQuantifierElimination_anExpLog

end AnExpCorollaries

/-! ### Section 4: Base-Case and Sharpness Witnesses (under standard Lean axioms) -/

section StandardAxiomsWitnesses

/-- **Base Case (under standard Lean axioms) 1 (Exponential Level and Sublevel Sets)**: for every `c
: ℝ`, both
`{x : ℝ | Real.exp x = c}` and `{x : ℝ | Real.exp x ≤ c}` are finite unions of points and open
intervals, proved unconditionally under standard Lean axioms. -/
theorem wilkie_baseCase_exp_level_and_sublevel (c : ℝ) :
    {x : ℝ | Real.exp x = c}.IsFiniteUnionOfPointsAndIntervals ∧
    {x : ℝ | Real.exp x ≤ c}.IsFiniteUnionOfPointsAndIntervals :=
  ⟨isFiniteUnionOfPointsAndIntervals_setOf_exp_eq c,
    isFiniteUnionOfPointsAndIntervals_setOf_exp_le c⟩

/-- **Base Case (under standard Lean axioms) 2 (Khovanskii 1D Fewnomial Exponential–Affine
Intersection)**: for every
`a b : ℝ`, the exponential–linear zero locus `{x : ℝ | Real.exp x = a * x + b}` is a finite
union of points and open intervals, proved unconditionally under standard Lean axioms via Rolle's
theorem. -/
theorem wilkie_baseCase_exp_affine_intersection (a b : ℝ) :
    {x : ℝ | Real.exp x = a * x + b}.IsFiniteUnionOfPointsAndIntervals :=
  isFiniteUnionOfPointsAndIntervals_setOf_exp_eq_affine a b

/-- **Sharpness (under standard Lean axioms) Counterexample (Real vs. Imaginary Exponential)**:
replacing the real
exponential `x ↦ Real.exp x` by the imaginary-axis exponential
`x ↦ (Complex.exp (Complex.I * x)).im = Real.sin x` yields `Real.sinFunctionFamily`, which fails
both first-order o-minimality and existential definable-set elimination in Lean with standard
axioms. -/
theorem wilkie_sharpness_imaginary_exponential_sin :
    (∀ x : ℝ, (Complex.exp (Complex.I * x)).im = Real.sin x) ∧
    ¬ (realExpansion sinFunctionFamily).IsOMinimal ℝ ∧
    ¬ HasExistentialDefinableElimination sinFunctionFamily := by
  refine ⟨fun x ↦ ?_, not_isOMinimal_realExpansion_sin,
    not_hasExistentialDefinableElimination_sin⟩
  rw [mul_comm, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

end StandardAxiomsWitnesses

end Real
