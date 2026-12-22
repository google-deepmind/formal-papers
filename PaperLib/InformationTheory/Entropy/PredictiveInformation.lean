/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Predictive $\mathcal{V}$-Entropy and Predictive $\mathcal{V}$-Information

This module develops computational predictive $\mathcal{V}$-entropy and predictive
$\mathcal{V}$-information (Xu–Zhao–Song–Stewart–Ermon 2020) for families
$\mathcal{V} \subseteq (\mathrm{Option}\,\alpha \to \mathrm{PMF}\,\beta)$ of predictors satisfying
optional ignorance, including monotonicity under optional ignorance, vanishing under statistical
independence, equivalence reparameterization, universal-family recovery of discrete Shannon entropy,
conditional entropy, mutual information, and conditional mutual information on finite spaces, and
concrete separation and non-vacuity witnesses on `Bool × Bool`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.IsPredictiveFamily`: optional-ignorance closure property on predictor families
  `V : Set (Option α → PMF β)`.
* `InformationTheory.constPredictiveFamily`: the family of all input-independent predictors.
* `InformationTheory.liftSndPredictor`, `InformationTheory.ignoreFstFamily`: lifting predictors and
  restricting predictor families by ignoring the first coordinate of a product input.
* `InformationTheory.comapEquivPredictiveFamily`: pullback of a predictor family along an
  equivalence `e : α ≃ α'`.
* `InformationTheory.condPredictiveEntropy`, `InformationTheory.marginalPredictiveEntropy`,
  `InformationTheory.predictiveInfo` (and real-valued `*Real` counterparts): conditional predictive
  $\mathcal{V}$-entropy $H_{\mathcal{V}}(Y \mid X)$, marginal predictive $\mathcal{V}$-entropy
  $H_{\mathcal{V}}(Y \mid \emptyset)$, and predictive $\mathcal{V}$-information
  $I_{\mathcal{V}}(X \to Y)$.
* `InformationTheory.condPredictiveEntropyGiven`, `InformationTheory.condPredictiveInfo` (and
  real-valued `*Real` counterparts): side-conditioned predictive $\mathcal{V}$-entropy
  $H_{\mathcal{V}}(Y \mid X, W)$ and conditional predictive $\mathcal{V}$-information
  $I_{\mathcal{V}}(X \to Y \mid W)$.

## Main results

* `InformationTheory.condPredictiveEntropy_le_marginalPredictiveEntropy`,
  `InformationTheory.predictiveInfoReal_nonneg`: monotonicity and nonnegativity under optional
  ignorance.
* `InformationTheory.condPredictiveEntropyGiven_le_condPredictiveEntropy_ignoreFst`,
  `InformationTheory.condPredictiveInfoReal_nonneg`: side-conditioned monotonicity and
  nonnegativity.
* `InformationTheory.condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun_of_measurable`,
  `InformationTheory.predictiveInfo_eq_zero_of_indepFun_of_measurable`,
  `InformationTheory.predictiveInfo_eq_zero_of_indepFun`: invariance of predictive entropy and
  vanishing of predictive $\mathcal{V}$-information under independence $X \perp_P Y$.
* `InformationTheory.marginalPredictiveEntropy_comapEquiv`,
  `InformationTheory.condPredictiveEntropy_comapEquiv`,
  `InformationTheory.predictiveInfo_comapEquiv`,
  `InformationTheory.predictiveInfo_comp_equiv`: invariance under equivalence reparameterization.
* `InformationTheory.marginalPredictiveEntropy_univ_eq_shannonEntropyRVReal`,
  `InformationTheory.condPredictiveEntropy_univ_eq_condEntropyRVReal`,
  `InformationTheory.predictiveInfo_univ_eq_mutualInfoRV`,
  `InformationTheory.predictiveInfo_univ_eq_zero_iff_indepFun`,
  `InformationTheory.condPredictiveInfo_univ_eq_condMutualInfoRVReal`: recovery of classical
  discrete Shannon quantities on finite spaces for the universal family `Set.univ`.
* `InformationTheory.exists_constPredictiveFamily_predictiveInfo_zero_not_indepFun`,
  `InformationTheory.exists_bool_predictiveInfo_pos`: counterexample to the converse of independence
  vanishing under restricted families and strict positive finite witness on `Bool × Bool`.

## References

* Y. Xu, S. Zhao, J. Song, R. Stewart, and S. Ermon, *A Theory of Usable Information Under
  Computational Constraints*, International Conference on Learning Representations (ICLR), 2020,
  doi:10.48550/arxiv.2002.10689.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu Ye, Yisen Wang, et al., *Understanding the Role of
  Equivariance in Self-supervised Learning*, arXiv:2411.06508 (2024) (source licensed under CC
  BY 4.0).

## Tags

predictive information, V-entropy, V-information, optional ignorance, Shannon entropy,
mutual information, cross-entropy
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section PredictiveFamilies

variable {α α' β γ : Type*}

/-- A predictive family satisfies optional ignorance: every `P ∈ Set.range f` for `f ∈ V` is
realized as a constant predictor in `V` on both `some x` and `none`. -/
def IsPredictiveFamily (V : Set (Option α → PMF β)) : Prop :=
  ∀ f ∈ V, ∀ P ∈ Set.range f, ∃ f' ∈ V, (∀ x : α, f' (some x) = P) ∧ f' none = P

/-- Definitional unfolding of `IsPredictiveFamily`. -/
lemma isPredictiveFamily_def (V : Set (Option α → PMF β)) : IsPredictiveFamily V ↔
    ∀ f ∈ V, ∀ P ∈ Set.range f, ∃ f' ∈ V, (∀ x : α, f' (some x) = P) ∧ f' none = P := Iff.rfl

/-- Equivalent characterization: `V` contains `fun _ ↦ f o` for every `f ∈ V` and `o`. -/
@[simp, grind =] theorem isPredictiveFamily_iff (V : Set (Option α → PMF β)) :
    IsPredictiveFamily V ↔ ∀ f ∈ V, ∀ o : Option α, (fun _ : Option α ↦ f o) ∈ V := by
  refine ⟨fun hV f hf o ↦ ?_, fun hV f hf P ⟨o, ho⟩ ↦ ?_⟩
  · obtain ⟨f', hf', hsome, hnone⟩ := hV f hf (f o) ⟨o, rfl⟩
    have heq : f' = fun _ : Option α ↦ f o := funext (Option.rec hnone hsome)
    rwa [← heq]
  · refine ⟨fun _ ↦ P, ?_, fun _ ↦ rfl, rfl⟩
    rw [← ho]
    exact hV f hf o

/-- Extract a constant predictor in `V` matching `P ∈ Set.range f` for `f ∈ V`. -/
theorem IsPredictiveFamily.exists_const_of_mem {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {f : Option α → PMF β} (hf : f ∈ V) {P : PMF β}
    (hP : P ∈ Set.range f) : ∃ f' ∈ V, (∀ x : α, f' (some x) = P) ∧ f' none = P := hV f hf P hP

/-- Extract a constant predictor in `V` matching `f none` for `f ∈ V`. -/
theorem IsPredictiveFamily.exists_const_none {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {f : Option α → PMF β} (hf : f ∈ V) :
    ∃ f' ∈ V, (∀ x : α, f' (some x) = f none) ∧ f' none = f none := hV f hf (f none) ⟨none, rfl⟩

/-- Extract a constant predictor in `V` matching `f (some x)` for `f ∈ V` and `x : α`. -/
theorem IsPredictiveFamily.exists_const_some {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {f : Option α → PMF β} (hf : f ∈ V) (x : α) :
    ∃ f' ∈ V, (∀ x' : α, f' (some x') = f (some x)) ∧ f' none = f (some x) :=
  hV f hf (f (some x)) ⟨some x, rfl⟩

/-- Every `f ∈ V` and `o : Option α` yields `(fun _ ↦ f o) ∈ V` when `IsPredictiveFamily V`. -/
theorem IsPredictiveFamily.const_mem_of_mem {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {f : Option α → PMF β} (hf : f ∈ V) (o : Option α) :
    (fun _ : Option α ↦ f o) ∈ V := (isPredictiveFamily_iff V).1 hV f hf o

/-- The empty family of predictors is vacuously a predictive family. -/
theorem isPredictiveFamily_empty : IsPredictiveFamily (∅ : Set (Option α → PMF β)) := by simp

/-- The universal family `Set.univ` of all predictors `Option α → PMF β` is a predictive family. -/
theorem isPredictiveFamily_univ : IsPredictiveFamily (Set.univ : Set (Option α → PMF β)) := by simp

/-- Any singleton constant family `{fun _ ↦ p}` is a predictive family. -/
theorem isPredictiveFamily_singleton_const (p : PMF β) :
    IsPredictiveFamily ({fun _ : Option α ↦ p} : Set (Option α → PMF β)) := by simp

/-- The constant predictive family of all input-independent predictors `Option α → PMF β`. -/
def constPredictiveFamily : Set (Option α → PMF β) :=
  Set.range fun (p : PMF β) (_ : Option α) ↦ p

/-- Definitional unfolding of `constPredictiveFamily`. -/
lemma constPredictiveFamily_def : (constPredictiveFamily : Set (Option α → PMF β)) =
    Set.range fun (p : PMF β) (_ : Option α) ↦ p := by rfl

/-- Membership characterization for `constPredictiveFamily`. -/
@[simp, grind =] theorem mem_constPredictiveFamily_iff (f : Option α → PMF β) :
    f ∈ (constPredictiveFamily : Set (Option α → PMF β)) ↔ ∃ p : PMF β, f = fun _ ↦ p := by
  simp only [constPredictiveFamily, Set.mem_range, eq_comm]

/-- When `β` is nonempty, `constPredictiveFamily` is nonempty. -/
theorem constPredictiveFamily_nonempty [Nonempty β] :
    (constPredictiveFamily : Set (Option α → PMF β)).Nonempty :=
  ⟨fun _ ↦ PMF.pure (Classical.arbitrary β), (mem_constPredictiveFamily_iff _).2 ⟨_, rfl⟩⟩

/-- The constant predictive family satisfies `IsPredictiveFamily`. -/
theorem isPredictiveFamily_const :
    IsPredictiveFamily (constPredictiveFamily : Set (Option α → PMF β)) := by
  rw [isPredictiveFamily_iff]
  rintro _ ⟨p, rfl⟩ _
  exact ⟨p, rfl⟩

/-- The union of two predictive families is a predictive family. -/
theorem isPredictiveFamily_union {V₁ V₂ : Set (Option α → PMF β)}
    (h₁ : IsPredictiveFamily V₁) (h₂ : IsPredictiveFamily V₂) : IsPredictiveFamily (V₁ ∪ V₂) := by
  rw [isPredictiveFamily_iff]
  rintro f (hf | hf) o
  exacts [Or.inl (h₁.const_mem_of_mem hf o), Or.inr (h₂.const_mem_of_mem hf o)]

/-- An arbitrary indexed union of predictive families is a predictive family. -/
theorem isPredictiveFamily_iUnion {ι : Type*} {V : ι → Set (Option α → PMF β)}
    (hV : ∀ i, IsPredictiveFamily (V i)) : IsPredictiveFamily (⋃ i, V i) := by
  rw [isPredictiveFamily_iff]
  rintro f hf o
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
  exact Set.mem_iUnion.2 ⟨i, (hV i).const_mem_of_mem hi o⟩

/-- Lift `g : Option γ → PMF β` to `Option (α × γ) → PMF β` ignoring the first coordinate. -/
def liftSndPredictor (g : Option γ → PMF β) : Option (α × γ) → PMF β := g ∘ Option.map Prod.snd

/-- Definitional unfolding of `liftSndPredictor`. -/
lemma liftSndPredictor_def (g : Option γ → PMF β) :
    liftSndPredictor (α := α) g = g ∘ Option.map Prod.snd := by rfl

/-- Evaluation of `liftSndPredictor g` at `none`. -/
@[simp, grind =] lemma liftSndPredictor_none (g : Option γ → PMF β) :
    liftSndPredictor (α := α) g none = g none := by rfl

/-- Evaluation of `liftSndPredictor g` at `some p` ignores `p.1`. -/
@[simp, grind =] lemma liftSndPredictor_some (g : Option γ → PMF β) (p : α × γ) :
    liftSndPredictor g (some p) = g (some p.2) := by rfl

/-- Restrict `V : Set (Option (α × γ) → PMF β)` to `Option γ → PMF β` ignoring `α`. -/
def ignoreFstFamily (V : Set (Option (α × γ) → PMF β)) : Set (Option γ → PMF β) :=
  {g | liftSndPredictor g ∈ V}

/-- Definitional unfolding of `ignoreFstFamily`. -/
lemma ignoreFstFamily_def (V : Set (Option (α × γ) → PMF β)) :
    ignoreFstFamily V = {g | liftSndPredictor g ∈ V} := by rfl

/-- Membership characterization for `ignoreFstFamily`. -/
@[simp, grind =] theorem mem_ignoreFstFamily_iff (V : Set (Option (α × γ) → PMF β))
    (g : Option γ → PMF β) : g ∈ ignoreFstFamily V ↔ liftSndPredictor g ∈ V := Iff.rfl

/-- Restricting `Set.univ` recovers `Set.univ`. -/
@[simp] theorem ignoreFstFamily_univ :
    ignoreFstFamily (Set.univ : Set (Option (α × γ) → PMF β)) = Set.univ := by rfl

/-- When `α` is nonempty, `ignoreFstFamily V` preserves `IsPredictiveFamily`. -/
theorem IsPredictiveFamily.ignoreFstFamily [Nonempty α]
    {V : Set (Option (α × γ) → PMF β)} (hV : IsPredictiveFamily V) :
    IsPredictiveFamily (InformationTheory.ignoreFstFamily V) := by
  rw [isPredictiveFamily_iff]
  intro g hg o
  rw [mem_ignoreFstFamily_iff] at hg ⊢
  cases o with
  | none =>
      simpa [liftSndPredictor_def, Function.comp_def] using hV.const_mem_of_mem hg none
  | some w =>
      simpa [liftSndPredictor_def, Function.comp_def] using
        hV.const_mem_of_mem hg (some (Classical.arbitrary α, w))

/-- Pull back a predictive family `V : Set (Option α' → PMF β)` along `e : α ≃ α'`. -/
def comapEquivPredictiveFamily (e : α ≃ α') (V : Set (Option α' → PMF β)) :
    Set (Option α → PMF β) := {f | f ∘ Option.map e.symm ∈ V}

/-- Definitional unfolding of `comapEquivPredictiveFamily`. -/
lemma comapEquivPredictiveFamily_def (e : α ≃ α') (V : Set (Option α' → PMF β)) :
    comapEquivPredictiveFamily e V = {f | f ∘ Option.map e.symm ∈ V} := by rfl

/-- Membership characterization for `comapEquivPredictiveFamily`. -/
@[simp, grind =] theorem mem_comapEquivPredictiveFamily_iff (e : α ≃ α')
    (V : Set (Option α' → PMF β)) (f : Option α → PMF β) :
    f ∈ comapEquivPredictiveFamily e V ↔ f ∘ Option.map e.symm ∈ V := Iff.rfl

/-- Pulling back along `Equiv.refl` leaves `V` unchanged. -/
@[simp] theorem comapEquivPredictiveFamily_refl (V : Set (Option α → PMF β)) :
    comapEquivPredictiveFamily (Equiv.refl α) V = V := by
  ext f
  simp

/-- Contravariant functoriality of `comapEquivPredictiveFamily` under composition. -/
theorem comapEquivPredictiveFamily_trans {α'' : Type*} (e₁ : α ≃ α') (e₂ : α' ≃ α'')
    (V : Set (Option α'' → PMF β)) : comapEquivPredictiveFamily (e₁.trans e₂) V =
      comapEquivPredictiveFamily e₁ (comapEquivPredictiveFamily e₂ V) := by
  ext f
  simp [Function.comp_def, Option.map_map]

/-- Pulling back along `e` and then `e.symm` recovers `V`. -/
@[simp] theorem comapEquivPredictiveFamily_symm_self (e : α ≃ α')
    (V : Set (Option α → PMF β)) :
    comapEquivPredictiveFamily e (comapEquivPredictiveFamily e.symm V) = V := by
  ext f
  simp [Function.comp_def, Option.map_map]

/-- Transporting a predictive family along an equivalence preserves `IsPredictiveFamily`. -/
theorem IsPredictiveFamily.comapEquiv (e : α ≃ α') {V : Set (Option α' → PMF β)}
    (hV : IsPredictiveFamily V) : IsPredictiveFamily (comapEquivPredictiveFamily e V) := by
  rw [isPredictiveFamily_iff]
  intro f hf o
  rw [mem_comapEquivPredictiveFamily_iff] at hf ⊢
  simpa [Function.comp_def] using hV.const_mem_of_mem hf (Option.map e o)

end PredictiveFamilies

section PredictiveEntropy

variable {Ω α α' β γ : Type*} [MeasurableSpace Ω]

/-- Conditional predictive $\mathcal{V}$-entropy $H_{\mathcal{V}}(Y \mid X)$ in `[0, ∞]`. -/
def condPredictiveEntropy (V : Set (Option α → PMF β)) (Y : Ω → β) (X : Ω → α)
    (P : Measure Ω) : ℝ≥0∞ := ⨅ f ∈ V, ∫⁻ ω, (-ENNReal.log (f (some (X ω)) (Y ω))).toENNReal ∂P

/-- Definitional unfolding of `condPredictiveEntropy`. -/
lemma condPredictiveEntropy_def (V : Set (Option α → PMF β)) (Y : Ω → β) (X : Ω → α)
    (P : Measure Ω) : condPredictiveEntropy V Y X P =
      ⨅ f ∈ V, ∫⁻ ω, (-ENNReal.log (f (some (X ω)) (Y ω))).toENNReal ∂P := by rfl

/-- Marginal predictive $\mathcal{V}$-entropy $H_{\mathcal{V}}(Y \mid \emptyset)$ in `[0, ∞]`. -/
def marginalPredictiveEntropy (V : Set (Option α → PMF β)) (Y : Ω → β) (P : Measure Ω) :
    ℝ≥0∞ := ⨅ f ∈ V, ∫⁻ ω, (-ENNReal.log (f none (Y ω))).toENNReal ∂P

/-- Definitional unfolding of `marginalPredictiveEntropy`. -/
lemma marginalPredictiveEntropy_def (V : Set (Option α → PMF β)) (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy V Y P =
      ⨅ f ∈ V, ∫⁻ ω, (-ENNReal.log (f none (Y ω))).toENNReal ∂P := by rfl

/-- Predictive $\mathcal{V}$-information $I_{\mathcal{V}}(X \to Y)$ in `[0, ∞]`. -/
def predictiveInfo (V : Set (Option α → PMF β)) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    ℝ≥0∞ := marginalPredictiveEntropy V Y P - condPredictiveEntropy V Y X P

/-- Definitional unfolding of `predictiveInfo`. -/
lemma predictiveInfo_def (V : Set (Option α → PMF β)) (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfo V X Y P =
      marginalPredictiveEntropy V Y P - condPredictiveEntropy V Y X P := by rfl

/-- Real-valued conditional predictive $\mathcal{V}$-entropy via `ENNReal.toReal`. -/
def condPredictiveEntropyReal (V : Set (Option α → PMF β)) (Y : Ω → β) (X : Ω → α)
    (P : Measure Ω) : ℝ := (condPredictiveEntropy V Y X P).toReal

/-- Definitional unfolding of `condPredictiveEntropyReal`. -/
lemma condPredictiveEntropyReal_def (V : Set (Option α → PMF β)) (Y : Ω → β) (X : Ω → α)
    (P : Measure Ω) : condPredictiveEntropyReal V Y X P =
      (condPredictiveEntropy V Y X P).toReal := by rfl

/-- Real-valued marginal predictive $\mathcal{V}$-entropy via `ENNReal.toReal`. -/
def marginalPredictiveEntropyReal (V : Set (Option α → PMF β)) (Y : Ω → β)
    (P : Measure Ω) : ℝ := (marginalPredictiveEntropy V Y P).toReal

/-- Definitional unfolding of `marginalPredictiveEntropyReal`. -/
lemma marginalPredictiveEntropyReal_def (V : Set (Option α → PMF β)) (Y : Ω → β)
    (P : Measure Ω) : marginalPredictiveEntropyReal V Y P =
      (marginalPredictiveEntropy V Y P).toReal := by rfl

/-- Real-valued predictive $\mathcal{V}$-information via `Real` subtraction. -/
def predictiveInfoReal (V : Set (Option α → PMF β)) (X : Ω → α) (Y : Ω → β)
    (P : Measure Ω) : ℝ := marginalPredictiveEntropyReal V Y P - condPredictiveEntropyReal V Y X P

/-- Definitional unfolding of `predictiveInfoReal`. -/
lemma predictiveInfoReal_def (V : Set (Option α → PMF β)) (X : Ω → α) (Y : Ω → β)
    (P : Measure Ω) : predictiveInfoReal V X Y P =
      marginalPredictiveEntropyReal V Y P - condPredictiveEntropyReal V Y X P := by rfl

/-- Side-conditioned predictive $\mathcal{V}$-entropy $H_{\mathcal{V}}(Y \mid X, W)$. -/
def condPredictiveEntropyGiven (V : Set (Option (α × γ) → PMF β)) (Y : Ω → β) (X : Ω → α)
    (W : Ω → γ) (P : Measure Ω) : ℝ≥0∞ := condPredictiveEntropy V Y (fun ω ↦ (X ω, W ω)) P

/-- Definitional unfolding of `condPredictiveEntropyGiven`. -/
lemma condPredictiveEntropyGiven_def (V : Set (Option (α × γ) → PMF β)) (Y : Ω → β) (X : Ω → α)
    (W : Ω → γ) (P : Measure Ω) : condPredictiveEntropyGiven V Y X W P =
      condPredictiveEntropy V Y (fun ω ↦ (X ω, W ω)) P := by rfl

/-- Conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(X \to Y \mid W)$. -/
def condPredictiveInfo (V : Set (Option (α × γ) → PMF β)) (X : Ω → α) (Y : Ω → β)
    (W : Ω → γ) (P : Measure Ω) : ℝ≥0∞ :=
  condPredictiveEntropy (ignoreFstFamily V) Y W P - condPredictiveEntropyGiven V Y X W P

/-- Definitional unfolding of `condPredictiveInfo`. -/
lemma condPredictiveInfo_def (V : Set (Option (α × γ) → PMF β)) (X : Ω → α) (Y : Ω → β)
    (W : Ω → γ) (P : Measure Ω) : condPredictiveInfo V X Y W P =
      condPredictiveEntropy (ignoreFstFamily V) Y W P -
        condPredictiveEntropyGiven V Y X W P := by rfl

/-- Real-valued side-conditioned predictive $\mathcal{V}$-entropy via `ENNReal.toReal`. -/
def condPredictiveEntropyGivenReal (V : Set (Option (α × γ) → PMF β)) (Y : Ω → β)
    (X : Ω → α) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  (condPredictiveEntropyGiven V Y X W P).toReal

/-- Definitional unfolding of `condPredictiveEntropyGivenReal`. -/
lemma condPredictiveEntropyGivenReal_def (V : Set (Option (α × γ) → PMF β)) (Y : Ω → β)
    (X : Ω → α) (W : Ω → γ) (P : Measure Ω) : condPredictiveEntropyGivenReal V Y X W P =
      (condPredictiveEntropyGiven V Y X W P).toReal := by rfl

/-- Real-valued conditional predictive $\mathcal{V}$-information. -/
def condPredictiveInfoReal (V : Set (Option (α × γ) → PMF β)) (X : Ω → α) (Y : Ω → β)
    (W : Ω → γ) (P : Measure Ω) : ℝ :=
  condPredictiveEntropyReal (ignoreFstFamily V) Y W P - condPredictiveEntropyGivenReal V Y X W P

/-- Definitional unfolding of `condPredictiveInfoReal`. -/
lemma condPredictiveInfoReal_def (V : Set (Option (α × γ) → PMF β)) (X : Ω → α) (Y : Ω → β)
    (W : Ω → γ) (P : Measure Ω) : condPredictiveInfoReal V X Y W P =
      condPredictiveEntropyReal (ignoreFstFamily V) Y W P -
        condPredictiveEntropyGivenReal V Y X W P := by rfl

/-- Conditional predictive entropy over `∅` is `∞`. -/
@[simp] theorem condPredictiveEntropy_empty (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy (∅ : Set (Option α → PMF β)) Y X P = ∞ := by
  simp [condPredictiveEntropy_def]

/-- Marginal predictive entropy over `∅` is `∞`. -/
@[simp] theorem marginalPredictiveEntropy_empty (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy (∅ : Set (Option α → PMF β)) Y P = ∞ := by
  simp [marginalPredictiveEntropy_def]

/-- Predictive information over `∅` vanishes. -/
@[simp] theorem predictiveInfo_empty (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfo (∅ : Set (Option α → PMF β)) X Y P = 0 := by simp [predictiveInfo_def]

/-- Real-valued predictive information over `∅` vanishes. -/
@[simp] theorem predictiveInfoReal_empty (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfoReal (∅ : Set (Option α → PMF β)) X Y P = 0 := by
  simp [predictiveInfoReal_def, marginalPredictiveEntropyReal_def, condPredictiveEntropyReal_def]

/-- Each `f ∈ V` upper-bounds `condPredictiveEntropy`. -/
theorem condPredictiveEntropy_le_lintegral {V : Set (Option α → PMF β)}
    {f : Option α → PMF β} (hf : f ∈ V) (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy V Y X P ≤
      ∫⁻ ω, (-ENNReal.log (f (some (X ω)) (Y ω))).toENNReal ∂P := iInf₂_le f hf

/-- Each `f ∈ V` upper-bounds `marginalPredictiveEntropy`. -/
theorem marginalPredictiveEntropy_le_lintegral {V : Set (Option α → PMF β)}
    {f : Option α → PMF β} (hf : f ∈ V) (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy V Y P ≤ ∫⁻ ω, (-ENNReal.log (f none (Y ω))).toENNReal ∂P :=
  iInf₂_le f hf

/-- Enlarging `V` cannot increase `condPredictiveEntropy`. -/
theorem condPredictiveEntropy_antitone {V₁ V₂ : Set (Option α → PMF β)} (hsub : V₁ ⊆ V₂)
    (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy V₂ Y X P ≤ condPredictiveEntropy V₁ Y X P :=
  le_iInf₂ fun _ hf ↦ condPredictiveEntropy_le_lintegral (hsub hf) Y X P

/-- Enlarging `V` cannot increase `marginalPredictiveEntropy`. -/
theorem marginalPredictiveEntropy_antitone {V₁ V₂ : Set (Option α → PMF β)} (hsub : V₁ ⊆ V₂)
    (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy V₂ Y P ≤ marginalPredictiveEntropy V₁ Y P :=
  le_iInf₂ fun _ hf ↦ marginalPredictiveEntropy_le_lintegral (hsub hf) Y P

/-- Real-valued conditional predictive entropy is nonnegative. -/
theorem condPredictiveEntropyReal_nonneg (V : Set (Option α → PMF β)) (Y : Ω → β) (X : Ω → α)
    (P : Measure Ω) : 0 ≤ condPredictiveEntropyReal V Y X P := ENNReal.toReal_nonneg

/-- Real-valued marginal predictive entropy is nonnegative. -/
theorem marginalPredictiveEntropyReal_nonneg (V : Set (Option α → PMF β)) (Y : Ω → β)
    (P : Measure Ω) : 0 ≤ marginalPredictiveEntropyReal V Y P := ENNReal.toReal_nonneg

/-- Conditional predictive entropy under `constPredictiveFamily` equals marginal entropy. -/
theorem condPredictiveEntropy_constPredictiveFamily (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy (constPredictiveFamily : Set (Option α → PMF β)) Y X P =
      marginalPredictiveEntropy (constPredictiveFamily : Set (Option α → PMF β)) Y P := by
  refine le_antisymm ?_ ?_ <;> refine le_iInf₂ fun f hf ↦ ?_ <;>
    obtain ⟨p, rfl⟩ := (mem_constPredictiveFamily_iff f).1 hf
  exacts [condPredictiveEntropy_le_lintegral hf Y X P,
    marginalPredictiveEntropy_le_lintegral hf Y P]

/-- Predictive information under `constPredictiveFamily` always vanishes. -/
@[simp] theorem predictiveInfo_constPredictiveFamily (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfo (constPredictiveFamily : Set (Option α → PMF β)) X Y P = 0 := by
  rw [predictiveInfo_def, condPredictiveEntropy_constPredictiveFamily, tsub_self]

/-- Real-valued predictive information under `constPredictiveFamily` always vanishes. -/
@[simp] theorem predictiveInfoReal_constPredictiveFamily (X : Ω → α) (Y : Ω → β)
    (P : Measure Ω) :
    predictiveInfoReal (constPredictiveFamily : Set (Option α → PMF β)) X Y P = 0 := by
  rw [predictiveInfoReal_def, marginalPredictiveEntropyReal_def, condPredictiveEntropyReal_def,
    condPredictiveEntropy_constPredictiveFamily, sub_self]

/-- Marginal predictive entropy over `constPredictiveFamily` equals that over `Set.univ`. -/
theorem marginalPredictiveEntropy_constPredictiveFamily_eq_univ (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy (constPredictiveFamily : Set (Option α → PMF β)) Y P =
      marginalPredictiveEntropy (Set.univ : Set (Option α → PMF β)) Y P :=
  le_antisymm (le_iInf₂ fun f _ ↦
    marginalPredictiveEntropy_le_lintegral ((mem_constPredictiveFamily_iff _).2 ⟨f none, rfl⟩) Y P)
    (marginalPredictiveEntropy_antitone (Set.subset_univ _) Y P)

/-- Conditioning on a constant `fun _ ↦ c` leaves predictive entropy equal to marginal entropy. -/
theorem condPredictiveEntropy_const_left {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) (Y : Ω → β) (c : α) (P : Measure Ω) :
    condPredictiveEntropy V Y (fun _ ↦ c) P = marginalPredictiveEntropy V Y P := by
  refine le_antisymm ?_ ?_ <;> refine le_iInf₂ fun f hf ↦ ?_
  · obtain ⟨f', hf', hsome, _⟩ := hV.exists_const_none hf
    exact (condPredictiveEntropy_le_lintegral hf' Y (fun _ ↦ c) P).trans_eq (by simp [hsome c])
  · obtain ⟨f', hf', _, hnone⟩ := hV.exists_const_some hf c
    exact (marginalPredictiveEntropy_le_lintegral hf' Y P).trans_eq (by simp [hnone])

/-- Predictive information of a constant predictor variable `fun _ ↦ c` vanishes under `V`. -/
theorem predictiveInfo_const_left {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) (c : α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfo V (fun _ ↦ c) Y P = 0 := by
  rw [predictiveInfo_def, condPredictiveEntropy_const_left hV, tsub_self]

/-! ### Measurability and integral-concentration helpers -/

private lemma neg_log_toENNReal_eq_ite (r : ℝ≥0∞) :
    (-ENNReal.log r).toENNReal = if r = 0 then ∞ else ENNReal.ofReal (-Real.log r.toReal) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [ENNReal.log_zero]
  by_cases hrt : r = ∞
  · subst hrt
    simp [ENNReal.log_top]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0, ENNReal.log_pos_real hr0 hrt,
    ← EReal.coe_neg, EReal.real_coe_toENNReal]

private lemma measurable_neg_log_toENNReal :
    Measurable (fun r : ℝ≥0∞ ↦ (-ENNReal.log r).toENNReal) := by
  rw [show (fun r : ℝ≥0∞ ↦ (-ENNReal.log r).toENNReal) =
      fun r ↦ if r = 0 then ∞ else ENNReal.ofReal (-Real.log r.toReal) from
      funext neg_log_toENNReal_eq_ite]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ENNReal.measurable_toReal).neg)

private lemma measurable_pmf_of_measurableSingletonClass {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF β) : Measurable (p : β → ℝ≥0∞) := by
  intro B _
  by_cases h0 : (0 : ℝ≥0∞) ∈ B
  · rw [← MeasurableSet.compl_iff, ← Set.preimage_compl]
    exact (p.support_countable.mono fun y hy ↦ by
      rw [PMF.mem_support_iff]
      intro hpy
      exact hy (by simp [hpy, h0])).measurableSet
  · exact (p.support_countable.mono fun y hy ↦ by
      rw [PMF.mem_support_iff]
      intro hpy
      exact h0 (by simpa [hpy] using hy)).measurableSet

private lemma measurable_eval_some_of_countable {α β : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : Option α → PMF β) :
    Measurable (fun z : α × β ↦ f (some z.1) z.2) := by
  intro B hB
  rw [show ((fun z : α × β ↦ f (some z.1) z.2) ⁻¹' B) =
      ⋃ x : α, ({x} : Set α) ×ˢ ((f (some x)) ⁻¹' B) by
    ext ⟨x', y⟩
    simp]
  exact MeasurableSet.iUnion fun x ↦
    (measurableSet_singleton x).prod ((measurable_pmf_of_measurableSingletonClass _) hB)

private lemma exists_apply_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    ∃ x : α, φ x ≤ ∫⁻ y, φ y ∂μ := by
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  by_contra h
  push Not at h
  -- Step 1: Cover `α` by measurable superlevel sets exceeding `c := ∫⁻ φ ∂μ` by `1 / (n + 1)`.
  let c : ℝ≥0∞ := ∫⁻ y, φ y ∂μ
  have hc_top : c ≠ ∞ := ne_top_of_lt (h (Classical.arbitrary α))
  let A : ℕ → Set α := fun n ↦ {x | c + ((n : ℝ≥0∞) + 1)⁻¹ ≤ φ x}
  have hA : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ measurableSet_le measurable_const hφ
  have hunion : (⋃ n : ℕ, A n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq]
    by_cases hφ_top : φ x = ∞
    · exact ⟨0, by rw [hφ_top]; exact le_top⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (ENNReal.toReal_strict_mono hφ_top (h x)))
    refine ⟨n, ?_⟩
    have hcast : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_cast
    rw [hcast, ← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity), ← ENNReal.ofReal_toReal hφ_top, ENNReal.ofReal_le_ofReal_iff
      ENNReal.toReal_nonneg]
    linarith
  -- Step 2: By countable subadditivity on a probability space, some `A n` has positive measure.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ (A n) := by
    by_contra h0
    push Not at h0
    have hnull := measure_iUnion_null fun n ↦ le_antisymm (h0 n) zero_le
    rw [hunion, measure_univ] at hnull
    exact one_ne_zero hnull
  -- Step 3: Splitting the integral over `A n` and `(A n)ᶜ` yields the contradiction `c < c`.
  have h1 : (c + ((n : ℝ≥0∞) + 1)⁻¹) * μ (A n) ≤ ∫⁻ y in A n, φ y ∂μ :=
    (setLIntegral_const (A n) _).symm.trans_le (setLIntegral_mono' (hA n) fun _ hy ↦ hy)
  have h2 : c * μ (A n)ᶜ ≤ ∫⁻ y in (A n)ᶜ, φ y ∂μ :=
    (setLIntegral_const (A n)ᶜ c).symm.trans_le (setLIntegral_mono' (hA n).compl fun y _ ↦ (h y).le)
  have hsum : (c + ((n : ℝ≥0∞) + 1)⁻¹) * μ (A n) + c * μ (A n)ᶜ =
      c + ((n : ℝ≥0∞) + 1)⁻¹ * μ (A n) := by
    rw [add_mul, add_assoc, add_comm (((n : ℝ≥0∞) + 1)⁻¹ * μ (A n)), ← add_assoc, ← mul_add,
      measure_add_measure_compl (hA n), measure_univ, mul_one]
  exact (ENNReal.lt_add_right hc_top (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (by simp))
    hn.ne').ne').not_ge (hsum.symm.trans_le ((add_le_add h1 h2).trans_eq
      (lintegral_add_compl φ (hA n))))

/-! ### Fundamental properties of predictive entropy and predictive information -/

/-- Monotonicity under optional ignorance: $H_{\mathcal{V}}(Y \mid X) \le H_{\mathcal{V}}(Y \mid
\emptyset)$ for every predictive family $\mathcal{V}$. -/
theorem condPredictiveEntropy_le_marginalPredictiveEntropy {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy V Y X P ≤ marginalPredictiveEntropy V Y P := by
  refine le_iInf₂ fun f hf ↦ ?_
  obtain ⟨f', hf', hsome, _⟩ := hV.exists_const_none hf
  exact (condPredictiveEntropy_le_lintegral hf' Y X P).trans_eq (by simp [hsome])

/-- Real-valued monotonicity under optional ignorance when marginal entropy is finite. -/
theorem condPredictiveEntropyReal_le_marginalPredictiveEntropyReal {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) (Y : Ω → β) (X : Ω → α) (P : Measure Ω)
    (hmarg : marginalPredictiveEntropy V Y P ≠ ∞) :
    condPredictiveEntropyReal V Y X P ≤ marginalPredictiveEntropyReal V Y P :=
  ENNReal.toReal_mono hmarg (condPredictiveEntropy_le_marginalPredictiveEntropy hV Y X P)

/-- Real-valued predictive $\mathcal{V}$-information is nonnegative when marginal entropy is
finite. -/
theorem predictiveInfoReal_nonneg {V : Set (Option α → PMF β)} (hV : IsPredictiveFamily V)
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (hmarg : marginalPredictiveEntropy V Y P ≠ ∞) :
    0 ≤ predictiveInfoReal V X Y P :=
  sub_nonneg.2 (condPredictiveEntropyReal_le_marginalPredictiveEntropyReal hV Y X P hmarg)

/-- Conversion between `(predictiveInfo V X Y P).toReal` and `predictiveInfoReal V X Y P`. -/
theorem toReal_predictiveInfo_eq {V : Set (Option α → PMF β)} (hV : IsPredictiveFamily V)
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (hmarg : marginalPredictiveEntropy V Y P ≠ ∞) :
    (predictiveInfo V X Y P).toReal = predictiveInfoReal V X Y P := by
  rw [predictiveInfo_def, predictiveInfoReal_def, marginalPredictiveEntropyReal_def,
    condPredictiveEntropyReal_def,
    ENNReal.toReal_sub_of_le (condPredictiveEntropy_le_marginalPredictiveEntropy hV Y X P) hmarg]

/-- Extended predictive information equals `ENNReal.ofReal (predictiveInfoReal V X Y P)` when
marginal predictive entropy is finite. -/
theorem predictiveInfo_eq_ofReal_predictiveInfoReal {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    (hmarg : marginalPredictiveEntropy V Y P ≠ ∞) :
    predictiveInfo V X Y P = ENNReal.ofReal (predictiveInfoReal V X Y P) := by
  rw [← toReal_predictiveInfo_eq hV X Y P hmarg]
  exact (ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top hmarg (by rw [predictiveInfo_def]; exact tsub_le_self))).symm

/-- Side-conditioned monotonicity: conditioning on $(X, W)$ under $\mathcal{V}$ cannot exceed
conditioning on $W$ under `ignoreFstFamily V`. -/
theorem condPredictiveEntropyGiven_le_condPredictiveEntropy_ignoreFst
    (V : Set (Option (α × γ) → PMF β)) (Y : Ω → β) (X : Ω → α) (W : Ω → γ) (P : Measure Ω) :
    condPredictiveEntropyGiven V Y X W P ≤ condPredictiveEntropy (ignoreFstFamily V) Y W P :=
  le_iInf₂ fun _ hg ↦
    condPredictiveEntropy_le_lintegral ((mem_ignoreFstFamily_iff V _).1 hg)
      Y (fun ω ↦ (X ω, W ω)) P

/-- Real-valued conditional predictive information is nonnegative when
`condPredictiveEntropy (ignoreFstFamily V) Y W P ≠ ∞`. -/
theorem condPredictiveInfoReal_nonneg (V : Set (Option (α × γ) → PMF β)) (X : Ω → α)
    (Y : Ω → β) (W : Ω → γ) (P : Measure Ω)
    (hmarg : condPredictiveEntropy (ignoreFstFamily V) Y W P ≠ ∞) :
    0 ≤ condPredictiveInfoReal V X Y W P :=
  sub_nonneg.2 <| ENNReal.toReal_mono hmarg
    (condPredictiveEntropyGiven_le_condPredictiveEntropy_ignoreFst V Y X W P)

/-- Conversion between `(condPredictiveInfo V X Y W P).toReal` and `condPredictiveInfoReal`. -/
theorem toReal_condPredictiveInfo_eq (V : Set (Option (α × γ) → PMF β)) (X : Ω → α)
    (Y : Ω → β) (W : Ω → γ) (P : Measure Ω)
    (hmarg : condPredictiveEntropy (ignoreFstFamily V) Y W P ≠ ∞) :
    (condPredictiveInfo V X Y W P).toReal = condPredictiveInfoReal V X Y W P := by
  rw [condPredictiveInfo_def, condPredictiveInfoReal_def, condPredictiveEntropyReal_def,
    condPredictiveEntropyGivenReal_def, ENNReal.toReal_sub_of_le
      (condPredictiveEntropyGiven_le_condPredictiveEntropy_ignoreFst V Y X W P) hmarg]

/-- Independence invariance for general jointly measurable predictive families: $X \perp_P Y$
implies $H_{\mathcal{V}}(Y \mid X) = H_{\mathcal{V}}(Y \mid \emptyset)$. -/
theorem condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun_of_measurable
    [MeasurableSpace α] [MeasurableSpace β] {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : ∀ f ∈ V, Measurable (fun z : α × β ↦ f (some z.1) z.2))
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : X ⟂ᵢ[P] Y) :
    condPredictiveEntropy V Y X P = marginalPredictiveEntropy V Y P := by
  refine le_antisymm (condPredictiveEntropy_le_marginalPredictiveEntropy hV Y X P)
    (le_iInf₂ fun f hf ↦ ?_)
  -- Step 1: Rewrite the expected log-loss as an iterated integral using independence and Tonelli.
  let g : α × β → ℝ≥0∞ := fun z ↦ (-ENNReal.log (f (some z.1) z.2)).toENNReal
  have hg : Measurable g := measurable_neg_log_toENNReal.comp (hmeas f hf)
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have htonelli : (∫⁻ ω, g (X ω, Y ω) ∂P) = ∫⁻ x, (∫⁻ y, g (x, y) ∂(P.map Y)) ∂(P.map X) := by
    rw [← lintegral_map' hg.aemeasurable (hX.prodMk hY),
      (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hind]
    exact lintegral_prod g hg.aemeasurable
  -- Step 2: Pick `x₀` whose slice integral is at most the average, then apply optional ignorance
  -- to `f (some x₀)`.
  have hφ : Measurable (fun x : α ↦ ∫⁻ y, g (x, y) ∂(P.map Y)) := hg.lintegral_prod_right'
  obtain ⟨x₀, hx₀⟩ := exists_apply_le_lintegral (P.map X) hφ
  have hy_eq : (∫⁻ y, g (x₀, y) ∂(P.map Y)) = ∫⁻ ω, g (x₀, Y ω) ∂P :=
    lintegral_map' (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable hY
  obtain ⟨f', hf', _, hnone⟩ := hV.exists_const_some hf x₀
  calc marginalPredictiveEntropy V Y P
      ≤ ∫⁻ ω, (-ENNReal.log (f' none (Y ω))).toENNReal ∂P :=
        marginalPredictiveEntropy_le_lintegral hf' Y P
    _ = ∫⁻ y, g (x₀, y) ∂(P.map Y) := by simp only [g, hnone, hy_eq]
    _ ≤ ∫⁻ x, (∫⁻ y, g (x, y) ∂(P.map Y)) ∂(P.map X) := hx₀
    _ = ∫⁻ ω, (-ENNReal.log (f (some (X ω)) (Y ω))).toENNReal ∂P := htonelli.symm

/-- Independence vanishing for general jointly measurable predictive families:
$I_{\mathcal{V}}(X \to Y) = 0$. -/
theorem predictiveInfo_eq_zero_of_indepFun_of_measurable [MeasurableSpace α] [MeasurableSpace β]
    {V : Set (Option α → PMF β)} (hV : IsPredictiveFamily V) {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ f ∈ V, Measurable (fun z : α × β ↦ f (some z.1) z.2))
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : X ⟂ᵢ[P] Y) :
    predictiveInfo V X Y P = 0 := by
  rw [predictiveInfo_def,
    condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun_of_measurable hV hmeas hX hY
      hind,
    tsub_self]

/-- Independence invariance on countable measurable singleton spaces. -/
theorem condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : X ⟂ᵢ[P] Y) : condPredictiveEntropy V Y X P = marginalPredictiveEntropy V Y P :=
  condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun_of_measurable
    hV (fun f _ ↦ measurable_eval_some_of_countable f) hX hY hind

/-- Independence vanishing on countable measurable singleton spaces:
$I_{\mathcal{V}}(X \to Y) = 0$. -/
theorem predictiveInfo_eq_zero_of_indepFun
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : X ⟂ᵢ[P] Y) : predictiveInfo V X Y P = 0 := by
  rw [predictiveInfo_def,
    condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun hV hX hY hind, tsub_self]

/-- Real-valued independence vanishing of predictive $\mathcal{V}$-information. -/
theorem predictiveInfoReal_eq_zero_of_indepFun
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {V : Set (Option α → PMF β)}
    (hV : IsPredictiveFamily V) {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : X ⟂ᵢ[P] Y) : predictiveInfoReal V X Y P = 0 := by
  rw [predictiveInfoReal_def, marginalPredictiveEntropyReal_def, condPredictiveEntropyReal_def,
    condPredictiveEntropy_eq_marginalPredictiveEntropy_of_indepFun hV hX hY hind, sub_self]

/-- Marginal predictive entropy is invariant under equivalence pullback. -/
theorem marginalPredictiveEntropy_comapEquiv (e : α ≃ α') (V : Set (Option α' → PMF β))
    (Y : Ω → β) (P : Measure Ω) :
    marginalPredictiveEntropy (comapEquivPredictiveFamily e V) Y P =
      marginalPredictiveEntropy V Y P := by
  refine le_antisymm (le_iInf₂ fun f' hf' ↦ ?_) (le_iInf₂ fun f hf ↦ ?_)
  · have hf : (f' ∘ Option.map e) ∈ comapEquivPredictiveFamily e V := by
      rw [mem_comapEquivPredictiveFamily_iff]
      simpa [Function.comp_def, Option.map_map] using hf'
    exact marginalPredictiveEntropy_le_lintegral hf Y P
  · exact marginalPredictiveEntropy_le_lintegral
      ((mem_comapEquivPredictiveFamily_iff e V f).1 hf) Y P

/-- Conditional predictive entropy commutes with equivalence pullback and `e ∘ X`. -/
theorem condPredictiveEntropy_comapEquiv (e : α ≃ α') (V : Set (Option α' → PMF β))
    (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy (comapEquivPredictiveFamily e V) Y X P =
      condPredictiveEntropy V Y (e ∘ X) P := by
  refine le_antisymm (le_iInf₂ fun f' hf' ↦ ?_) (le_iInf₂ fun f hf ↦ ?_)
  · have hf : (f' ∘ Option.map e) ∈ comapEquivPredictiveFamily e V := by
      rw [mem_comapEquivPredictiveFamily_iff]
      simpa [Function.comp_def, Option.map_map] using hf'
    exact condPredictiveEntropy_le_lintegral hf Y X P
  · exact (condPredictiveEntropy_le_lintegral
      ((mem_comapEquivPredictiveFamily_iff e V f).1 hf) Y (e ∘ X) P).trans_eq (by simp)

/-- Predictive $\mathcal{V}$-information is invariant under equivalence pullback. -/
theorem predictiveInfo_comapEquiv (e : α ≃ α') (V : Set (Option α' → PMF β))
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfo (comapEquivPredictiveFamily e V) X Y P = predictiveInfo V (e ∘ X) Y P := by
  simp [predictiveInfo_def, marginalPredictiveEntropy_comapEquiv, condPredictiveEntropy_comapEquiv]

/-- Real-valued predictive $\mathcal{V}$-information is invariant under equivalence pullback. -/
theorem predictiveInfoReal_comapEquiv (e : α ≃ α') (V : Set (Option α' → PMF β))
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfoReal (comapEquivPredictiveFamily e V) X Y P =
      predictiveInfoReal V (e ∘ X) Y P := by
  simp [predictiveInfoReal_def, marginalPredictiveEntropyReal_def, condPredictiveEntropyReal_def,
    marginalPredictiveEntropy_comapEquiv, condPredictiveEntropy_comapEquiv]

/-- Forward equivalence transport leaves conditional predictive entropy invariant. -/
theorem condPredictiveEntropy_comp_equiv (e : α ≃ α') (V : Set (Option α → PMF β))
    (Y : Ω → β) (X : Ω → α) (P : Measure Ω) :
    condPredictiveEntropy (comapEquivPredictiveFamily e.symm V) Y (e ∘ X) P =
      condPredictiveEntropy V Y X P := by
  simpa using (condPredictiveEntropy_comapEquiv e (comapEquivPredictiveFamily e.symm V) Y X P).symm

/-- Forward equivalence transport leaves predictive $\mathcal{V}$-information invariant. -/
theorem predictiveInfo_comp_equiv (e : α ≃ α') (V : Set (Option α → PMF β))
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    predictiveInfo (comapEquivPredictiveFamily e.symm V) (e ∘ X) Y P =
      predictiveInfo V X Y P := by
  simpa using (predictiveInfo_comapEquiv e (comapEquivPredictiveFamily e.symm V) X Y P).symm

/-! ### Universal family recovery -/

private lemma lintegral_fintype_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (φ : X → ℝ≥0∞) :
    ∫⁻ x, φ x ∂μ = ∑ x : X, μ {x} * φ x := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma lintegral_crossEntropy_eq_pmfCrossEntropy [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (q : PMF β) :
    (∫⁻ ω, (-ENNReal.log (q (Y ω))).toENNReal ∂P) = pmfCrossEntropy (P.map Y).toPMF q := by
  have : Fintype β := Fintype.ofFinite β
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hmeas : Measurable (fun y : β ↦ (-ENNReal.log (q y)).toENNReal) :=
    measurable_neg_log_toENNReal.comp (measurable_pmf_of_measurableSingletonClass q)
  rw [← lintegral_map' hmeas.aemeasurable hY, lintegral_fintype_singleton, pmfCrossEntropy_def,
    tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Measure.toPMF_apply]

private def condFiberPMF [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (β × α)) [IsProbabilityMeasure ρ] (x : α) (hx : ρ.snd {x} ≠ 0) : PMF β :=
  PMF.ofFintype (fun y ↦ ρ {(y, x)} * (ρ.snd {x})⁻¹) (by
    have hsum : ∑ y : β, ρ {(y, x)} = ρ.snd {x} := by
      rw [Measure.snd_apply (measurableSet_singleton x), show Prod.snd ⁻¹' ({x} : Set α) =
        ((Finset.univ ×ˢ ({x} : Finset α) : Finset (β × α)) : Set (β × α)) by
          ext ⟨_, _⟩
          simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]
    rw [← Finset.sum_mul, hsum, ENNReal.mul_inv_cancel hx (measure_ne_top _ _)])

private lemma condFiberPMF_apply [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (β × α)) [IsProbabilityMeasure ρ] (x : α) (hx : ρ.snd {x} ≠ 0) (y : β) :
    condFiberPMF ρ x hx y = ρ {(y, x)} * (ρ.snd {x})⁻¹ := PMF.ofFintype_apply _ _

private lemma measure_singleton_pair_le_snd [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (ρ : Measure (β × α)) (y : β) (x : α) : ρ {(y, x)} ≤ ρ.snd {x} := by
  rw [Measure.snd_apply (measurableSet_singleton x)]
  exact measure_mono fun z hz ↦ by
    simp only [Set.mem_singleton_iff] at hz
    simp [hz]

private lemma lintegral_cond_eq_sum_pmfCrossEntropy [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {Y : Ω → β} {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    (f : Option α → PMF β) : let ρ := P.map fun ω ↦ (Y ω, X ω)
    (∫⁻ ω, (-ENNReal.log (f (some (X ω)) (Y ω))).toENNReal ∂P) = ∑ x : α,
      if hx : ρ.snd {x} ≠ 0 then ρ.snd {x} * pmfCrossEntropy (condFiberPMF ρ x hx) (f (some x))
      else 0 := by
  intro ρ
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hX)).mpr inferInstance
  have hmeas : Measurable (fun z : β × α ↦ (-ENNReal.log (f (some z.2) z.1)).toENNReal) :=
    measurable_neg_log_toENNReal.comp ((measurable_eval_some_of_countable f).comp measurable_swap)
  rw [← lintegral_map' hmeas.aemeasurable (hY.prodMk hX), lintegral_fintype_singleton,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ρ.snd {x} = 0
  · rw [dite_eq_right (not_not.2 hx)]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [le_antisymm ((measure_singleton_pair_le_snd ρ y x).trans_eq hx) zero_le, zero_mul]
  · rw [dite_eq_left hx, pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change ρ {(y, x)} * _ = ρ.snd {x} * (condFiberPMF ρ x hx y * _)
    rw [condFiberPMF_apply, ← mul_assoc (ρ.snd {x}), mul_comm (ρ {(y, x)}) (ρ.snd {x})⁻¹,
      ← mul_assoc (ρ.snd {x}), ENNReal.mul_inv_cancel hx (measure_ne_top _ _), one_mul]

private lemma ofReal_condEntropyReal_eq_sum_pmfShannonEntropy [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (ρ : Measure (β × α)) [IsProbabilityMeasure ρ] :
    ENNReal.ofReal (condEntropyReal ρ) = ∑ x : α,
      if hx : ρ.snd {x} ≠ 0 then ρ.snd {x} * pmfShannonEntropy (condFiberPMF ρ x hx) else 0 := by
  -- Step 1: Identify each real fiber contribution with `ρ.snd.real {x} * H(condFiberPMF ρ x)`.
  have hterm : ∀ x : α,
      (∑ y : β, ρ.real {(y, x)} * Real.log (ρ.snd.real {x} / ρ.real {(y, x)})) =
        if hx : ρ.snd {x} ≠ 0 then
          ρ.snd.real {x} * pmfShannonEntropyReal (condFiberPMF ρ x hx) else 0 := fun x ↦ by
    by_cases hx : ρ.snd {x} = 0
    · rw [dite_eq_right (not_not.2 hx)]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [show ρ.real {(y, x)} = 0 by
        rw [Measure.real,
          le_antisymm ((measure_singleton_pair_le_snd ρ y x).trans_eq hx) zero_le,
          ENNReal.toReal_zero]]
    · rw [dite_eq_left hx, pmfShannonEntropyReal_def, Finset.mul_sum]
      have hx_pos : 0 < ρ.snd.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show (condFiberPMF ρ x hx y).toReal = ρ.real {(y, x)} / ρ.snd.real {x} by
        simp [condFiberPMF_apply, ENNReal.toReal_mul, Measure.real, div_eq_mul_inv], Real.negMulLog]
      by_cases hyx : ρ.real {(y, x)} = 0
      · simp [hyx]
      · rw [Real.log_div hyx hx_pos.ne', Real.log_div hx_pos.ne' hyx]
        have hx_ne := hx_pos.ne'
        field_simp
        ring
  -- Step 2: Push `ENNReal.ofReal` inside the nonnegative finite sum over `x : α`.
  rw [condEntropyReal_def, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by
    rw [hterm x]
    split_ifs
    exacts [mul_nonneg measureReal_nonneg (pmfShannonEntropyReal_nonneg _), le_rfl]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hterm x]
  split_ifs with hx
  · rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _), pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  · simp

/-- Universal family marginal recovery: over `Set.univ` on finite spaces, marginal predictive
entropy equals `ENNReal.ofReal (shannonEntropyRVReal Y P)`. -/
theorem marginalPredictiveEntropy_univ_eq_shannonEntropyRVReal [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    marginalPredictiveEntropy (Set.univ : Set (Option α → PMF β)) Y P =
      ENNReal.ofReal (shannonEntropyRVReal Y P) := by
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hopt : marginalPredictiveEntropy (Set.univ : Set (Option α → PMF β)) Y P =
      pmfShannonEntropy (P.map Y).toPMF := by
    refine le_antisymm ((marginalPredictiveEntropy_le_lintegral
        (Set.mem_univ (fun _ ↦ (P.map Y).toPMF)) Y P).trans_eq
        (by rw [lintegral_crossEntropy_eq_pmfCrossEntropy hY, pmfCrossEntropy_self]))
      (le_iInf₂ fun f _ ↦ ?_)
    rw [lintegral_crossEntropy_eq_pmfCrossEntropy hY]
    exact pmfShannonEntropy_le_pmfCrossEntropy (P.map Y).toPMF (f none)
  rw [hopt, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, shannonEntropyRVReal_def,
    ← shannonEntropyReal_toMeasure, (P.map Y).toPMF_toMeasure]

/-- Real-valued universal family marginal recovery. -/
theorem marginalPredictiveEntropyReal_univ_eq_shannonEntropyRVReal [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    marginalPredictiveEntropyReal (Set.univ : Set (Option α → PMF β)) Y P =
      shannonEntropyRVReal Y P := by
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  rw [marginalPredictiveEntropyReal_def, marginalPredictiveEntropy_univ_eq_shannonEntropyRVReal hY,
    ENNReal.toReal_ofReal (by rw [shannonEntropyRVReal_def]; exact shannonEntropyReal_nonneg _)]

/-- Universal family conditional recovery: over `Set.univ` on finite spaces, conditional predictive
entropy equals `ENNReal.ofReal (condEntropyRVReal Y X P)`. -/
theorem condPredictiveEntropy_univ_eq_condEntropyRVReal [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {Y : Ω → β} {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hX : AEMeasurable X P) :
    condPredictiveEntropy (Set.univ : Set (Option α → PMF β)) Y X P =
      ENNReal.ofReal (condEntropyRVReal Y X P) := by
  let ρ := P.map fun ω ↦ (Y ω, X ω)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hY.prodMk hX)).mpr ‹_›
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  -- Step 1: Construct the Bayes-optimal predictor `f₀` matching the conditional fiber PMF on
  -- positive-mass fibers of `ρ.snd`.
  let ω₀ : Ω := Classical.arbitrary Ω
  let f₀ : Option α → PMF β
    | none => PMF.pure (Y ω₀)
    | some x => if hx : ρ.snd {x} ≠ 0 then condFiberPMF ρ x hx else PMF.pure (Y ω₀)
  -- Step 2: Match the infimum over `Set.univ` with the weighted sum of fiber Shannon entropies via
  -- Gibbs' inequality (`pmfShannonEntropy_le_pmfCrossEntropy`).
  have hopt : condPredictiveEntropy (Set.univ : Set (Option α → PMF β)) Y X P = ∑ x : α,
      if hx : ρ.snd {x} ≠ 0 then ρ.snd {x} * pmfShannonEntropy (condFiberPMF ρ x hx) else 0 := by
    refine le_antisymm ((condPredictiveEntropy_le_lintegral (Set.mem_univ f₀) Y X P).trans_eq ?_)
      (le_iInf₂ fun f _ ↦ ?_)
    · rw [lintegral_cond_eq_sum_pmfCrossEntropy hY hX f₀]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · dsimp only [f₀]
        rw [dite_eq_left hx, pmfCrossEntropy_self]
      · rfl
    · rw [lintegral_cond_eq_sum_pmfCrossEntropy hY hX f]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hx
      · change ρ.snd {x} * pmfShannonEntropy _ ≤ ρ.snd {x} * pmfCrossEntropy _ _
        gcongr
        exact pmfShannonEntropy_le_pmfCrossEntropy _ _
      · exact le_rfl
  rw [hopt, condEntropyRVReal_def, ← ofReal_condEntropyReal_eq_sum_pmfShannonEntropy ρ]

/-- Real-valued universal family conditional recovery. -/
theorem condPredictiveEntropyReal_univ_eq_condEntropyRVReal [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {Y : Ω → β} {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hX : AEMeasurable X P) :
    condPredictiveEntropyReal (Set.univ : Set (Option α → PMF β)) Y X P =
      condEntropyRVReal Y X P := by
  rw [condPredictiveEntropyReal_def, condPredictiveEntropy_univ_eq_condEntropyRVReal hY hX,
    ENNReal.toReal_ofReal (condEntropyRVReal_nonneg Y X P)]

/-- Universal family mutual-information recovery: over `Set.univ` on finite spaces, predictive
$\mathcal{V}$-information equals `mutualInfoRV X Y P`. -/
theorem predictiveInfo_univ_eq_mutualInfoRV [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    predictiveInfo (Set.univ : Set (Option α → PMF β)) X Y P = mutualInfoRV X Y P := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [predictiveInfo_def, marginalPredictiveEntropy_univ_eq_shannonEntropyRVReal hY,
    condPredictiveEntropy_univ_eq_condEntropyRVReal hY hX,
    ← ENNReal.ofReal_sub _ (condEntropyRVReal_nonneg Y X P),
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX,
    mutualInfoRV_comm hY hX, ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype X Y P)]

/-- Real-valued universal family mutual-information recovery. -/
theorem predictiveInfoReal_univ_eq_toReal_mutualInfoRV [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    predictiveInfoReal (Set.univ : Set (Option α → PMF β)) X Y P =
      (mutualInfoRV X Y P).toReal := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [predictiveInfoReal_def, marginalPredictiveEntropyReal_univ_eq_shannonEntropyRVReal hY,
    condPredictiveEntropyReal_univ_eq_condEntropyRVReal hY hX,
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX, mutualInfoRV_comm hY hX]

/-- Universal family independence characterization: over `Set.univ`, predictive information
vanishes if and only if $X \perp_P Y$. -/
theorem predictiveInfo_univ_eq_zero_iff_indepFun [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    predictiveInfo (Set.univ : Set (Option α → PMF β)) X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [predictiveInfo_univ_eq_mutualInfoRV hX hY, mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- Real-valued independence characterization for `Set.univ`. -/
theorem predictiveInfoReal_univ_eq_zero_iff_indepFun [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    predictiveInfoReal (Set.univ : Set (Option α → PMF β)) X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [predictiveInfoReal_univ_eq_toReal_mutualInfoRV hX hY, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype X Y P), mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- Universal family recovery for side-conditioned predictive entropy. -/
theorem condPredictiveEntropyGiven_univ_eq_condEntropyRVReal [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Y : Ω → β} {X : Ω → α} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hW : AEMeasurable W P) :
    condPredictiveEntropyGiven (Set.univ : Set (Option (α × γ) → PMF β)) Y X W P =
      ENNReal.ofReal (condEntropyRVReal Y (fun ω ↦ (X ω, W ω)) P) :=
  condPredictiveEntropy_univ_eq_condEntropyRVReal hY (hX.prodMk hW)

/-- Universal family conditional mutual-information recovery. -/
theorem condPredictiveInfo_univ_eq_condMutualInfoRVReal [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P) :
    condPredictiveInfo (Set.univ : Set (Option (α × γ) → PMF β)) X Y W P =
      ENNReal.ofReal (condMutualInfoRVReal X Y W P) := by
  rw [condPredictiveInfo_def, ignoreFstFamily_univ,
    condPredictiveEntropy_univ_eq_condEntropyRVReal hY hW,
    condPredictiveEntropyGiven_univ_eq_condEntropyRVReal hY hX hW,
    ← ENNReal.ofReal_sub _ (condEntropyRVReal_nonneg _ _ _),
    ← condMutualInfoRVReal_eq_cond_sub hY hX hW, condMutualInfoRVReal_comm hY hX hW]

/-- Real-valued universal family conditional mutual-information recovery. -/
theorem condPredictiveInfoReal_univ_eq_condMutualInfoRVReal [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P) :
    condPredictiveInfoReal (Set.univ : Set (Option (α × γ) → PMF β)) X Y W P =
      condMutualInfoRVReal X Y W P := by
  rw [condPredictiveInfoReal_def, ignoreFstFamily_univ, condPredictiveEntropyReal_def,
    condPredictiveEntropyGivenReal_def, condPredictiveEntropy_univ_eq_condEntropyRVReal hY hW,
    condPredictiveEntropyGiven_univ_eq_condEntropyRVReal hY hX hW,
    ENNReal.toReal_ofReal (condEntropyRVReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (condEntropyRVReal_nonneg _ _ _),
    ← condMutualInfoRVReal_eq_cond_sub hY hX hW, condMutualInfoRVReal_comm hY hX hW]

/-! ### Non-vacuity witnesses and converse counterexample -/

private lemma mutualInfoRV_diagonalBoolMeasure :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd diagonalBoolMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfoRV_def, show diagonalBoolMeasure.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) =
    diagonalBoolMeasure from Measure.map_id, mutualInfo_diagonalBoolMeasure]

/-- Counterexample to the converse of independence vanishing: under `diagonalBoolMeasure`,
`Prod.fst` and `Prod.snd` are strongly dependent, yet under `constPredictiveFamily` marginal
predictive entropy is finite (`log 2`) and predictive information vanishes. -/
theorem exists_constPredictiveFamily_predictiveInfo_zero_not_indepFun :
    ∃ (P : Measure (Bool × Bool)) (X Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
        IsPredictiveFamily (constPredictiveFamily : Set (Option Bool → PMF Bool)) ∧
        (constPredictiveFamily : Set (Option Bool → PMF Bool)).Nonempty ∧
        marginalPredictiveEntropy (constPredictiveFamily : Set (Option Bool → PMF Bool)) Y P ≠ ∞ ∧
        predictiveInfo (constPredictiveFamily : Set (Option Bool → PMF Bool)) X Y P = 0 ∧
        predictiveInfoReal (constPredictiveFamily : Set (Option Bool → PMF Bool)) X Y P = 0 ∧
        ¬ X ⟂ᵢ[P] Y := by
  refine ⟨diagonalBoolMeasure, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd,
    isPredictiveFamily_const, constPredictiveFamily_nonempty, ?_,
    predictiveInfo_constPredictiveFamily _ _ _, predictiveInfoReal_constPredictiveFamily _ _ _,
    fun hind ↦ ?_⟩
  · rw [marginalPredictiveEntropy_constPredictiveFamily_eq_univ,
      marginalPredictiveEntropy_univ_eq_shannonEntropyRVReal measurable_snd.aemeasurable]
    exact ENNReal.ofReal_ne_top
  · have hmi0 := (mutualInfoRV_eq_zero_iff_indepFun
      measurable_fst.aemeasurable measurable_snd.aemeasurable).2 hind
    rw [mutualInfoRV_diagonalBoolMeasure] at hmi0
    exact (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne' hmi0

/-- Non-vacuity positive witness: under `diagonalBoolMeasure` and `Set.univ`, predictive
information is strictly positive and finite (`log 2`). -/
theorem exists_bool_predictiveInfo_pos :
    ∃ (P : Measure (Bool × Bool)) (X Y : Bool × Bool → Bool) (V : Set (Option Bool → PMF Bool)),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
        IsPredictiveFamily V ∧ 0 < predictiveInfo V X Y P ∧ predictiveInfo V X Y P ≠ ∞ := by
  refine ⟨diagonalBoolMeasure, Prod.fst, Prod.snd, Set.univ, inferInstance, measurable_fst,
    measurable_snd, isPredictiveFamily_univ, ?_, ?_⟩
  · rw [predictiveInfo_univ_eq_mutualInfoRV measurable_fst.aemeasurable measurable_snd.aemeasurable,
      mutualInfoRV_diagonalBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [predictiveInfo_univ_eq_mutualInfoRV measurable_fst.aemeasurable measurable_snd.aemeasurable]
    exact mutualInfoRV_ne_top_of_fintype _ _ _

end PredictiveEntropy

end InformationTheory

end
