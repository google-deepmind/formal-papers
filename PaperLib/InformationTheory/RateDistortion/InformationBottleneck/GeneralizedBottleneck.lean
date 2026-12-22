module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo

/-!
# Generalized Information Bottleneck and Feature Synergy

Measure-theoretic formulations of the Information Bottleneck (IB) objective, multi-feature
synergy, the Generalized Information Bottleneck (GIB) objective, and the sum-versus-whole (SVW)
baseline objective on arbitrary measurable spaces, together with finite-alphabet dominance bounds
and extended-real infinity characterizations.

## Main declarations

* `PaperLib.InformationTheory.ibObjectiveReal`, `PaperLib.InformationTheory.ibObjectiveReal_def`,
  `PaperLib.InformationTheory.ibObjectiveEReal`, `PaperLib.InformationTheory.ibObjectiveEReal_def`:
  standard Information Bottleneck Lagrangian objectives in `ℝ` and `EReal`.
* `PaperLib.InformationTheory.featureSynergyReal`,
  `PaperLib.InformationTheory.featureSynergyReal_def`,
  `PaperLib.InformationTheory.featureSynergyEReal`,
  `PaperLib.InformationTheory.featureSynergyEReal_def`,
  `PaperLib.InformationTheory.featureSynergyReal_one`,
  `PaperLib.InformationTheory.featureSynergyReal_two`: leave-one-out feature synergy in `ℝ` and
  `EReal`, together with its $N = 1$ vanishing and $N = 2$ pairwise identity.
* `PaperLib.InformationTheory.gibObjectiveReal`,
  `PaperLib.InformationTheory.gibObjectiveReal_def`,
  `PaperLib.InformationTheory.gibObjectiveEReal`,
  `PaperLib.InformationTheory.gibObjectiveEReal_def`,
  `PaperLib.InformationTheory.gibObjectiveEReal_top`: Generalized Information Bottleneck objectives
  in `ℝ` and `EReal` and reduction at $\beta = \infty$.
* `PaperLib.InformationTheory.svwSynergyReal`, `PaperLib.InformationTheory.svwSynergyReal_def`,
  `PaperLib.InformationTheory.svwObjectiveReal`, `PaperLib.InformationTheory.svwObjectiveReal_def`,
  `PaperLib.InformationTheory.featureSynergyReal_sub_svwSynergyReal`,
  `PaperLib.InformationTheory.gibObjectiveReal_sub_svwObjectiveReal`: sum-versus-whole synergy and
  objective baselines and exact comparison formulas against GIB.
* `PaperLib.InformationTheory.gibObjectiveReal_ge_ibObjectiveReal_ae`,
  `PaperLib.InformationTheory.gibObjectiveReal_ge_ibObjectiveReal`,
  `PaperLib.InformationTheory.gibObjectiveReal_ge_ibObjectiveReal_of_comp`,
  `PaperLib.InformationTheory.gibObjectiveEReal_ge_ibObjectiveEReal`: dominance of the GIB
  objective over the IB objective under deterministic realization and Markov chain data processing.
* `PaperLib.InformationTheory.gibObjectiveEReal_eq_top_of_infinite_mi`,
  `PaperLib.InformationTheory.gibObjectiveEReal_eq_bot_of_infinite_feature_mi`: extended-real
  regime characterizations under infinite target or feature-subset mutual information.

## References

* Charles Westphal, Stephen Hailes, Mirco Musolesi, *A Generalized Information Bottleneck Theory
  of Deep Learning*, arXiv:2509.26327 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section Definitions

variable {Ω ι τ η ζ κ : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
  [MeasurableSpace τ] [MeasurableSpace η] [MeasurableSpace ζ] [MeasurableSpace κ]

/-- Real-valued Information Bottleneck Lagrangian objective
$\mathcal{L}_{\mathrm{IB}} = I_P(T; Y) - \beta^{-1} I_P(X; T)$. -/
@[expose]
def ibObjectiveReal (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω) (β : ℝ) : ℝ :=
  (mutualInfoRV T Y P).toReal - β⁻¹ * (mutualInfoRV X T P).toReal

/-- Definitional unfolding of `ibObjectiveReal`. -/
theorem ibObjectiveReal_def (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω) (β : ℝ) :
    ibObjectiveReal X T Y P β =
      (mutualInfoRV T Y P).toReal - β⁻¹ * (mutualInfoRV X T P).toReal :=
  rfl

/-- Extended-real Information Bottleneck Lagrangian objective
$\mathcal{L}_{\mathrm{IB}} = I_P(T; Y) - \beta^{-1} I_P(X; T)$ in `EReal`. -/
@[expose]
def ibObjectiveEReal (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω)
    (β : ℝ≥0∞) : EReal :=
  (mutualInfoRV T Y P : EReal) - (β⁻¹ : EReal) * (mutualInfoRV X T P : EReal)

/-- Definitional unfolding of `ibObjectiveEReal`. -/
theorem ibObjectiveEReal_def (X : Ω → ι) (T : Ω → τ) (Y : Ω → η) (P : Measure Ω)
    (β : ℝ≥0∞) :
    ibObjectiveEReal X T Y P β =
      (mutualInfoRV T Y P : EReal) - (β⁻¹ : EReal) * (mutualInfoRV X T P : EReal) :=
  rfl

/-- Real-valued leave-one-out feature synergy of $N = n + 1$ input features $X_0, \dots, X_n$
with target $Y$:
$\mathrm{Syn}(X \to Y) = I_P(X; Y) - \frac{1}{N} \sum_{i=0}^n (I_P(X^{-i}; Y) + I_P(X_i; Y))$. -/
@[expose]
def featureSynergyReal {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) : ℝ :=
  (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
    (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal +
        (mutualInfoRV (X i) Y P).toReal)

/-- Definitional unfolding of `featureSynergyReal`. -/
theorem featureSynergyReal_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    featureSynergyReal X Y P =
      (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
        (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal +
            (mutualInfoRV (X i) Y P).toReal) :=
  rfl

/-- Extended-real leave-one-out feature synergy of $N = n + 1$ input features
$X_0, \dots, X_n$ with target $Y$ in `EReal`. -/
@[expose]
def featureSynergyEReal {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) : EReal :=
  (mutualInfoRV (fun ω i ↦ X i ω) Y P : EReal) -
    (((n + 1 : ℝ≥0∞)⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
      ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P : EReal) +
        (mutualInfoRV (X i) Y P : EReal))

/-- Definitional unfolding of `featureSynergyEReal`. -/
theorem featureSynergyEReal_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    featureSynergyEReal X Y P =
      (mutualInfoRV (fun ω i ↦ X i ω) Y P : EReal) -
        (((n + 1 : ℝ≥0∞)⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P : EReal) +
            (mutualInfoRV (X i) Y P : EReal)) :=
  rfl

/-- Real-valued Generalized Information Bottleneck (GIB) objective:
$\mathcal{L}_{\mathrm{GIB}} = I_P(Z; Y) - \frac{1}{2\beta N}
\sum_{i=0}^n (I_P(X^{-i}; Q) + I_P(X_i; Q))$. -/
@[expose]
def gibObjectiveReal {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) : ℝ :=
  (mutualInfoRV Z Y P).toReal -
    (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
      ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
        (mutualInfoRV (X i) Q P).toReal)

/-- Definitional unfolding of `gibObjectiveReal`. -/
theorem gibObjectiveReal_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) :
    gibObjectiveReal X Z Y Q P β =
      (mutualInfoRV Z Y P).toReal -
        (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
            (mutualInfoRV (X i) Q P).toReal) :=
  rfl

/-- Extended-real Generalized Information Bottleneck (GIB) objective in `EReal`. -/
@[expose]
def gibObjectiveEReal {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ≥0∞) : EReal :=
  (mutualInfoRV Z Y P : EReal) -
    (((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
      ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
        (mutualInfoRV (X i) Q P : EReal))

/-- Definitional unfolding of `gibObjectiveEReal`. -/
theorem gibObjectiveEReal_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ≥0∞) :
    gibObjectiveEReal X Z Y Q P β =
      (mutualInfoRV Z Y P : EReal) -
        (((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X i) Q P : EReal)) :=
  rfl

/-- At $\beta = \infty$, the penalty term vanishes and `gibObjectiveEReal` simplifies to the
prediction mutual information `(mutualInfoRV Z Y P : EReal)`. -/
@[simp]
theorem gibObjectiveEReal_top {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ) (P : Measure Ω) :
    gibObjectiveEReal X Z Y Q P ⊤ = (mutualInfoRV Z Y P : EReal) := by
  have hmul : 2 * (⊤ : ℝ≥0∞) * (n + 1 : ℝ≥0∞) = ⊤ := by
    rw [ENNReal.mul_top (by norm_num), ENNReal.top_mul (Nat.cast_add_one_pos n).ne']
  rw [gibObjectiveEReal_def, hmul, ENNReal.inv_top, EReal.coe_ennreal_zero, zero_mul, sub_zero]

/-- Real-valued sum-versus-whole (SVW) feature synergy:
$\mathrm{Syn}_{\mathrm{SVW}}(X \to Y) = I_P(X; Y) - \sum_{i=0}^n I_P(X_i; Y)$. -/
@[expose]
def svwSynergyReal {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) : ℝ :=
  (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
    ∑ i : Fin (n + 1), (mutualInfoRV (X i) Y P).toReal

/-- Definitional unfolding of `svwSynergyReal`. -/
theorem svwSynergyReal_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    svwSynergyReal X Y P =
      (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
        ∑ i : Fin (n + 1), (mutualInfoRV (X i) Y P).toReal :=
  rfl

/-- Real-valued sum-versus-whole (SVW) bottleneck objective:
$\mathcal{L}_{\mathrm{SVW}} = I_P(Z; Y) - \beta^{-1} \sum_{i=0}^n I_P(X_i; Q)$. -/
@[expose]
def svwObjectiveReal {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) : ℝ :=
  (mutualInfoRV Z Y P).toReal - β⁻¹ * ∑ i : Fin (n + 1), (mutualInfoRV (X i) Q P).toReal

/-- Definitional unfolding of `svwObjectiveReal`. -/
theorem svwObjectiveReal_def {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) :
    svwObjectiveReal X Z Y Q P β =
      (mutualInfoRV Z Y P).toReal - β⁻¹ * ∑ i : Fin (n + 1), (mutualInfoRV (X i) Q P).toReal :=
  rfl

end Definitions

section SynergyAndSVW

variable {Ω η ζ κ : Type*} [MeasurableSpace Ω] [MeasurableSpace η]
  [MeasurableSpace ζ] [MeasurableSpace κ]

private lemma mutualInfoRV_comp_equiv_left {α α' β : Type*}
    [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : α ≃ᵐ α')
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV (e ∘ U) V P = mutualInfoRV U V P := by
  refine le_antisymm ?_ ?_
  · exact mutualInfoRV_comp_le hU hV e.measurable measurable_id
  · have heq : U = e.symm ∘ (e ∘ U) := funext fun ω ↦ (e.symm_apply_apply (U ω)).symm
    conv_lhs => rw [heq]
    exact mutualInfoRV_comp_le (e.measurable.comp_aemeasurable hU) hV e.symm.measurable
      measurable_id

/-- For a single feature ($N = 1$), `featureSynergyReal` vanishes identically. -/
theorem featureSynergyReal_one {α : Fin 1 → Type*} [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i : Fin 1, Ω → α i} {Y : Ω → η}
    (hX : AEMeasurable (X 0) P) (hY : AEMeasurable Y P) :
    featureSynergyReal X Y P = 0 := by
  have hX_all : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ by cases Fin.eq_zero i; exact hX
  let e : (∀ i : Fin 1, α i) ≃ᵐ α 0 :=
    { toEquiv :=
        { toFun := fun f ↦ f 0
          invFun := fun a i ↦ (Fin.eq_zero i).symm ▸ a
          left_inv := fun f ↦ funext fun i ↦ by cases Fin.eq_zero i; rfl
          right_inv := fun a ↦ rfl }
      measurable_toFun := measurable_pi_apply 0
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        cases Fin.eq_zero i; exact measurable_id }
  have hjoint : mutualInfoRV (fun ω i ↦ X i ω) Y P = mutualInfoRV (X 0) Y P := by
    have hcomp : (X 0 : Ω → α 0) = e ∘ fun ω i ↦ X i ω := rfl
    rw [hcomp]
    exact (mutualInfoRV_comp_equiv_left e hX_all hY).symm
  have hrem0 : mutualInfoRV (fun ω j ↦ X ((0 : Fin 1).succAbove j) ω) Y P = 0 := by
    have hconst : (fun ω (j : Fin 0) ↦ X ((0 : Fin 1).succAbove j) ω) =
        fun _ j ↦ Fin.elim0 j := funext fun _ ↦ funext fun j ↦ j.elim0
    exact mutualInfoRV_eq_zero_of_ae_const_left hY (Filter.Eventually.of_forall fun ω ↦
      congrFun hconst ω)
  rw [featureSynergyReal_def, Fin.sum_univ_one, hjoint, hrem0]
  simp

/-- For two features ($N = 2$), `featureSynergyReal` equals the excess joint mutual information
$I_P((X_0, X_1); Y) - I_P(X_0; Y) - I_P(X_1; Y)$. -/
theorem featureSynergyReal_two {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i : Fin 2, Ω → α i} {Y : Ω → η}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) :
    featureSynergyReal X Y P =
      (mutualInfoRV (fun ω ↦ (X 0 ω, X 1 ω)) Y P).toReal -
        (mutualInfoRV (X 0) Y P).toReal - (mutualInfoRV (X 1) Y P).toReal := by
  have hX_all : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  let e2 : (∀ i : Fin 2, α i) ≃ᵐ α 0 × α 1 :=
    { toEquiv :=
        { toFun := fun f ↦ (f 0, f 1)
          invFun := fun p i ↦ if h : i = 0 then h ▸ p.1 else (Fin.eq_one_of_ne_zero i h) ▸ p.2
          left_inv := fun f ↦ funext fun i ↦ by
            fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd }
  have hjoint : mutualInfoRV (fun ω i ↦ X i ω) Y P =
      mutualInfoRV (fun ω ↦ (X 0 ω, X 1 ω)) Y P := by
    have hcomp : (fun ω ↦ (X 0 ω, X 1 ω)) = e2 ∘ fun ω i ↦ X i ω := rfl
    rw [hcomp]
    exact (mutualInfoRV_comp_equiv_left e2 hX_all hY).symm
  let e0 : (∀ j : Fin 1, α ((0 : Fin 2).succAbove j)) ≃ᵐ α 1 :=
    { toEquiv :=
        { toFun := fun f ↦ f 0
          invFun := fun a j ↦ (Fin.eq_zero j).symm ▸ a
          left_inv := fun f ↦ funext fun j ↦ by cases Fin.eq_zero j; rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_apply 0
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
        cases Fin.eq_zero j; exact measurable_id }
  let e1 : (∀ j : Fin 1, α ((1 : Fin 2).succAbove j)) ≃ᵐ α 0 :=
    { toEquiv :=
        { toFun := fun f ↦ f 0
          invFun := fun a j ↦ (Fin.eq_zero j).symm ▸ a
          left_inv := fun f ↦ funext fun j ↦ by cases Fin.eq_zero j; rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_apply 0
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
        cases Fin.eq_zero j; exact measurable_id }
  have hrem0 : mutualInfoRV (fun ω j ↦ X ((0 : Fin 2).succAbove j) ω) Y P =
      mutualInfoRV (X 1) Y P := by
    have hcomp : X 1 = e0 ∘ fun ω j ↦ X ((0 : Fin 2).succAbove j) ω := rfl
    rw [hcomp]
    exact (mutualInfoRV_comp_equiv_left e0 (aemeasurable_pi_iff.mpr fun j ↦ hX _) hY).symm
  have hrem1 : mutualInfoRV (fun ω j ↦ X ((1 : Fin 2).succAbove j) ω) Y P =
      mutualInfoRV (X 0) Y P := by
    have hcomp : X 0 = e1 ∘ fun ω j ↦ X ((1 : Fin 2).succAbove j) ω := rfl
    rw [hcomp]
    exact (mutualInfoRV_comp_equiv_left e1 (aemeasurable_pi_iff.mpr fun j ↦ hX _) hY).symm
  rw [featureSynergyReal_def, Fin.sum_univ_two, hjoint, hrem0, hrem1]
  norm_num
  ring

/-- Exact difference between `featureSynergyReal` and `svwSynergyReal`. -/
theorem featureSynergyReal_sub_svwSynergyReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Y : Ω → η) (P : Measure Ω) :
    featureSynergyReal X Y P - svwSynergyReal X Y P =
      (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ((n : ℝ) * (mutualInfoRV (X i) Y P).toReal -
          (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal) := by
  have hN : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [featureSynergyReal_def, svwSynergyReal_def]
  have hsum :
      ∑ i : Fin (n + 1), (mutualInfoRV (X i) Y P).toReal =
        (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((n + 1 : ℝ) * (mutualInfoRV (X i) Y P).toReal) := by
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  calc
    (mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
        (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal +
            (mutualInfoRV (X i) Y P).toReal) -
      ((mutualInfoRV (fun ω i ↦ X i ω) Y P).toReal -
        ∑ i : Fin (n + 1), (mutualInfoRV (X i) Y P).toReal)
      = ∑ i : Fin (n + 1), (mutualInfoRV (X i) Y P).toReal -
          (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal +
              (mutualInfoRV (X i) Y P).toReal) := by ring
    _ = (n + 1 : ℝ)⁻¹ *
          (∑ i : Fin (n + 1), ((n + 1 : ℝ) * (mutualInfoRV (X i) Y P).toReal) -
            ∑ i : Fin (n + 1),
              ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal +
                (mutualInfoRV (X i) Y P).toReal)) := by
        conv_lhs => rw [hsum]
        rw [mul_sub]
    _ = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ((n : ℝ) * (mutualInfoRV (X i) Y P).toReal -
            (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Y P).toReal) := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Exact difference between `gibObjectiveReal` and `svwObjectiveReal`. -/
theorem gibObjectiveReal_sub_svwObjectiveReal
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ)
    (P : Measure Ω) (β : ℝ) :
    gibObjectiveReal X Z Y Q P β - svwObjectiveReal X Z Y Q P β =
      (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
        ((2 * (n : ℝ) + 1) * (mutualInfoRV (X i) Q P).toReal -
          (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal) := by
  rw [gibObjectiveReal_def, svwObjectiveReal_def]
  by_cases hβ : β = 0
  · subst hβ
    simp
  · have hN : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2bN : (2 * β * (n + 1 : ℝ)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hβ) hN
    have hsum :
        β⁻¹ * ∑ i : Fin (n + 1), (mutualInfoRV (X i) Q P).toReal =
          (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
            ((2 * (n + 1 : ℝ)) * (mutualInfoRV (X i) Q P).toReal) := by
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1
      field_simp
    calc
      (mutualInfoRV Z Y P).toReal -
          (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
            ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
              (mutualInfoRV (X i) Q P).toReal) -
        ((mutualInfoRV Z Y P).toReal -
          β⁻¹ * ∑ i : Fin (n + 1), (mutualInfoRV (X i) Q P).toReal)
        = β⁻¹ * ∑ i : Fin (n + 1), (mutualInfoRV (X i) Q P).toReal -
            (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
              ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
                (mutualInfoRV (X i) Q P).toReal) := by ring
      _ = (2 * β * (n + 1 : ℝ))⁻¹ *
            (∑ i : Fin (n + 1), ((2 * (n + 1 : ℝ)) * (mutualInfoRV (X i) Q P).toReal) -
              ∑ i : Fin (n + 1),
                ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
                  (mutualInfoRV (X i) Q P).toReal)) := by
          conv_lhs => rw [hsum]
          rw [mul_sub]
      _ = (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
            ((2 * (n : ℝ) + 1) * (mutualInfoRV (X i) Q P).toReal -
              (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal) := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

end SynergyAndSVW

section DominanceBounds

private lemma toReal_mutualInfoRV_le_shannonEntropyRVReal
    {Ω α η : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    {U : Ω → α} {Z : Ω → η} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) :
    (mutualInfoRV U Z P).toReal ≤ shannonEntropyRVReal Z P := by
  have := Fintype.ofFinite α
  rw [mutualInfoRV_comm hU hZ, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hU]
  linarith [condEntropyRVReal_nonneg Z U P]

private lemma mutualInfoRV_ne_top_of_fst_fintype
    {Ω α τ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSingletonClass α]
    [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
    {X : Ω → α} {T : Ω → τ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hT : AEMeasurable T P) :
    mutualInfoRV X T P ≠ ⊤ := by
  have := Fintype.ofFinite α
  have hle1 : mutualInfoRV X T P ≤ condMutualInfoRV X T (fun _ : Ω ↦ ()) P :=
    mutualInfoRV_le_condMutualInfoRV_of_indepFun hX hT aemeasurable_const
      (indepFun_const_right X ())
  have hle2 : condMutualInfoRV X T (fun _ : Ω ↦ ()) P ≤
      ENNReal.ofReal (shannonEntropyRVReal X P) :=
    condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX hT aemeasurable_const
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle1.trans hle2)

/-- **GIB dominance over IB (almost-everywhere form)**: under a finite-alphabet probability law
$P$, if $Z =_{\mathrm{a.e.}} Y$, $Q =_{\mathrm{a.e.}} Z$, $Z$ is deterministic given
$X = (X_0, \dots, X_n)$ ($H_P(Z \mid X) = 0$), and the Markov chain $X \leftrightarrow T
\leftrightarrow Z$ ($I_P(X; Z \mid T) = 0$) holds, then for every $\beta > 0$,
$\mathcal{L}_{\mathrm{IB}}(X, T, Y, P, \beta) \le
\mathcal{L}_{\mathrm{GIB}}(X, Z, Y, Q, P, \beta)$. -/
theorem gibObjectiveReal_ge_ibObjectiveReal_ae
    {Ω τ η : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
    [Fintype η] [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    [MeasurableSingletonClass η]
    {X : ∀ i : Fin (n + 1), Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    {T : Ω → τ} (hT : AEMeasurable T P)
    {Y Z Q : Ω → η} (hY : AEMeasurable Y P)
    (hZY : Z =ᵐ[P] Y) (hQZ : Q =ᵐ[P] Z)
    (hDet : condEntropyRVReal Z (fun ω i ↦ X i ω) P = 0)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) Z T P = 0)
    {β : ℝ} (hβ : 0 < β) :
    ibObjectiveReal (fun ω i ↦ X i ω) T Y P β ≤ gibObjectiveReal X Z Y Q P β := by
  have hX_all : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  have hZ : AEMeasurable Z P := hY.congr hZY.symm
  have hTY_le_HY : mutualInfoRV T Y P ≤ ENNReal.ofReal (shannonEntropyRVReal Y P) := by
    rw [mutualInfoRV_comm hT hY]
    exact (mutualInfoRV_le_condMutualInfoRV_of_indepFun hY hT aemeasurable_const
      (indepFun_const_right Y ())).trans
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hY hT aemeasurable_const)
  have hYY_toReal : (mutualInfoRV Y Y P).toReal = shannonEntropyRVReal Y P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hY]
    change shannonEntropyRVReal Y P - condEntropyRVReal (id ∘ Y) Y P = _
    rw [condEntropyRVReal_comp_self measurable_id hY, sub_zero]
  have hYY_eq_ZY : mutualInfoRV Y Y P = mutualInfoRV Z Y P :=
    mutualInfoRV_congr hZY.symm .rfl
  have hTY_toReal_le_ZY :
      (mutualInfoRV T Y P).toReal ≤ (mutualInfoRV Z Y P).toReal := by
    have h1 : (mutualInfoRV T Y P).toReal ≤ shannonEntropyRVReal Y P :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTY_le_HY).trans_eq
        (ENNReal.toReal_ofReal (hYY_toReal ▸ ENNReal.toReal_nonneg))
    rwa [← hYY_toReal, hYY_eq_ZY] at h1
  have hXZ_toReal :
      (mutualInfoRV (fun ω i ↦ X i ω) Z P).toReal = shannonEntropyRVReal Z P := by
    rw [mutualInfoRV_comm hX_all hZ, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hX_all,
      hDet, sub_zero]
  have hZX_le_TX : mutualInfoRV Z (fun ω i ↦ X i ω) P ≤ mutualInfoRV T (fun ω i ↦ X i ω) P := by
    rw [condMutualInfoRV_comm hX_all hZ hT] at hMarkovXTZ
    have h1 := mutualInfoRV_le_left_of_condMutualInfoRV_eq_zero hT hZ hX_all hMarkovXTZ
    rwa [mutualInfoRV_comm hX_all hZ] at h1
  have hXT_ne_top : mutualInfoRV (fun ω i ↦ X i ω) T P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_fst_fintype hX_all hT
  have hTX_ne_top : mutualInfoRV T (fun ω i ↦ X i ω) P ≠ ⊤ := by
    rwa [mutualInfoRV_comm hT hX_all]
  have hHZ_le_XT :
      shannonEntropyRVReal Z P ≤ (mutualInfoRV (fun ω i ↦ X i ω) T P).toReal := by
    have h1 := ENNReal.toReal_mono hTX_ne_top hZX_le_TX
    rwa [mutualInfoRV_comm hZ hX_all, hXZ_toReal, mutualInfoRV_comm hT hX_all] at h1
  have hsum_le :
      ∑ i : Fin (n + 1),
        ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
          (mutualInfoRV (X i) Q P).toReal) ≤
        (n + 1 : ℝ) * (2 * shannonEntropyRVReal Z P) := by
    have hterm : ∀ i : Fin (n + 1),
        (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
          (mutualInfoRV (X i) Q P).toReal ≤ 2 * shannonEntropyRVReal Z P := fun i ↦ by
      have hq1 : mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P =
          mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Z P := mutualInfoRV_congr .rfl hQZ
      have hq2 : mutualInfoRV (X i) Q P = mutualInfoRV (X i) Z P := mutualInfoRV_congr .rfl hQZ
      rw [hq1, hq2]
      have hsub := toReal_mutualInfoRV_le_shannonEntropyRVReal
        (aemeasurable_pi_iff.mpr fun j ↦ hX (i.succAbove j)) hZ
      have hfeat := toReal_mutualInfoRV_le_shannonEntropyRVReal (hX i) hZ
      linarith
    calc
      ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
            (mutualInfoRV (X i) Q P).toReal)
        ≤ ∑ _ : Fin (n + 1), (2 * shannonEntropyRVReal Z P) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n + 1 : ℝ) * (2 * shannonEntropyRVReal Z P) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcoef_nn : 0 ≤ (2 * β * (n + 1 : ℝ))⁻¹ := by positivity
  have hpen_le :
      (2 * β * (n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1),
        ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
          (mutualInfoRV (X i) Q P).toReal) ≤
        β⁻¹ * (mutualInfoRV (fun ω i ↦ X i ω) T P).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
    have hsimp :
        (2 * β * (n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ) * (2 * shannonEntropyRVReal Z P)) =
          β⁻¹ * shannonEntropyRVReal Z P := by
      field_simp [hβ.ne', hN_pos.ne']
    rw [hsimp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hHZ_le_XT (inv_nonneg.mpr hβ.le))
  rw [ibObjectiveReal_def, gibObjectiveReal_def]
  linarith

/-- **GIB dominance over IB (exact $Z = Y$, $Q = Z$ form)**. -/
theorem gibObjectiveReal_ge_ibObjectiveReal
    {Ω τ η : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
    [Fintype η] [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    [MeasurableSingletonClass η]
    {X : ∀ i : Fin (n + 1), Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    {T : Ω → τ} (hT : AEMeasurable T P)
    {Y : Ω → η} (hY : AEMeasurable Y P)
    (hDet : condEntropyRVReal Y (fun ω i ↦ X i ω) P = 0)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) Y T P = 0)
    {β : ℝ} (hβ : 0 < β) :
    ibObjectiveReal (fun ω i ↦ X i ω) T Y P β ≤ gibObjectiveReal X Y Y Y P β :=
  gibObjectiveReal_ge_ibObjectiveReal_ae hX hT hY .rfl .rfl hDet hMarkovXTZ hβ

/-- **GIB dominance over IB for deterministic targets $Y = f \circ X$**, automatically
discharging $H_P(Y \mid X) = 0$ via `condEntropyRVReal_comp_self`. -/
theorem gibObjectiveReal_ge_ibObjectiveReal_of_comp
    {Ω τ η : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
    [Finite η] [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    [MeasurableSingletonClass η]
    {X : ∀ i : Fin (n + 1), Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    {T : Ω → τ} (hT : AEMeasurable T P)
    {f : (∀ i : Fin (n + 1), α i) → η} (hf : Measurable f)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) (f ∘ fun ω i ↦ X i ω) T P = 0)
    {β : ℝ} (hβ : 0 < β) :
    ibObjectiveReal (fun ω i ↦ X i ω) T (f ∘ fun ω i ↦ X i ω) P β ≤
      gibObjectiveReal X (f ∘ fun ω i ↦ X i ω) (f ∘ fun ω i ↦ X i ω)
        (f ∘ fun ω i ↦ X i ω) P β := by
  classical
  have := fun i ↦ Fintype.ofFinite (α i)
  have := Fintype.ofFinite η
  have hX_all : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  have hY : AEMeasurable (f ∘ fun ω i ↦ X i ω) P := hf.comp_aemeasurable hX_all
  have hDet : condEntropyRVReal (f ∘ fun ω i ↦ X i ω) (fun ω i ↦ X i ω) P = 0 :=
    condEntropyRVReal_comp_self hf hX_all
  exact gibObjectiveReal_ge_ibObjectiveReal hX hT hY hDet hMarkovXTZ hβ

/-- **Extended-real GIB dominance over IB** for all $\beta \in (0, \infty]$ in `ℝ≥0∞`:
splits on $\beta = \infty$ (where `gibObjectiveEReal_top` reduces to $I_P(T; Y) \le I_P(Z; Y)$)
versus $\beta < \infty$ (lifting $\beta$ to $\mathbb{R}_{\ge 0}$ and applying
`gibObjectiveReal_ge_ibObjectiveReal_ae`). -/
theorem gibObjectiveEReal_ge_ibObjectiveEReal
    {Ω τ η : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
    [Fintype η] [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    [MeasurableSingletonClass η]
    {X : ∀ i : Fin (n + 1), Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    {T : Ω → τ} (hT : AEMeasurable T P)
    {Y Z Q : Ω → η} (hY : AEMeasurable Y P)
    (hZY : Z =ᵐ[P] Y) (hQZ : Q =ᵐ[P] Z)
    (hDet : condEntropyRVReal Z (fun ω i ↦ X i ω) P = 0)
    (hMarkovXTZ : condMutualInfoRV (fun ω i ↦ X i ω) Z T P = 0)
    {β : ℝ≥0∞} (hβ0 : β ≠ 0) :
    ibObjectiveEReal (fun ω i ↦ X i ω) T Y P β ≤ gibObjectiveEReal X Z Y Q P β := by
  have hX_all : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  have hZ : AEMeasurable Z P := hY.congr hZY.symm
  have hTY_le_HY : mutualInfoRV T Y P ≤ ENNReal.ofReal (shannonEntropyRVReal Y P) := by
    rw [mutualInfoRV_comm hT hY]
    exact (mutualInfoRV_le_condMutualInfoRV_of_indepFun hY hT aemeasurable_const
      (indepFun_const_right Y ())).trans
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hY hT aemeasurable_const)
  have hTY_ne_top : mutualInfoRV T Y P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTY_le_HY
  by_cases hβtop : β = ⊤
  · subst hβtop
    rw [gibObjectiveEReal_top, ibObjectiveEReal_def, EReal.coe_ennreal_top, EReal.inv_top,
      zero_mul, sub_zero]
    have hYY_toReal : (mutualInfoRV Y Y P).toReal = shannonEntropyRVReal Y P := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hY]
      change shannonEntropyRVReal Y P - condEntropyRVReal (id ∘ Y) Y P = _
      rw [condEntropyRVReal_comp_self measurable_id hY, sub_zero]
    have hHY_eq_ZY : ENNReal.ofReal (shannonEntropyRVReal Y P) = mutualInfoRV Z Y P := by
      rw [← hYY_toReal, ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype Y Y P),
        mutualInfoRV_congr hZY.symm .rfl]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (hTY_le_HY.trans_eq hHY_eq_ZY)
  · lift β to ℝ≥0 using hβtop
    have hβ_pos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by
      intro h0
      exact hβ0 (by simp [h0])))
    have hXT_ne_top : mutualInfoRV (fun ω i ↦ X i ω) T P ≠ ⊤ :=
      mutualInfoRV_ne_top_of_fst_fintype hX_all hT
    have hZY_ne_top : mutualInfoRV Z Y P ≠ ⊤ := mutualInfoRV_ne_top_of_fintype Z Y P
    have hsub_ne_top : ∀ i : Fin (n + 1),
        mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P ≠ ⊤ :=
      fun _ ↦ mutualInfoRV_ne_top_of_fintype _ _ P
    have hfeat_ne_top : ∀ i : Fin (n + 1), mutualInfoRV (X i) Q P ≠ ⊤ :=
      fun _ ↦ mutualInfoRV_ne_top_of_fintype _ _ P
    have hcoe_mi : ∀ {m : ℝ≥0∞}, m ≠ ⊤ → (m : EReal) = ((m.toReal : ℝ) : EReal) := by
      intro m hm
      conv_lhs => rw [← ENNReal.ofReal_toReal hm]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hib_coe :
        ibObjectiveEReal (fun ω i ↦ X i ω) T Y P (β : ℝ≥0∞) =
          (ibObjectiveReal (fun ω i ↦ X i ω) T Y P (β : ℝ) : EReal) := by
      have hinv : (((β : ℝ≥0∞) : EReal)⁻¹) = (((β : ℝ)⁻¹ : ℝ) : EReal) := by
        rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_inv]
      rw [ibObjectiveEReal_def, ibObjectiveReal_def, hcoe_mi hTY_ne_top, hcoe_mi hXT_ne_top,
        hinv, ← EReal.coe_mul, ← EReal.coe_sub]
    have hgib_coe :
        gibObjectiveEReal X Z Y Q P (β : ℝ≥0∞) =
          (gibObjectiveReal X Z Y Q P (β : ℝ) : EReal) := by
      have h2bN_coe :
          (2 * (β : ℝ≥0∞) * (n + 1 : ℝ≥0∞)) =
            ENNReal.ofReal (2 * (β : ℝ) * (n + 1 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
          show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
          ENNReal.ofReal_natCast, show ((n + 1 : ℕ) : ℝ≥0∞) = (n + 1 : ℝ≥0∞) by push_cast; rfl]
      have hinv :
          (((2 * (β : ℝ≥0∞) * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) =
            (((2 * (β : ℝ) * (n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
        have hpos : 0 < 2 * (β : ℝ) * (n + 1 : ℝ) := by positivity
        rw [h2bN_coe, ← ENNReal.ofReal_inv_of_pos hpos, EReal.coe_ennreal_ofReal,
          max_eq_left (inv_nonneg.mpr hpos.le)]
      have hsum_coe :
          (∑ i : Fin (n + 1),
            ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
              (mutualInfoRV (X i) Q P : EReal))) =
            ((∑ i : Fin (n + 1),
              ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P).toReal +
                (mutualInfoRV (X i) Q P).toReal) : ℝ) : EReal) := by
        simp_rw [hcoe_mi (hsub_ne_top _), hcoe_mi (hfeat_ne_top _), ← EReal.coe_add]
        exact (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal)
          _ Finset.univ).symm
      rw [gibObjectiveEReal_def, gibObjectiveReal_def, hcoe_mi hZY_ne_top, hinv, hsum_coe,
        ← EReal.coe_mul, ← EReal.coe_sub]
    rw [hib_coe, hgib_coe, EReal.coe_le_coe_iff]
    exact gibObjectiveReal_ge_ibObjectiveReal_ae hX hT hY hZY hQZ hDet hMarkovXTZ hβ_pos

end DominanceBounds

section InfiniteRegimes

variable {Ω η ζ κ : Type*} [MeasurableSpace Ω] [MeasurableSpace η]
  [MeasurableSpace ζ] [MeasurableSpace κ]

/-- If the target mutual information $I_P(Z; Y)$ is infinite while every feature-level and
leave-one-out mutual information with $Q$ is finite and $\beta \ne 0$, then
`gibObjectiveEReal X Z Y Q P β = ⊤`. -/
theorem gibObjectiveEReal_eq_top_of_infinite_mi
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i : Fin (n + 1), Ω → α i} {Z : Ω → ζ} {Y : Ω → η} {Q : Ω → κ}
    {P : Measure Ω} {β : ℝ≥0∞} (hβ : β ≠ 0)
    (hZY : mutualInfoRV Z Y P = ⊤)
    (hfin_sub : ∀ i : Fin (n + 1),
      mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P ≠ ⊤)
    (hfin_feat : ∀ i : Fin (n + 1), mutualInfoRV (X i) Q P ≠ ⊤) :
    gibObjectiveEReal X Z Y Q P β = ⊤ := by
  by_cases hβtop : β = ⊤
  · rw [hβtop, gibObjectiveEReal_top, hZY, EReal.coe_ennreal_top]
  · have h2bN_ne : (2 * β * (n + 1 : ℝ≥0∞)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hβ) (Nat.cast_add_one_pos n).ne'
    have hcoef_ne_top : (2 * β * (n + 1 : ℝ≥0∞))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 h2bN_ne
    have hsum_ne_top :
        (∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X i) Q P : EReal))) ≠ ⊤ := by
      have hterm : ∀ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X i) Q P : EReal)) ≠ ⊤ := fun i ↦
        EReal.add_ne_top
          (EReal.coe_ennreal_eq_top_iff.not.2 (hfin_sub i))
          (EReal.coe_ennreal_eq_top_iff.not.2 (hfin_feat i))
      clear hZY
      induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact EReal.add_ne_top (hterm a) ih
    have hsum_nn :
        0 ≤ ∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X i) Q P : EReal)) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (EReal.coe_ennreal_nonneg _)
        (EReal.coe_ennreal_nonneg _)
    have hsum_ne_bot :
        (∑ i : Fin (n + 1),
          ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X i) Q P : EReal))) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hsum_nn)
    have hpen_ne_top :
        (((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) *
          (∑ i : Fin (n + 1),
            ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
              (mutualInfoRV (X i) Q P : EReal))) ≠ ⊤ :=
      (EReal.mul_ne_top _ _).2
        ⟨Or.inl (EReal.coe_ennreal_ne_bot _), Or.inr hsum_ne_bot,
         Or.inl (EReal.coe_ennreal_eq_top_iff.not.2 hcoef_ne_top), Or.inr hsum_ne_top⟩
    have hpen_ne_bot :
        (((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) *
          (∑ i : Fin (n + 1),
            ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
              (mutualInfoRV (X i) Q P : EReal))) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_ennreal_nonneg _) hsum_nn))
    rw [gibObjectiveEReal_def, hZY, EReal.coe_ennreal_top,
      ← EReal.coe_toReal hpen_ne_top hpen_ne_bot, EReal.top_sub_coe]

/-- If $\beta \ne \infty$ and some feature $X_i$ or complement $X^{-i}$ has infinite mutual
information with $Q$, then the penalty term becomes $\infty$ and `gibObjectiveEReal X Z Y Q P β =
⊥`. -/
theorem gibObjectiveEReal_eq_bot_of_infinite_feature_mi
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i : Fin (n + 1), Ω → α i} {Z : Ω → ζ} {Y : Ω → η} {Q : Ω → κ}
    {P : Measure Ω} {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (i : Fin (n + 1))
    (hinf : mutualInfoRV (X i) Q P = ⊤ ∨
      mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P = ⊤) :
    gibObjectiveEReal X Z Y Q P β = ⊥ := by
  have h2bN_ne_top : (2 * β * (n + 1 : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hβ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  have hcoef_ne_zero : ((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) ≠ 0 :=
    ENNReal.inv_ne_zero.2 h2bN_ne_top
  have hterm_top :
      ((mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P : EReal) +
        (mutualInfoRV (X i) Q P : EReal)) = ⊤ := by
    rcases hinf with h1 | h2
    · rw [h1, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    · rw [h2, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
  have hsum_top :
      (∑ k : Fin (n + 1),
        ((mutualInfoRV (fun ω j ↦ X (k.succAbove j) ω) Q P : EReal) +
          (mutualInfoRV (X k) Q P : EReal))) = ⊤ := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
      (fun k ↦ ((mutualInfoRV (fun ω j ↦ X (k.succAbove j) ω) Q P : EReal) +
        (mutualInfoRV (X k) Q P : EReal))) (Finset.mem_univ i)
    have hrest_nn :
        0 ≤ ∑ k ∈ Finset.univ.erase i,
          ((mutualInfoRV (fun ω j ↦ X (k.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X k) Q P : EReal)) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (EReal.coe_ennreal_nonneg _)
        (EReal.coe_ennreal_nonneg _)
    have hrest_ne_bot :
        (∑ k ∈ Finset.univ.erase i,
          ((mutualInfoRV (fun ω j ↦ X (k.succAbove j) ω) Q P : EReal) +
            (mutualInfoRV (X k) Q P : EReal))) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hrest_nn)
    rw [← hsplit, hterm_top, EReal.top_add_of_ne_bot hrest_ne_bot]
  rw [gibObjectiveEReal_def, hsum_top, EReal.coe_ennreal_mul_top hcoef_ne_zero, EReal.sub_top]

end InfiniteRegimes

section Witnesses

private lemma uniformBool_prod_xor_indep_left :
    (fun p : Bool × Bool ↦ p.1) ⟂ᵢ[uniformBoolMeasure.prod uniformBoolMeasure]
      (fun p : Bool × Bool ↦ xor p.1 p.2) := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  have hP_fst : P.map (fun p : Bool × Bool ↦ p.1) = uniformBoolMeasure := by
    change P.fst = uniformBoolMeasure
    exact Measure.fst_prod
  have hP_xor : P.map (fun p : Bool × Bool ↦ xor p.1 p.2) = uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
    have hset : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {b} =
        ({(false, b)} : Set (Bool × Bool)) ∪ {(true, !b)} := by
      ext ⟨a, c⟩
      cases a <;> cases b <;> cases c <;> simp
    rw [hset, measure_union (by cases b <;> simp) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    rw [h4, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable).2 ?_
  rw [hP_fst, hP_xor]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hpre : (fun q : Bool × Bool ↦ (q.1, xor q.1 q.2)) ⁻¹' {(a, b)} = {(a, xor a b)} := by
    ext ⟨x, y⟩
    cases a <;> cases b <;> cases x <;> cases y <;> simp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b)), hpre,
    ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton]

private lemma uniformBool_prod_xor_indep_right :
    (fun p : Bool × Bool ↦ p.2) ⟂ᵢ[uniformBoolMeasure.prod uniformBoolMeasure]
      (fun p : Bool × Bool ↦ xor p.1 p.2) := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  have hswap : P.map Prod.swap = P := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply measurable_swap (measurableSet_singleton (a, b)),
      show Prod.swap ⁻¹' ({(a, b)} : Set (Bool × Bool)) = {(b, a)} by
        ext ⟨x, y⟩; simp [and_comm],
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hind := uniformBool_prod_xor_indep_left
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    Measurable.of_discrete.aemeasurable).2 ?_
  have hL : P.map (fun p : Bool × Bool ↦ (p.2, xor p.1 p.2)) =
      P.map (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) := by
    conv_lhs => rw [← hswap, Measure.map_map Measurable.of_discrete measurable_swap]
    congr 1; funext ⟨a, b⟩; simp [Bool.xor_comm]
  have hR1 : P.map (fun p : Bool × Bool ↦ p.2) = P.map (fun p : Bool × Bool ↦ p.1) := by
    conv_lhs => rw [← hswap, Measure.map_map measurable_snd measurable_swap]
    rfl
  rw [hL, (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable).1 hind, hR1]

private lemma mutualInfoRV_xor_self_bool :
    mutualInfoRV (fun p : Bool × Bool ↦ xor p.1 p.2)
      (fun p : Bool × Bool ↦ xor p.1 p.2)
      (uniformBoolMeasure.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2) := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  have hmap : P.map (fun p : Bool × Bool ↦ (xor p.1 p.2, xor p.1 p.2)) =
      diagonalBoolMeasure := by
    rw [diagonalBoolMeasure_def]
    have hP_xor : P.map (fun p : Bool × Bool ↦ xor p.1 p.2) = uniformBoolMeasure := by
      refine Measure.ext_of_singleton fun b ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
      have hset : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {b} =
          ({(false, b)} : Set (Bool × Bool)) ∪ {(true, !b)} := by
        ext ⟨a, c⟩; cases a <;> cases b <;> cases c <;> simp
      rw [hset, measure_union (by cases b <;> simp) (measurableSet_singleton _),
        ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
        Measure.prod_prod, Measure.prod_prod,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
      have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
      rw [h4, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [← hP_xor, Measure.map_map (by fun_prop) Measurable.of_discrete]
    rfl
  rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]

/-- **Non-degenerate finite witness for feature synergy and GIB dominance**: on
$P = \mathrm{uniformBoolMeasure} \otimes \mathrm{uniformBoolMeasure}$ over `Bool × Bool`, with
features $X_0(p) = p_1$, $X_1(p) = p_2$, target $Y(p) = p_1 \oplus p_2$, representation
$T = \mathrm{id}$, and $\beta = 1$:
1. `featureSynergyReal X Y P = Real.log 2 > 0`,
2. `gibObjectiveReal X Y Y Y P 1 = Real.log 2`,
3. `ibObjectiveReal (fun p i ↦ X i p) id Y P 1 = -Real.log 2`,
4. `ibObjectiveReal (fun p i ↦ X i p) id Y P 1 < gibObjectiveReal X Y Y Y P 1`. -/
private theorem exists_gibObjectiveReal_ge_ibObjectiveReal_witness :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : ∀ _ : Fin 2, Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    featureSynergyReal X Y P = Real.log 2 ∧
    gibObjectiveReal X Y Y Y P 1 = Real.log 2 ∧
    ibObjectiveReal (fun p i ↦ X i p) id Y P 1 = -Real.log 2 ∧
    ibObjectiveReal (fun p i ↦ X i p) id Y P 1 < gibObjectiveReal X Y Y Y P 1 := by
  intro P X Y
  have hI0 : mutualInfoRV (X 0) Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      Measurable.of_discrete.aemeasurable).2 uniformBool_prod_xor_indep_left
  have hI1 : mutualInfoRV (X 1) Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      Measurable.of_discrete.aemeasurable).2 uniformBool_prod_xor_indep_right
  have hYY : (mutualInfoRV Y Y P).toReal = Real.log 2 := by
    rw [mutualInfoRV_xor_self_bool, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
  have hH_X : shannonEntropyRVReal (fun p : Bool × Bool ↦ (p.1, p.2)) P = 2 * Real.log 2 := by
    have hid : (fun p : Bool × Bool ↦ (p.1, p.2)) = id := rfl
    rw [hid, shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_def,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hsing : ∀ a b : Bool, P.real {(a, b)} = 4⁻¹ := fun a b ↦ by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton, ENNReal.toReal_mul,
        ENNReal.toReal_inv]
      norm_num
    simp only [hsing, Real.negMulLog, Fintype.sum_bool]
    rw [show Real.log (4⁻¹ : ℝ) = -(2 * Real.log 2) by
      rw [Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
    ring
  have hYY_ent : shannonEntropyRVReal Y P = Real.log 2 := by
    have h1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (U := Y) (V := Y) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h2 : condEntropyRVReal Y Y P = 0 :=
      condEntropyRVReal_comp_self (g := id) (P := P) measurable_id
        Measurable.of_discrete.aemeasurable
    linarith
  have hXY_mi : (mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) Y P).toReal = Real.log 2 := by
    rw [mutualInfoRV_comm (measurable_fst.prodMk measurable_snd).aemeasurable
        Measurable.of_discrete.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
        (measurable_fst.prodMk measurable_snd).aemeasurable,
      show Y = (fun q : Bool × Bool ↦ xor q.1 q.2) ∘ fun p : Bool × Bool ↦ (p.1, p.2) from rfl,
      condEntropyRVReal_comp_self Measurable.of_discrete
        (measurable_fst.prodMk measurable_snd).aemeasurable,
      sub_zero]
    exact hYY_ent
  have hXX_mi :
      (mutualInfoRV (fun p i ↦ X i p) id P).toReal = 2 * Real.log 2 := by
    let e2 : (∀ i : Fin 2, Bool) ≃ᵐ Bool × Bool :=
      { toEquiv :=
          { toFun := fun f ↦ (f 0, f 1)
            invFun := fun p i ↦ if i = 0 then p.1 else p.2
            left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have heq : mutualInfoRV (fun p i ↦ X i p) id P =
        mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) id P := by
      have hid : (fun p : Bool × Bool ↦ (p.1, p.2)) = e2 ∘ fun p i ↦ X i p := by
        funext ⟨a, b⟩; rfl
      rw [hid]
      exact (mutualInfoRV_comp_equiv_left e2 (U := fun p i ↦ X i p) (V := id) (P := P)
        (aemeasurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete.aemeasurable)
        measurable_id.aemeasurable).symm
    have hid_ent : condEntropyRVReal (id : Bool × Bool → Bool × Bool) id P = 0 :=
      condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable
    rw [heq, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (measurable_fst.prodMk measurable_snd).aemeasurable measurable_id.aemeasurable]
    change shannonEntropyRVReal (fun p : Bool × Bool ↦ (p.1, p.2)) P -
      condEntropyRVReal (id : Bool × Bool → Bool × Bool) id P = _
    rw [hid_ent, sub_zero, hH_X]
  have hTY_mi : (mutualInfoRV id Y P).toReal = Real.log 2 := by
    rw [show (id : Bool × Bool → Bool × Bool) = fun p ↦ (p.1, p.2) from rfl, hXY_mi]
  have hSyn : featureSynergyReal X Y P = Real.log 2 := by
    rw [featureSynergyReal_two (fun _ ↦ Measurable.of_discrete.aemeasurable)
      Measurable.of_discrete.aemeasurable, hI0, hI1, ENNReal.toReal_zero]
    change (mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) Y P).toReal - 0 - 0 = Real.log 2
    rw [hXY_mi]
    ring
  have hGIB : gibObjectiveReal X Y Y Y P 1 = Real.log 2 := by
    have hrem0 : mutualInfoRV (fun p j ↦ X ((0 : Fin 2).succAbove j) p) Y P = 0 := by
      let e0 : (∀ _ : Fin 1, Bool) ≃ᵐ Bool :=
        { toEquiv :=
            { toFun := fun f ↦ f 0
              invFun := fun b _ ↦ b
              left_inv := fun f ↦ funext fun j ↦ by cases Fin.eq_zero j; rfl
              right_inv := fun _ ↦ rfl }
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      have hcomp : X 1 = e0 ∘ fun p j ↦ X ((0 : Fin 2).succAbove j) p := rfl
      rw [← hI1, hcomp]
      exact (mutualInfoRV_comp_equiv_left e0
        (U := fun p j ↦ X ((0 : Fin 2).succAbove j) p) (V := Y) (P := P)
        (aemeasurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete.aemeasurable)
        Measurable.of_discrete.aemeasurable).symm
    have hrem1 : mutualInfoRV (fun p j ↦ X ((1 : Fin 2).succAbove j) p) Y P = 0 := by
      let e1 : (∀ _ : Fin 1, Bool) ≃ᵐ Bool :=
        { toEquiv :=
            { toFun := fun f ↦ f 0
              invFun := fun b _ ↦ b
              left_inv := fun f ↦ funext fun j ↦ by cases Fin.eq_zero j; rfl
              right_inv := fun _ ↦ rfl }
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      have hcomp : X 0 = e1 ∘ fun p j ↦ X ((1 : Fin 2).succAbove j) p := rfl
      rw [← hI0, hcomp]
      exact (mutualInfoRV_comp_equiv_left e1
        (U := fun p j ↦ X ((1 : Fin 2).succAbove j) p) (V := Y) (P := P)
        (aemeasurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete.aemeasurable)
        Measurable.of_discrete.aemeasurable).symm
    rw [gibObjectiveReal_def, Fin.sum_univ_two, hYY, hrem0, hrem1, hI0, hI1]
    simp
  have hIB : ibObjectiveReal (fun p i ↦ X i p) id Y P 1 = -Real.log 2 := by
    rw [ibObjectiveReal_def, hTY_mi, hXX_mi]
    norm_num
    ring
  refine ⟨hSyn, hGIB, hIB, ?_⟩
  rw [hIB, hGIB]
  linarith [Real.log_pos one_lt_two]

end Witnesses

end PaperLib.InformationTheory

end
