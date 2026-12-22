module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Correlated Boolean Sources, Level-$k$ Projections, and Output KL Divergence

Core definitions and exact output distribution formulas for $\rho$-correlated uniform Boolean
sources $(X, Y) \sim P_\rho$ on $(\iota \to \mathrm{Bool})^2$ ($\rho \in [-1, 1]$), homogeneous
level-$k$ Walsh polynomials (`BooleanFunction.IsLevelK`), degree-$1$ signed dictator rigidity,
non-character level-$2$ Boolean functions (`BooleanFunction.nonParityLevelTwo`), pushforward joint
output distributions (`BooleanFunction.outputJointPMF`, `BooleanFunction.outputJointMeasure`,
`BooleanFunction.realOutputJointMeasure`, `BooleanFunction.realOutputJointFamily`,
`BooleanFunction.oneFunJointMeasure`), and exact output Kullback–Leibler divergence formulas.

## Main declarations

- Level-$k$: `BooleanFunction.IsLevelK`, `BooleanFunction.isLevelK_walshChar`,
  `BooleanFunction.IsLevelK.noiseOp_eq_of_pos`, `BooleanFunction.IsLevelK.noiseStab_eq_of_pos`,
  `BooleanFunction.IsSignedDictator`, `BooleanFunction.isBoolValued_and_isLevelK_one_iff`,
  `BooleanFunction.nonParityLevelTwo`, `BooleanFunction.not_signed_walshChar_nonParityLevelTwo`.
- Sources & outputs: `BooleanFunction.clampCorr`, `BooleanFunction.uniformCubePMF`,
  `BooleanFunction.correlatedSourcePMF`, `BooleanFunction.correlatedSourceMeasure`,
  `BooleanFunction.outputJointPMF`, `BooleanFunction.outputJointMeasure`,
  `BooleanFunction.realOutputJointMeasure`, `BooleanFunction.realOutputJointFamily`,
  `BooleanFunction.oneFunJointMeasure`.
- Marginals & KL: `BooleanFunction.marginalPos`, `BooleanFunction.marginalNeg`,
  `BooleanFunction.crossCorrCoeff`, `BooleanFunction.klDiv_realOutputJointMeasure_eq_of_unbiased`,
  `BooleanFunction.klDiv_realOutputJointMeasure_eq_of_isLevelK`.

## References

* Jun Chen, Shun Watanabe, Lei Yu, *On The Most Discriminative Boolean Functions for Correlated
  Sources*, arXiv:2607.28162 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped BigOperators BooleanFunction ENNReal Topology

namespace BooleanFunction

open InformationTheory (klDiv binaryKL klFun convexOn_klFun klFun_apply binaryKL_zero_right
  binaryKL_one_right binaryKL_of_pos_of_lt_one klDiv_self klDiv_of_not_ac
  klDiv_of_ac_of_integrable)
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-- Cardinality of the Boolean hypercube $\iota \to \mathrm{Bool}$ equals $2^{|\iota|}$. -/
lemma card_boolCube_fintype {ι : Type*} [Fintype ι] :
    Fintype.card Ω[ι] = 2 ^ Fintype.card ι := by
  classical
  exact (@Fintype.card_congr Ω[ι] (Finset ι) instFintypeBoolCube _
    (boolSupportOrderIso ι).toEquiv).trans Fintype.card_finset

private lemma sum_boolCube_inst {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {inst : Fintype Ω[ι]} (g : Ω[ι] → M) :
    (@Finset.univ Ω[ι] inst).sum g = (@Finset.univ Ω[ι] instFintypeBoolCube).sum g :=
  Finset.sum_bij (fun x _ ↦ x) (fun x _ ↦ @Finset.mem_univ Ω[ι] instFintypeBoolCube x)
    (fun _ _ _ _ h ↦ h) (fun b _ ↦ ⟨b, @Finset.mem_univ Ω[ι] inst b, rfl⟩) (fun _ _ ↦ rfl)

/-- Row sum of `BooleanFunction.noiseKernel` equals $1$ for any `Fintype` instance on
$\iota \to \mathrm{Bool}$. -/
lemma sum_noiseKernel_right' {ι : Type*} [Fintype ι] [inst : Fintype Ω[ι]]
    (ρ : ℝ) (x : Ω[ι]) : (@Finset.univ Ω[ι] inst).sum (fun y ↦ noiseKernel ρ x y) = 1 :=
  (sum_boolCube_inst (fun y ↦ noiseKernel ρ x y)).trans (sum_noiseKernel_right ρ x)

/-- Column sum of `BooleanFunction.noiseKernel` equals $1$ for any `Fintype` instance on
$\iota \to \mathrm{Bool}$. -/
lemma sum_noiseKernel_left' {ι : Type*} [Fintype ι] [inst : Fintype Ω[ι]]
    (ρ : ℝ) (y : Ω[ι]) : (@Finset.univ Ω[ι] inst).sum (fun x ↦ noiseKernel ρ x y) = 1 :=
  (sum_boolCube_inst (fun x ↦ noiseKernel ρ x y)).trans (sum_noiseKernel_left ρ y)

/-- Self inner product of a Boolean-valued ($\pm 1$) function equals $1$. -/
lemma cubeInner_self_of_isBoolValued {ι : Type*} [Fintype ι]
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) : cubeInner f f = 1 := by
  rw [cubeInner_def]; simpa only [← sq] using hf.cubeExpect_sq

/-! ### Level-$k$ Homogeneous Walsh Functions, Signed Dictators, and Level-2 Witnesses -/

section LevelK

variable {ι : Type*}

/-- Predicate that $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is homogeneous of degree $k$. -/
def IsLevelK [Fintype ι] (k : ℕ) (f : Ω[ι] → ℝ) : Prop :=
  ∀ S : Finset ι, S.card ≠ k → fourierCoeff f S = 0

/-- Definitional unfolding of `BooleanFunction.IsLevelK`. -/
lemma isLevelK_def [Fintype ι] (k : ℕ) (f : Ω[ι] → ℝ) :
    IsLevelK k f = (∀ S : Finset ι, S.card ≠ k → fourierCoeff f S = 0) := rfl

/-- Characterization of `BooleanFunction.IsLevelK`. -/
@[simp, grind =] lemma isLevelK_iff [Fintype ι] {k : ℕ} {f : Ω[ι] → ℝ} :
    IsLevelK k f ↔ ∀ S : Finset ι, S.card ≠ k → fourierCoeff f S = 0 := Iff.rfl

/-- Every Walsh character $\chi_S$ is homogeneous of level $|S|$. -/
theorem isLevelK_walshChar [Fintype ι] (S : Finset ι) : IsLevelK S.card (walshChar S) := by
  classical
  intro T hT; rw [fourierCoeff_walshChar]
  exact ite_eq_right fun h ↦ absurd (congrArg Finset.card h.symm) hT

/-- Negating a level-$k$ function preserves level-$k$ homogeneity. -/
theorem IsLevelK.neg [Fintype ι] {k : ℕ} {f : Ω[ι] → ℝ} (hf : IsLevelK k f) :
    IsLevelK k (fun x ↦ -f x) := fun S hS ↦ by rw [fourierCoeff_neg, hf S hS, neg_zero]

/-- Scaling a level-$k$ function preserves level-$k$ homogeneity. -/
theorem IsLevelK.smul [Fintype ι] {k : ℕ} (c : ℝ) {f : Ω[ι] → ℝ} (hf : IsLevelK k f) :
    IsLevelK k (fun x ↦ c * f x) := fun S hS ↦ by rw [fourierCoeff_smul, hf S hS, mul_zero]

/-- Sum of two level-$k$ functions is level-$k$. -/
theorem IsLevelK.add [Fintype ι] {k : ℕ} {f g : Ω[ι] → ℝ} (hf : IsLevelK k f)
    (hg : IsLevelK k g) : IsLevelK k (fun x ↦ f x + g x) := fun S hS ↦ by
  rw [fourierCoeff_add, hf S hS, hg S hS, add_zero]

/-- Difference of two level-$k$ functions is level-$k$. -/
theorem IsLevelK.sub [Fintype ι] {k : ℕ} {f g : Ω[ι] → ℝ} (hf : IsLevelK k f)
    (hg : IsLevelK k g) : IsLevelK k (fun x ↦ f x - g x) := fun S hS ↦ by
  rw [fourierCoeff_sub, hf S hS, hg S hS, sub_zero]

/-- Every level-$k$ function has Walsh–Fourier degree at most $k$. -/
theorem IsLevelK.hasFourierDegreeLE [Fintype ι] {k : ℕ} {f : Ω[ι] → ℝ} (hf : IsLevelK k f) :
    HasFourierDegreeLE k f := fun S hS ↦ hf S (Nat.ne_of_gt hS)

/-- A level-$k$ function with $k > 0$ is unbiased: $\widehat{f}(\emptyset) = 0$. -/
theorem IsLevelK.fourierCoeff_empty_of_pos [Fintype ι] {k : ℕ} (hk : 0 < k) {f : Ω[ι] → ℝ}
    (hf : IsLevelK k f) : fourierCoeff f ∅ = 0 := hf ∅ (by rw [Finset.card_empty]; exact hk.ne)

private lemma fourierWeight_ne_eq_zero [Fintype ι] {k : ℕ} {f : Ω[ι] → ℝ} (hf : IsLevelK k f)
    {j : ℕ} (hjk : j ≠ k) : fourierWeight j f = 0 := Finset.sum_eq_zero fun S hS ↦ by
  rw [hf S ((Finset.mem_powersetCard.mp hS).2 ▸ hjk), sq, zero_mul]

/-- Every Boolean-valued ($\pm 1$) level-$k$ function has level-$k$ Fourier weight $W^k[f] = 1$. -/
theorem IsLevelK.fourierWeight_self_of_isBoolValued [Fintype ι] {k : ℕ} {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf : IsLevelK k f) : fourierWeight k f = 1 := by
  have hsum := (sum_fourierWeight_eq f).trans hf_bool.cubeExpect_sq
  by_cases hk : k ∈ Finset.range (Fintype.card ι + 1)
  · rwa [Finset.sum_eq_single k (fun j _ hjk ↦ fourierWeight_ne_eq_zero hf hjk)
      (fun h ↦ absurd hk h)] at hsum
  · linarith [Finset.sum_eq_zero fun j (hj : j ∈ Finset.range (Fintype.card ι + 1)) ↦
      fourierWeight_ne_eq_zero hf (fun hjk ↦ hk (hjk ▸ hj))]

/-- Eigenfunction identity $T_\rho f = \rho^k f$ for level-$k$ functions ($k > 0$). -/
theorem IsLevelK.noiseOp_eq_of_pos [Fintype ι] {k : ℕ} (hk : 0 < k) {f : Ω[ι] → ℝ}
    (hf : IsLevelK k f) (ρ : ℝ) : noiseOp ρ f = fun x ↦ ρ ^ k * f x := by
  ext x; have h0 := hf.fourierCoeff_empty_of_pos hk
  rw [noiseOp_def, fourier_inversion f x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S = ∅
  · subst hS; simp [h0]
  · by_cases hcard : S.card = k <;> [rw [hcard]; rw [hf S hcard]] <;> ring

/-- Noise stability identity $\mathrm{Stab}_\rho(f) = \rho^k W^k[f]$ for level-$k$ ($k > 0$). -/
theorem IsLevelK.noiseStab_eq_of_pos [Fintype ι] {k : ℕ} (hk : 0 < k) {f : Ω[ι] → ℝ}
    (hf : IsLevelK k f) (ρ : ℝ) : noiseStab ρ f = ρ ^ k * fourierWeight k f := by
  rw [noiseStab_def, hf.noiseOp_eq_of_pos hk ρ]
  simp_rw [cubeInner_def, mul_left_comm (f _) (ρ ^ k), ← sq, cubeExpect_smul,
    ← sum_fourierWeight_eq f]
  by_cases hkmem : k ∈ Finset.range (Fintype.card ι + 1)
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ fourierWeight_ne_eq_zero hf hjk)
      (fun h ↦ absurd hkmem h)]
  · have hlt : Fintype.card ι < k := by
      simp only [Finset.mem_range, not_lt] at hkmem; exact Nat.lt_of_succ_le hkmem
    rw [Finset.sum_eq_zero fun j (hj : j ∈ Finset.range (Fintype.card ι + 1)) ↦
      fourierWeight_ne_eq_zero hf (fun hjk ↦ hkmem (hjk ▸ hj)),
      show fourierWeight k f = 0 by
        rw [fourierWeight_def, Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty], mul_zero]

/-- For Boolean-valued ($\pm 1$) level-$k$ functions ($k > 0$), $\mathrm{Stab}_\rho(f) = \rho^k$. -/
theorem IsLevelK.noiseStab_eq_of_isBoolValued [Fintype ι] {k : ℕ} (hk : 0 < k) {f : Ω[ι] → ℝ}
    (hf_bool : IsBoolValued f) (hf : IsLevelK k f) (ρ : ℝ) : noiseStab ρ f = ρ ^ k := by
  rw [hf.noiseStab_eq_of_pos hk ρ, hf.fourierWeight_self_of_isBoolValued hf_bool, mul_one]

/-- Predicate that $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is a signed dictator. -/
def IsSignedDictator (f : Ω[ι] → ℝ) : Prop :=
  ∃ i : ι, (f = fun x ↦ σ (x i)) ∨ (f = fun x ↦ -σ (x i))

/-- Definitional unfolding of `BooleanFunction.IsSignedDictator`. -/
lemma isSignedDictator_def (f : Ω[ι] → ℝ) :
    IsSignedDictator f = ∃ i : ι, (f = fun x ↦ σ (x i)) ∨ (f = fun x ↦ -σ (x i)) := rfl

/-- Characterization of `BooleanFunction.IsSignedDictator`. -/
@[simp, grind =] lemma isSignedDictator_iff {f : Ω[ι] → ℝ} :
    IsSignedDictator f ↔ ∃ i : ι, (f = fun x ↦ σ (x i)) ∨ (f = fun x ↦ -σ (x i)) := Iff.rfl

/-- **Level-1 Boolean Classification**: $f$ is Boolean-valued ($\pm 1$) and level-$1$ homogeneous
iff $f$ is a signed dictator. -/
theorem isBoolValued_and_isLevelK_one_iff [Fintype ι] {f : Ω[ι] → ℝ} :
    IsBoolValued f ∧ IsLevelK 1 f ↔ IsSignedDictator f := by
  refine ⟨fun ⟨hf_bool, hf1⟩ ↦ ?_, fun hdict ↦ ?_⟩
  · have hc := isBoolValued_and_hasFourierDegreeLE_one_iff.mp ⟨hf_bool, hf1.hasFourierDegreeLE⟩
    have h0 := hf1.fourierCoeff_empty_of_pos Nat.one_pos
    rcases isSignedDictatorOrConst_iff.mp hc with rfl | rfl | ⟨i, hi⟩
    · simp at h0
    · simp at h0
    · exact isSignedDictator_iff.mpr ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := isSignedDictator_iff.mp hdict
    have hc := isBoolValued_and_hasFourierDegreeLE_one_iff.mpr
      (isSignedDictatorOrConst_iff.mpr (Or.inr (Or.inr ⟨i, hi⟩)))
    refine ⟨hc.1, fun S hS ↦ ?_⟩
    rcases Nat.lt_trichotomy S.card 1 with hlt | heq | hgt
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
      have hwi : (fun x : Ω[ι] ↦ σ (x i)) = walshChar {i} :=
        funext fun x ↦ (walshChar_singleton i x).symm
      rcases hi with rfl | rfl
      · rw [fourierCoeff_empty, hwi, cubeExpect_walshChar,
          ite_eq_left (Finset.singleton_nonempty i)]
      · rw [fourierCoeff_neg, fourierCoeff_empty, hwi, cubeExpect_walshChar,
          ite_eq_left (Finset.singleton_nonempty i), neg_zero]
    · exact absurd heq hS
    · exact hc.2 S hgt

/-- Non-character level-$2$ Boolean function on $\{0, 1\}^4$. -/
def nonParityLevelTwo : (Fin 4 → Bool) → ℝ := fun x ↦ (1 / 2 : ℝ) *
  (walshChar {0, 2} x + walshChar {0, 3} x + walshChar {1, 2} x - walshChar {1, 3} x)

/-- Definitional unfolding of `BooleanFunction.nonParityLevelTwo`. -/
lemma nonParityLevelTwo_def : nonParityLevelTwo = fun x : Fin 4 → Bool ↦ (1 / 2 : ℝ) *
    (walshChar {0, 2} x + walshChar {0, 3} x + walshChar {1, 2} x - walshChar {1, 3} x) := rfl

/-- Pointwise evaluation of `BooleanFunction.nonParityLevelTwo`. -/
@[simp, grind =] lemma nonParityLevelTwo_apply (x : Fin 4 → Bool) :
    nonParityLevelTwo x = (1 / 2 : ℝ) *
      (walshChar {0, 2} x + walshChar {0, 3} x + walshChar {1, 2} x - walshChar {1, 3} x) := rfl

private lemma walshChar_pair_fin4 (a b : Fin 4) (hab : a ≠ b) (x : Fin 4 → Bool) :
    walshChar ({a, b} : Finset (Fin 4)) x = σ (x a) * σ (x b) := by
  rw [walshChar_insert (Finset.notMem_singleton.mpr hab), walshChar_singleton]

/-- `BooleanFunction.nonParityLevelTwo` takes values in $\{1, -1\}$. -/
theorem isBoolValued_nonParityLevelTwo : IsBoolValued nonParityLevelTwo := by
  intro x; rw [nonParityLevelTwo_apply, walshChar_pair_fin4 0 2 (by decide),
    walshChar_pair_fin4 0 3 (by decide), walshChar_pair_fin4 1 2 (by decide),
    walshChar_pair_fin4 1 3 (by decide)]
  rcases boolSign_eq_one_or_neg_one (x 0) with h0 | h0 <;>
    rcases boolSign_eq_one_or_neg_one (x 1) with h1 | h1 <;>
    rcases boolSign_eq_one_or_neg_one (x 2) with h2 | h2 <;>
    rcases boolSign_eq_one_or_neg_one (x 3) with h3 | h3 <;> rw [h0, h1, h2, h3] <;> norm_num

/-- `BooleanFunction.nonParityLevelTwo` is homogeneous of Walsh–Fourier level $2$. -/
theorem isLevelK_two_nonParityLevelTwo : IsLevelK 2 nonParityLevelTwo := by
  have h02 : IsLevelK 2 (walshChar ({0, 2} : Finset (Fin 4))) := by
    simpa using isLevelK_walshChar ({0, 2} : Finset (Fin 4))
  have h03 : IsLevelK 2 (walshChar ({0, 3} : Finset (Fin 4))) := by
    simpa using isLevelK_walshChar ({0, 3} : Finset (Fin 4))
  have h12 : IsLevelK 2 (walshChar ({1, 2} : Finset (Fin 4))) := by
    simpa using isLevelK_walshChar ({1, 2} : Finset (Fin 4))
  have h13 : IsLevelK 2 (walshChar ({1, 3} : Finset (Fin 4))) := by
    simpa using isLevelK_walshChar ({1, 3} : Finset (Fin 4))
  exact (((h02.add h03).add h12).sub h13).smul (1 / 2 : ℝ)

/-- `BooleanFunction.nonParityLevelTwo` is not equal to $\pm \chi_S$ for
$S \subseteq \mathrm{Fin}\,4$. -/
theorem not_signed_walshChar_nonParityLevelTwo : ¬ ∃ S : Finset (Fin 4),
    (nonParityLevelTwo = walshChar S) ∨ (nonParityLevelTwo = fun x ↦ -walshChar S x) := by
  have h03 : ({0, 3} : Finset (Fin 4)) ≠ {0, 2} := by decide
  have h12 : ({1, 2} : Finset (Fin 4)) ≠ {0, 2} := by decide
  have h13 : ({1, 3} : Finset (Fin 4)) ≠ {0, 2} := by decide
  rintro ⟨S, hS | hS⟩ <;>
    have hc := congrArg (fun f ↦ fourierCoeff f ({0, 2} : Finset (Fin 4))) hS <;>
    simp only [nonParityLevelTwo_def, fourierCoeff_smul, fourierCoeff_sub, fourierCoeff_add,
      fourierCoeff_neg, fourierCoeff_walshChar, h03, h12, h13, ↓reduceIte] at hc <;>
    split_ifs at hc <;> norm_num at hc

end LevelK

/-! ### Correlation Clamping and Correlated Uniform Boolean Sources -/

section CorrelatedSources

/-- Clamping map $\mathrm{clampCorr}(\rho) := \max(-1, \min(1, \rho))$ onto $[-1, 1]$. -/
def clampCorr (ρ : ℝ) : ℝ := max (-1) (min 1 ρ)

/-- Definitional unfolding of `BooleanFunction.clampCorr`. -/
lemma clampCorr_def (ρ : ℝ) : clampCorr ρ = max (-1) (min 1 ρ) := rfl

/-- `BooleanFunction.clampCorr` is the identity on $[-1, 1]$. -/
@[simp] lemma clampCorr_of_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : clampCorr ρ = ρ := by
  rw [clampCorr_def, min_eq_right hρ.2, max_eq_right hρ.1]

/-- Lower bound $-1 \le \mathrm{clampCorr}(\rho)$. -/
@[simp] lemma neg_one_le_clampCorr (ρ : ℝ) : -1 ≤ clampCorr ρ := le_max_left _ _

/-- Upper bound $\mathrm{clampCorr}(\rho) \le 1$. -/
@[simp] lemma clampCorr_le_one (ρ : ℝ) : clampCorr ρ ≤ 1 := max_le (by norm_num) (min_le_left _ _)

/-- `BooleanFunction.clampCorr` takes values in $[-1, 1]$. -/
lemma clampCorr_mem_Icc (ρ : ℝ) : clampCorr ρ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨neg_one_le_clampCorr ρ, clampCorr_le_one ρ⟩

/-- Absolute value bound $|\mathrm{clampCorr}(\rho)| \le 1$. -/
@[simp] lemma abs_clampCorr_le_one (ρ : ℝ) : |clampCorr ρ| ≤ 1 := abs_le.mpr (clampCorr_mem_Icc ρ)

/-- On $(-1, 1)$, `BooleanFunction.clampCorr` agrees locally with the identity. -/
lemma clampCorr_eventuallyEq_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    clampCorr =ᶠ[𝓝 ρ] fun r ↦ r := by
  filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
  exact clampCorr_of_mem_Icc (Set.Ioo_subset_Icc_self hr)

/-- Sum of uniform hypercube weights $2^{-|\iota|}$ over $\iota \to \mathrm{Bool}$ equals $1$. -/
lemma sum_uniformCube_eq_one (ι : Type*) [Fintype ι] :
    (∑ _ : Ω[ι], ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_boolCube_fintype, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow,
    Nat.cast_ofNat, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Uniform PMF on $\iota \to \mathrm{Bool}$, assigning mass $2^{-|\iota|}$ to each point. -/
def uniformCubePMF (ι : Type*) [Fintype ι] : PMF Ω[ι] :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹) (sum_uniformCube_eq_one ι)

/-- Definitional unfolding of `BooleanFunction.uniformCubePMF`. -/
lemma uniformCubePMF_def (ι : Type*) [Fintype ι] : uniformCubePMF ι = PMF.ofFintype
    (fun _ : Ω[ι] ↦ ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹) (sum_uniformCube_eq_one ι) := rfl

/-- Pointwise evaluation of `BooleanFunction.uniformCubePMF`. -/
@[simp, grind =] lemma uniformCubePMF_apply (ι : Type*) [Fintype ι] (x : Ω[ι]) :
    uniformCubePMF ι x = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ := rfl

/-- Total mass of the $\rho$-correlated source weights on $(\iota \to \mathrm{Bool})^2$ equals
$1$. -/
lemma sum_correlatedSource_eq_one (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ p : Ω[ι] × Ω[ι],
      ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2)) = 1 := by
  have hnn : ∀ p : Ω[ι] × Ω[ι], 0 ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2 :=
    fun p ↦ mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) p.1 p.2)
  have hrow : ∀ x : Ω[ι], (∑ y : Ω[ι], ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ x y) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ := fun x ↦ by rw [← Finset.mul_sum, sum_noiseKernel_right,
        mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hnn p, Fintype.sum_prod_type]; simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, card_boolCube_fintype, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Joint PMF of $\rho$-correlated uniform Boolean strings $(X, Y)$ with mass
$2^{-|\iota|} K_\rho(x, y)$. -/
def correlatedSourcePMF (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    PMF (Ω[ι] × Ω[ι]) := PMF.ofFintype (fun p : Ω[ι] × Ω[ι] ↦
  ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2))
  (sum_correlatedSource_eq_one ι ρ hρ)

/-- Definitional unfolding of `BooleanFunction.correlatedSourcePMF`. -/
lemma correlatedSourcePMF_def (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    correlatedSourcePMF ι ρ hρ = PMF.ofFintype (fun p : Ω[ι] × Ω[ι] ↦
      ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2))
      (sum_correlatedSource_eq_one ι ρ hρ) := rfl

/-- Pointwise mass evaluation of `BooleanFunction.correlatedSourcePMF`. -/
@[simp, grind =] lemma correlatedSourcePMF_apply (ι : Type*) [Fintype ι] (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (p : Ω[ι] × Ω[ι]) : correlatedSourcePMF ι ρ hρ p =
    ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2) := rfl

/-- Product-form coordinate expression for `BooleanFunction.correlatedSourcePMF`. -/
theorem correlatedSourcePMF_apply_prod (ι : Type*) [Fintype ι] (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (x y : Ω[ι]) : correlatedSourcePMF ι ρ hρ (x, y) =
    ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ i : ι, if x i == y i then (1 + ρ) / 2 else (1 - ρ) / 2) := by
  rw [correlatedSourcePMF_apply, noiseKernel_def]; congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi, boolSign_false, boolSign_true] <;> ring

/-- Symmetry of the correlated Boolean source distribution: $P_\rho(x, y) = P_\rho(y, x)$. -/
theorem correlatedSourcePMF_symm (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : Ω[ι]) : correlatedSourcePMF ι ρ hρ (x, y) = correlatedSourcePMF ι ρ hρ (y, x) := by
  simp only [correlatedSourcePMF_apply, noiseKernel_symm]

/-- First marginal of `BooleanFunction.correlatedSourcePMF` is uniform. -/
theorem correlatedSourcePMF_fst (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourcePMF ι ρ hρ).map Prod.fst = uniformCubePMF ι := by
  ext x; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]; dsimp only
  trans (∑ y : Ω[ι], correlatedSourcePMF ι ρ hρ (x, y))
  · exact (Finset.sum_eq_single x (fun x' _ hne ↦ Finset.sum_eq_zero fun y _ ↦
      ite_eq_right fun h ↦ absurd h.symm hne) (fun h ↦ absurd (Finset.mem_univ x) h)).trans
      (by simp only [↓reduceIte])
  simp only [correlatedSourcePMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) x y),
    ← Finset.mul_sum, sum_noiseKernel_right, mul_one, uniformCubePMF_apply]

/-- Second marginal of `BooleanFunction.correlatedSourcePMF` is uniform. -/
theorem correlatedSourcePMF_snd (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourcePMF ι ρ hρ).map Prod.snd = uniformCubePMF ι := by
  ext y; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]; dsimp only
  trans (∑ x : Ω[ι], correlatedSourcePMF ι ρ hρ (x, y))
  · exact (Finset.sum_eq_single y (fun y' _ hne ↦ Finset.sum_eq_zero fun x _ ↦
      ite_eq_right fun h ↦ absurd h.symm hne) (fun h ↦ absurd (Finset.mem_univ y) h)).trans
      (by simp only [↓reduceIte])
  simp only [correlatedSourcePMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) x y),
    ← Finset.mul_sum, sum_noiseKernel_left, mul_one, uniformCubePMF_apply]

/-- Pointwise evaluation of the first marginal of `BooleanFunction.correlatedSourcePMF`. -/
theorem correlatedSourcePMF_fst_apply (ι : Type*) [Fintype ι] (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (x : Ω[ι]) : (correlatedSourcePMF ι ρ hρ).map Prod.fst x =
    ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by rw [correlatedSourcePMF_fst,
        uniformCubePMF_apply]

/-- Pointwise evaluation of the second marginal of `BooleanFunction.correlatedSourcePMF`. -/
theorem correlatedSourcePMF_snd_apply (ι : Type*) [Fintype ι] (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (y : Ω[ι]) : (correlatedSourcePMF ι ρ hρ).map Prod.snd y =
    ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by rw [correlatedSourcePMF_snd,
        uniformCubePMF_apply]

/-- Strict positivity of every configuration mass when $\rho \in (-1, 1)$. -/
theorem correlatedSourcePMF_pos_of_mem_Ioo (ι : Type*) [Fintype ι] {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (p : Ω[ι] × Ω[ι]) :
    0 < correlatedSourcePMF ι ρ (Set.Ioo_subset_Icc_self hρ) p := by
  rw [correlatedSourcePMF_apply, ENNReal.ofReal_pos, noiseKernel_def]
  refine mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ ?_)
  rcases boolSign_eq_one_or_neg_one (p.1 i) with h1 | h1 <;>
    rcases boolSign_eq_one_or_neg_one (p.2 i) with h2 | h2 <;> rw [h1, h2] <;> linarith [hρ.1, hρ.2]

/-- Probability measure associated with `BooleanFunction.correlatedSourcePMF`. -/
def correlatedSourceMeasure (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Measure (Ω[ι] × Ω[ι]) := (correlatedSourcePMF ι ρ hρ).toMeasure

/-- Definitional unfolding of `BooleanFunction.correlatedSourceMeasure`. -/
lemma correlatedSourceMeasure_def (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    correlatedSourceMeasure ι ρ hρ = (correlatedSourcePMF ι ρ hρ).toMeasure := rfl

/-- `BooleanFunction.correlatedSourceMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCorrelatedSourceMeasure (ι : Type*) [Fintype ι] (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : IsProbabilityMeasure (correlatedSourceMeasure ι ρ hρ) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Real singleton mass of `BooleanFunction.correlatedSourceMeasure`. -/
@[simp, grind =] theorem correlatedSourceMeasure_real_singleton (ι : Type*) [Fintype ι] (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (p : Ω[ι] × Ω[ι]) : (correlatedSourceMeasure ι ρ hρ).real {p} =
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2 := by
  rw [correlatedSourceMeasure_def, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), correlatedSourcePMF_apply,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (noiseKernel_nonneg (abs_le.mpr hρ) p.1 p.2))]

/-- Real-valued event probability under `BooleanFunction.correlatedSourceMeasure` as a finite sum
over configurations. -/
lemma correlatedSourceMeasure_real_eq_sum {ι : Type*} [Fintype ι]
    [inst : Fintype (Ω[ι] × Ω[ι])] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (s : Set (Ω[ι] × Ω[ι])) : (correlatedSourceMeasure ι ρ hρ).real s =
    (@Finset.univ (Ω[ι] × Ω[ι]) inst).sum
      (s.indicator fun p ↦ (correlatedSourceMeasure ι ρ hρ).real {p}) := by
  classical
  rw [Measure.real, correlatedSourceMeasure_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun p _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ p) (Set.indicator_le_self _ _ p)]
  refine Finset.sum_bij (fun p _ ↦ p) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ h) (fun b _ ↦ ⟨b, Finset.mem_univ _, rfl⟩) fun p _ ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end CorrelatedSources

/-! ### Pushforward Output Joint Distributions and One-Function Bridge -/

section OutputDistributions

variable {ι : Type*} [Fintype ι]

/-- Joint output PMF of $(f(X), g(Y))$ on $\beta \times \beta$ for a finite alphabet $\beta$. -/
def outputJointPMF {β : Type*} (f g : Ω[ι] → β) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : PMF (β × β) := (correlatedSourcePMF ι ρ hρ).map (Prod.map f g)

/-- Definitional unfolding of `BooleanFunction.outputJointPMF`. -/
lemma outputJointPMF_def {β : Type*} (f g : Ω[ι] → β) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    outputJointPMF f g ρ hρ = (correlatedSourcePMF ι ρ hρ).map (Prod.map f g) := rfl

/-- Pointwise mass evaluation of `BooleanFunction.outputJointPMF`. -/
@[simp, grind =] lemma outputJointPMF_apply {β : Type*} [DecidableEq β]
    (f g : Ω[ι] → β) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (b : β × β) :
    outputJointPMF f g ρ hρ b =
      ∑ p : Ω[ι] × Ω[ι], if b = (f p.1, g p.2) then correlatedSourcePMF ι ρ hρ p else 0 := by
  rw [outputJointPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hb : b = (f p.1, g p.2)
  · have hb' : b = Prod.map f g p := hb; rw [ite_eq_left hb', ite_eq_left hb]
  · have hb' : ¬(b = Prod.map f g p) := hb; rw [ite_eq_right hb', ite_eq_right hb]

/-- Joint output probability measure of $(f(X), g(Y))$ on $\beta \times \beta$. -/
def outputJointMeasure {β : Type*} [MeasurableSpace β] (f g : Ω[ι] → β) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : Measure (β × β) := (outputJointPMF f g ρ hρ).toMeasure

/-- Definitional unfolding of `BooleanFunction.outputJointMeasure`. -/
lemma outputJointMeasure_def {β : Type*} [MeasurableSpace β] (f g : Ω[ι] → β)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    outputJointMeasure f g ρ hρ = (outputJointPMF f g ρ hρ).toMeasure := rfl

/-- `BooleanFunction.outputJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureOutputJointMeasure {β : Type*} [MeasurableSpace β]
    (f g : Ω[ι] → β) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (outputJointMeasure f g ρ hρ) := PMF.toMeasure.isProbabilityMeasure _

/-- `BooleanFunction.outputJointMeasure` equals the pushforward along `Prod.map f g`. -/
theorem outputJointMeasure_eq_map {β : Type*} [MeasurableSpace β]
    (f g : Ω[ι] → β) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    outputJointMeasure f g ρ hρ = (correlatedSourceMeasure ι ρ hρ).map (Prod.map f g) := by
  rw [outputJointMeasure_def, outputJointPMF_def, correlatedSourceMeasure_def,
    PMF.toMeasure_map (Prod.map f g) (correlatedSourcePMF ι ρ hρ) (measurable_of_finite _)]

/-- Real-valued joint output probability measure of $(f(X), g(Y))$ on $\mathbb{R}^2$. -/
def realOutputJointMeasure (f g : Ω[ι] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Measure (ℝ × ℝ) := (correlatedSourceMeasure ι ρ hρ).map (Prod.map f g)

/-- Definitional unfolding of `BooleanFunction.realOutputJointMeasure`. -/
lemma realOutputJointMeasure_def (f g : Ω[ι] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    realOutputJointMeasure f g ρ hρ = (correlatedSourceMeasure ι ρ hρ).map (Prod.map f g) := rfl

/-- `BooleanFunction.realOutputJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRealOutputJointMeasure (f g : Ω[ι] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : IsProbabilityMeasure (realOutputJointMeasure f g ρ hρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite (Prod.map f g)).aemeasurable).mpr
    inferInstance

/-- Real singleton mass of `BooleanFunction.realOutputJointMeasure`. -/
theorem realOutputJointMeasure_real_singleton (f g : Ω[ι] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : ℝ) : (realOutputJointMeasure f g ρ hρ).real {(u, v)} =
    ∑ p : Ω[ι] × Ω[ι], if f p.1 = u ∧ g p.2 = v then
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ p.1 p.2 else 0 := by
  rw [realOutputJointMeasure_def, map_measureReal_apply (measurable_of_finite _)
    (measurableSet_singleton _), correlatedSourceMeasure_real_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hp : f p.1 = u ∧ g p.2 = v
  · rw [Set.indicator_of_mem (Prod.ext hp.1 hp.2), ite_eq_left hp,
      correlatedSourceMeasure_real_singleton]
  · rw [Set.indicator_of_notMem (fun h : p ∈ Prod.map f g ⁻¹' {(u, v)} ↦
      hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩), ite_eq_right hp]

/-- Vanishing of `BooleanFunction.realOutputJointMeasure` outside $\{1, -1\}^2$ for Boolean
functions. -/
theorem realOutputJointMeasure_real_singleton_eq_zero_of_not_boolValued {f g : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {u v : ℝ}
    (huv : (u ≠ 1 ∧ u ≠ -1) ∨ (v ≠ 1 ∧ v ≠ -1)) :
    (realOutputJointMeasure f g ρ hρ).real {(u, v)} = 0 := by
  rw [realOutputJointMeasure_real_singleton]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; split_ifs with hp
  · exfalso; rcases huv with ⟨hu1, hum1⟩ | ⟨hv1, hvm1⟩
    · rcases hf p.1 with h1 | hm1 <;>
        [exact hu1 (hp.1.symm.trans h1); exact hum1 (hp.1.symm.trans hm1)]
    · rcases hg p.2 with h1 | hm1 <;>
        [exact hv1 (hp.2.symm.trans h1); exact hvm1 (hp.2.symm.trans hm1)]
  · rfl

/-- Swapping coordinates of `BooleanFunction.realOutputJointMeasure` exchanges $f$ and $g$. -/
theorem realOutputJointMeasure_swap (f g : Ω[ι] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (realOutputJointMeasure f g ρ hρ).map Prod.swap = realOutputJointMeasure g f ρ hρ := by
  rw [realOutputJointMeasure_def, realOutputJointMeasure_def,
    Measure.map_map measurable_swap (measurable_of_finite _)]
  have hswap : (correlatedSourceMeasure ι ρ hρ).map Prod.swap = correlatedSourceMeasure ι ρ hρ := by
    rw [correlatedSourceMeasure_def, PMF.toMeasure_map Prod.swap _ measurable_swap]
    congr 1; ext p; rw [PMF.map_apply, tsum_eq_single p.swap]
    · rw [Prod.swap_swap, ite_eq_left rfl, correlatedSourcePMF_apply, correlatedSourcePMF_apply,
        Prod.fst_swap, Prod.snd_swap, noiseKernel_symm]
    · intro q hq; exact ite_eq_right fun h ↦ absurd (by rw [h]; ext <;> rfl) hq
  conv_rhs => rw [← hswap, Measure.map_map (measurable_of_finite _) measurable_swap]
  rfl

/-- Simultaneous sign negation pushes `BooleanFunction.realOutputJointMeasure` forward by
$(u, v) \mapsto (-u, -v)$. -/
theorem realOutputJointMeasure_neg_neg (f g : Ω[ι] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    realOutputJointMeasure (fun x ↦ -f x) (fun y ↦ -g y) ρ hρ =
      (realOutputJointMeasure f g ρ hρ).map (Prod.map Neg.neg Neg.neg) := by
  rw [realOutputJointMeasure_def, realOutputJointMeasure_def,
    Measure.map_map (measurable_neg.prodMap measurable_neg) (measurable_of_finite _)]
  rfl

/-- Real-parameter family $r \mapsto P_{\mathrm{clampCorr}(r)}^{(f, g)}$ on $\mathbb{R}^2$. -/
def realOutputJointFamily (f g : Ω[ι] → ℝ) (r : ℝ) : Measure (ℝ × ℝ) :=
  realOutputJointMeasure f g (clampCorr r) (clampCorr_mem_Icc r)

/-- Definitional unfolding of `BooleanFunction.realOutputJointFamily`. -/
lemma realOutputJointFamily_def (f g : Ω[ι] → ℝ) (r : ℝ) : realOutputJointFamily f g r =
    realOutputJointMeasure f g (clampCorr r) (clampCorr_mem_Icc r) := rfl

/-- For every $r \in \mathbb{R}$, `BooleanFunction.realOutputJointFamily f g r` is a probability
measure. -/
instance instIsProbabilityMeasureRealOutputJointFamily (f g : Ω[ι] → ℝ) (r : ℝ) :
    IsProbabilityMeasure (realOutputJointFamily f g r) :=
  instIsProbabilityMeasureRealOutputJointMeasure f g (clampCorr r) (clampCorr_mem_Icc r)

/-- On $[-1, 1]$, `BooleanFunction.realOutputJointFamily` agrees with
`BooleanFunction.realOutputJointMeasure`. -/
@[simp] theorem realOutputJointFamily_eq_of_mem_Icc (f g : Ω[ι] → ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    realOutputJointFamily f g r = realOutputJointMeasure f g r hr := by
  rw [realOutputJointFamily_def]; simp only [clampCorr_of_mem_Icc hr]

/-- Joint distribution of $(f(X), Y)$ on $\mathbb{R} \times (\iota \to \mathrm{Bool})$. -/
def oneFunJointMeasure (f : Ω[ι] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Measure (ℝ × Ω[ι]) := (correlatedSourceMeasure ι ρ hρ).map (fun p ↦ (f p.1, p.2))

/-- Definitional unfolding of `BooleanFunction.oneFunJointMeasure`. -/
lemma oneFunJointMeasure_def (f : Ω[ι] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    oneFunJointMeasure f ρ hρ = (correlatedSourceMeasure ι ρ hρ).map (fun p ↦ (f p.1, p.2)) := rfl

/-- `BooleanFunction.oneFunJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureOneFunJointMeasure (f : Ω[ι] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : IsProbabilityMeasure (oneFunJointMeasure f ρ hρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

/-- Exact singleton mass $\Pr[f(X) = \sigma(u), Y = y] = 2^{-|\iota|}
\frac{1 + \sigma(u)\,T_\rho f(y)}{2}$. -/
theorem oneFunJointMeasure_real_singleton {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u : Bool) (y : Ω[ι]) :
    (oneFunJointMeasure f ρ hρ).real {(σ u, y)} =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((1 + σ u * noiseOp ρ f y) / 2) := by
  classical
  rw [oneFunJointMeasure_def, map_measureReal_apply (measurable_of_finite _)
    (measurableSet_singleton _), correlatedSourceMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp_rw [Set.indicator_apply]
  have hcol : ∀ x : Ω[ι], (∑ z : Ω[ι],
      if (x, z) ∈ (fun p : Ω[ι] × Ω[ι] ↦ (f p.1, p.2)) ⁻¹' {(σ u, y)} then
        (correlatedSourceMeasure ι ρ hρ).real {(x, z)} else 0) =
      if f x = σ u then ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ x y else 0 := fun x ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ ite_eq_right fun h ↦ hzy h.2)
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    by_cases hx : f x = σ u <;> simp [hx]
  simp_rw [hcol]
  have hind : ∀ x : Ω[ι],
      (if f x = σ u then ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ x y else 0) =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          (noiseKernel ρ x y / 2 + (σ u / 2) * (noiseKernel ρ y x * f x)) := fun x ↦ by
    rw [noiseKernel_symm ρ y x]
    have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
    have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
    rcases hf x with hx | hx <;> rcases boolSign_eq_one_or_neg_one u with hu | hu <;>
      rw [hx, hu] <;> simp only [h1m1, hm11, ↓reduceIte] <;> ring
  rw [Finset.sum_congr rfl fun x _ ↦ hind x, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_div, sum_noiseKernel_left', ← Finset.mul_sum, sum_boolCube_inst,
    ← noiseOp_eq_sum_noiseKernel]; ring

end OutputDistributions

/-! ### Marginals, Cross-Correlation, and Output Kullback–Leibler Divergence -/

section MarginalsAndKL

variable {ι : Type*} [Fintype ι]

/-- Marginal probability $\Pr[f(X) = +1] = \frac{1 + \widehat{f}(\emptyset)}{2}$ for $f$. -/
def marginalPos (f : Ω[ι] → ℝ) : ℝ := (1 + fourierCoeff f ∅) / 2

/-- Definitional unfolding of `BooleanFunction.marginalPos`. -/
lemma marginalPos_def (f : Ω[ι] → ℝ) : marginalPos f = (1 + fourierCoeff f ∅) / 2 := rfl

/-- Marginal probability $\Pr[f(X) = -1] = \frac{1 - \widehat{f}(\emptyset)}{2}$ for $f$. -/
def marginalNeg (f : Ω[ι] → ℝ) : ℝ := (1 - fourierCoeff f ∅) / 2

/-- Definitional unfolding of `BooleanFunction.marginalNeg`. -/
lemma marginalNeg_def (f : Ω[ι] → ℝ) : marginalNeg f = (1 - fourierCoeff f ∅) / 2 := rfl

/-- Normalized covariance parameter $\theta_\rho(f, g) :=
\frac{1}{4}(\langle f, T_\rho g \rangle - \widehat{f}(\emptyset)\,\widehat{g}(\emptyset))$. -/
def crossCorrCoeff (f g : Ω[ι] → ℝ) (ρ : ℝ) : ℝ :=
  (cubeInner f (noiseOp ρ g) - fourierCoeff f ∅ * fourierCoeff g ∅) / 4

/-- Definitional unfolding of `BooleanFunction.crossCorrCoeff`. -/
lemma crossCorrCoeff_def (f g : Ω[ι] → ℝ) (ρ : ℝ) : crossCorrCoeff f g ρ =
    (cubeInner f (noiseOp ρ g) - fourierCoeff f ∅ * fourierCoeff g ∅) / 4 := rfl

/-- Walsh–Fourier expansion $\theta_\rho(f, g) =
\frac{1}{4} \sum_{S \neq \emptyset} \rho^{|S|}\,\widehat{f}(S)\,\widehat{g}(S)$. -/
theorem crossCorrCoeff_eq_sum (f g : Ω[ι] → ℝ) (ρ : ℝ) : crossCorrCoeff f g ρ =
    (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty),
      ρ ^ S.card * fourierCoeff f S * fourierCoeff g S) / 4 := by
  classical
  rw [crossCorrCoeff_def, plancherel]; simp_rw [fourierCoeff_noiseOp]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
    Finset.card_empty, pow_zero, one_mul, mul_comm (fourierCoeff f ∅) (fourierCoeff g ∅),
    add_sub_cancel_left]
  congr 1; refine Finset.sum_congr ?_ fun S _ ↦ by ring
  ext S; simp [Finset.ne_empty_iff_nonempty]

/-- Symmetry of `BooleanFunction.crossCorrCoeff` in $f$ and $g$. -/
theorem crossCorrCoeff_comm (f g : Ω[ι] → ℝ) (ρ : ℝ) :
    crossCorrCoeff f g ρ = crossCorrCoeff g f ρ := by
  rw [crossCorrCoeff_def, crossCorrCoeff_def, ← cubeInner_noiseOp_left, cubeInner_comm,
    mul_comm (fourierCoeff f ∅)]

/-- Cauchy–Schwarz variance bound $|\theta_\rho(f, g)| \le
\frac{1}{4}\sqrt{\mathrm{Var}[f]}\,\sqrt{\mathrm{Var}[g]}$ for $|\rho| \le 1$. -/
theorem abs_crossCorrCoeff_le_sqrt_cubeVar (f g : Ω[ι] → ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |crossCorrCoeff f g ρ| ≤ Real.sqrt (cubeVar f) * Real.sqrt (cubeVar g) / 4 := by
  rw [crossCorrCoeff_eq_sum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  let s := Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty)
  calc |∑ S ∈ s, ρ ^ S.card * fourierCoeff f S * fourierCoeff g S|
      ≤ ∑ S ∈ s, |ρ ^ S.card * fourierCoeff f S * fourierCoeff g S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ s, |fourierCoeff f S| * |fourierCoeff g S| := by
        refine Finset.sum_le_sum fun S _ ↦ ?_; rw [abs_mul, abs_mul, abs_pow]
        have hm : |ρ| ^ S.card * |fourierCoeff f S| ≤ 1 * |fourierCoeff f S| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg ρ) hρ) (abs_nonneg _)
        rw [one_mul] at hm; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ ≤ Real.sqrt (∑ S ∈ s, |fourierCoeff f S| ^ 2) *
          Real.sqrt (∑ S ∈ s, |fourierCoeff g S| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s (fun S ↦ |fourierCoeff f S|) (fun S ↦ |fourierCoeff g S|)
    _ = Real.sqrt (cubeVar f) * Real.sqrt (cubeVar g) := by
        simp_rw [sq_abs]; rw [cubeVar_eq_sum_fourierCoeff_sq, cubeVar_eq_sum_fourierCoeff_sq]

/-- Uniform bound $|\theta_\rho(f, g)| \le 1/4$ for Boolean-valued ($\pm 1$) functions. -/
theorem abs_crossCorrCoeff_le {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) : |crossCorrCoeff f g ρ| ≤ 1 / 4 := by
  have hle := abs_crossCorrCoeff_le_sqrt_cubeVar f g hρ
  have hf1 : Real.sqrt (cubeVar f) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hf.cubeVar_le_one
  have hg1 : Real.sqrt (cubeVar g) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg.cubeVar_le_one
  linarith [mul_le_mul hf1 hg1 (Real.sqrt_nonneg _) zero_le_one]

/-- Product expectation identity $\mathbb{E}[f(X)\,g(Y)] = \langle f, T_\rho g \rangle$. -/
theorem integral_prod_realOutputJointMeasure (f g : Ω[ι] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ q : ℝ × ℝ, q.1 * q.2 ∂(realOutputJointMeasure f g ρ hρ) = cubeInner f (noiseOp ρ g) := by
  have hint : Integrable (fun p : Ω[ι] × Ω[ι] ↦ f p.1 * g p.2)
      (correlatedSourceMeasure ι ρ hρ) := Integrable.of_finite
  rw [realOutputJointMeasure_def,
    integral_map (measurable_of_finite (Prod.map f g)).aemeasurable (by fun_prop)]
  change (∫ p : Ω[ι] × Ω[ι], f p.1 * g p.2 ∂(correlatedSourceMeasure ι ρ hρ)) = _
  rw [integral_fintype hint, Fintype.sum_prod_type]
  simp_rw [correlatedSourceMeasure_real_singleton, smul_eq_mul]
  rw [cubeInner_def, cubeExpect_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [noiseOp_eq_sum_noiseKernel, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; ring

/-- Exact four-corner joint probability formula for Boolean-valued ($\pm 1$) functions under
$P_\rho$. -/
theorem realOutputJointMeasure_real_singleton_boolSign {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : Bool) :
    (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} =
      (if u then marginalNeg f else marginalPos f) *
        (if v then marginalNeg g else marginalPos g) + σ u * σ v * crossCorrCoeff f g ρ := by
  rw [realOutputJointMeasure_real_singleton, Fintype.sum_prod_type]
  have hind : ∀ x y : Ω[ι], (if f x = σ u ∧ g y = σ v then
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * noiseKernel ρ x y else 0) = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ((noiseKernel ρ x y + σ u * (noiseKernel ρ x y * f x) + σ v * (noiseKernel ρ x y * g y) +
        σ u * σ v * (f x * (noiseKernel ρ x y * g y))) / 4) := fun x y ↦ by
    have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
    have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
    rcases hf x with hx | hx <;> rcases hg y with hy | hy <;>
      rcases boolSign_eq_one_or_neg_one u with hu | hu <;>
      rcases boolSign_eq_one_or_neg_one v with hv | hv <;>
      rw [hx, hy, hu, hv] <;> simp only [h1m1, hm11, and_true, and_false, and_self, ↓reduceIte] <;>
      ring
  simp_rw [hind, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [show (∑ x : Ω[ι], ∑ y : Ω[ι], noiseKernel ρ x y) = (2 : ℝ) ^ Fintype.card ι by
      simp_rw [sum_noiseKernel_right, Finset.sum_const, Finset.card_univ, card_boolCube_fintype,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat],
    show (∑ x : Ω[ι], ∑ y : Ω[ι], noiseKernel ρ x y * f x) =
      (2 : ℝ) ^ Fintype.card ι * fourierCoeff f ∅ by
      simp_rw [← Finset.sum_mul, sum_noiseKernel_right, one_mul, fourierCoeff_empty, cubeExpect_def,
        div_eq_inv_mul, mul_inv_cancel_left₀ h2],
    show (∑ x : Ω[ι], ∑ y : Ω[ι], noiseKernel ρ x y * g y) =
      (2 : ℝ) ^ Fintype.card ι * fourierCoeff g ∅ by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_noiseKernel_left, one_mul,
        fourierCoeff_empty, cubeExpect_def, div_eq_inv_mul, mul_inv_cancel_left₀ h2],
    show (∑ x : Ω[ι], f x * ∑ y : Ω[ι], noiseKernel ρ x y * g y) =
      (2 : ℝ) ^ Fintype.card ι * cubeInner f (noiseOp ρ g) by
      simp_rw [← noiseOp_eq_sum_noiseKernel, cubeInner_def, cubeExpect_def,
        div_eq_inv_mul, mul_inv_cancel_left₀ h2],
    show ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (((2 : ℝ) ^ Fintype.card ι +
      σ u * ((2 : ℝ) ^ Fintype.card ι * fourierCoeff f ∅) +
      σ v * ((2 : ℝ) ^ Fintype.card ι * fourierCoeff g ∅) +
      σ u * σ v * ((2 : ℝ) ^ Fintype.card ι * cubeInner f (noiseOp ρ g))) / 4) =
      (1 + σ u * fourierCoeff f ∅ + σ v * fourierCoeff g ∅ +
        σ u * σ v * cubeInner f (noiseOp ρ g)) / 4 by field_simp [h2]]
  simp only [marginalPos_def, marginalNeg_def, crossCorrCoeff_def]
  cases u <;> cases v <;> simp [boolSign_false, boolSign_true] <;> ring

/-- Joint probability formula at $(\sigma(u), \sigma(v))$ for unbiased Boolean-valued functions. -/
theorem realOutputJointMeasure_real_singleton_of_unbiased {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : Bool) :
    (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} =
      (1 + σ u * σ v * cubeInner f (noiseOp ρ g)) / 4 := by
  rw [realOutputJointMeasure_real_singleton_boolSign hf hg ρ hρ u v]
  simp only [marginalPos_def, marginalNeg_def, crossCorrCoeff_def, hf0, hg0]
  cases u <;> cases v <;> simp <;> ring

/-- Joint probability formula at $(\sigma(u), \sigma(v))$ for level-$k$ Boolean-valued functions
($k > 0$). -/
theorem realOutputJointMeasure_real_singleton_of_isLevelK {k : ℕ} (hk : 0 < k)
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g) (hfk : IsLevelK k f)
    (hgk : IsLevelK k g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : Bool) :
    (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} =
      (1 + σ u * σ v * (ρ ^ k * cubeInner f g)) / 4 := by
  rw [realOutputJointMeasure_real_singleton_of_unbiased hf hg
    (hfk.fourierCoeff_empty_of_pos hk) (hgk.fourierCoeff_empty_of_pos hk) ρ hρ u v,
    hgk.noiseOp_eq_of_pos hk ρ, cubeInner_smul_right]

private lemma abs_cubeInner_noiseOp_le {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : |cubeInner f (noiseOp ρ g)| ≤ 1 := by
  have hcc := abs_crossCorrCoeff_le hf hg (abs_le.mpr hρ)
  rw [crossCorrCoeff_def, hf0, hg0, mul_zero, sub_zero, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hcc; linarith

/-- Membership of $(1 + \langle f, T_\rho g \rangle)/2$ in $[0, 1]$ for unbiased Boolean
functions. -/
lemma half_one_add_cubeInner_mem_unitInterval {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + cubeInner f (noiseOp ρ g)) / 2 ∈ unitInterval := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_cubeInner_noiseOp_le hf hg hf0 hg0 hρ)
  exact ⟨by linarith, by linarith⟩

/-- Four-Dirac decomposition of `BooleanFunction.realOutputJointMeasure` on $\{1, -1\}^2$. -/
lemma realOutputJointMeasure_eq_four_dirac {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : realOutputJointMeasure f g ρ hρ =
    (realOutputJointMeasure f g ρ hρ) {(1, 1)} • Measure.dirac (1, 1) +
    (realOutputJointMeasure f g ρ hρ) {(1, -1)} • Measure.dirac (1, -1) +
    (realOutputJointMeasure f g ρ hρ) {(-1, 1)} • Measure.dirac (-1, 1) +
    (realOutputJointMeasure f g ρ hρ) {(-1, -1)} • Measure.dirac (-1, -1) := by
  classical
  ext s hs
  have hdir : ∀ u v : ℝ, (realOutputJointMeasure f g ρ hρ) {(u, v)} * Measure.dirac (u, v) s =
      ∑ p : Ω[ι] × Ω[ι], if f p.1 = u ∧ g p.2 = v then
        (Prod.map f g ⁻¹' s).indicator (correlatedSourcePMF ι ρ hρ) p else 0 := fun u v ↦ by
    rw [realOutputJointMeasure_def, Measure.map_apply (measurable_of_finite _)
      (measurableSet_singleton _), correlatedSourceMeasure_def, PMF.toMeasure_apply_fintype,
      Measure.dirac_apply]
    by_cases huv : (u, v) ∈ s
    · rw [Set.indicator_of_mem huv, Pi.one_apply, mul_one]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hp : f p.1 = u ∧ g p.2 = v
      · rw [ite_eq_left hp, Set.indicator_of_mem (Prod.ext hp.1 hp.2),
          Set.indicator_of_mem (show p ∈ Prod.map f g ⁻¹' s by
            rw [Set.mem_preimage, Prod.map_apply, hp.1, hp.2]; exact huv)]
      · rw [ite_eq_right hp, Set.indicator_of_notMem (fun h : p ∈ Prod.map f g ⁻¹' {(u, v)} ↦
          hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)]
    · rw [Set.indicator_of_notMem huv, mul_zero]; symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : f p.1 = u ∧ g p.2 = v
      · rw [ite_eq_left hp, Set.indicator_of_notMem (fun h : p ∈ Prod.map f g ⁻¹' s ↦
          huv (by rw [Set.mem_preimage, Prod.map_apply, hp.1, hp.2] at h; exact h))]
      · rw [ite_eq_right hp]
  rw [add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hdir 1 1, hdir 1 (-1), hdir (-1) 1,
    hdir (-1) (-1), realOutputJointMeasure_def, Measure.map_apply (measurable_of_finite _) hs,
    correlatedSourceMeasure_def, PMF.toMeasure_apply_fintype,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Set.indicator_apply, Set.mem_preimage,
        Prod.map_apply]
  have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
  have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hf p.1 with h1 | h1 <;> rcases hg p.2 with h2 | h2 <;> rw [h1, h2] <;>
    simp only [h1m1, hm11, and_true, and_false, and_self, ↓reduceIte, add_zero, zero_add]

private lemma realOutputJointMeasure_eq_of_real_singleton_eq {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) (heq : ∀ u v : Bool,
      (realOutputJointMeasure f g ρ₀ hρ₀).real {(σ u, σ v)} =
        (realOutputJointMeasure f g ρ₁ hρ₁).real {(σ u, σ v)}) :
    realOutputJointMeasure f g ρ₀ hρ₀ = realOutputJointMeasure f g ρ₁ hρ₁ := by
  have h00 := (measureReal_eq_measureReal_iff).mp (heq false false)
  have h01 := (measureReal_eq_measureReal_iff).mp (heq false true)
  have h10 := (measureReal_eq_measureReal_iff).mp (heq true false)
  have h11 := (measureReal_eq_measureReal_iff).mp (heq true true)
  simp only [boolSign_false, boolSign_true] at h00 h01 h10 h11
  rw [realOutputJointMeasure_eq_four_dirac hf hg ρ₀ hρ₀,
    realOutputJointMeasure_eq_four_dirac hf hg ρ₁ hρ₁, h00, h01, h10, h11]

/-- Finite four-corner integral formula for `BooleanFunction.realOutputJointMeasure`. -/
lemma integral_realOutputJointMeasure_of_boolValued {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (F : ℝ × ℝ → ℝ) :
    ∫ q, F q ∂(realOutputJointMeasure f g ρ hρ) = ∑ u : Bool, ∑ v : Bool,
      (realOutputJointMeasure f g ρ hρ).real {(σ u, σ v)} * F (σ u, σ v) := by
  have hi : ∀ q : ℝ × ℝ, Integrable F ((realOutputJointMeasure f g ρ hρ) {q} • Measure.dirac q) :=
    fun q ↦ (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  conv_lhs => rw [realOutputJointMeasure_eq_four_dirac hf hg ρ hρ]
  rw [integral_add_measure ((hi _).add_measure (hi _) |>.add_measure (hi _)) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, Fintype.sum_bool,
    boolSign_false, boolSign_true, Measure.real]; ring

private lemma klDiv_top_of_singleton_zero_pos {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    {q : ℝ × ℝ} (hν0 : ν.real {q} = 0) (hμ_pos : 0 < μ.real {q}) : klDiv μ ν = ⊤ := by
  refine klDiv_of_not_ac fun hac ↦ ?_; rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hν0
  simp [Measure.real, hac (hν0.resolve_right (measure_ne_top _ _))] at hμ_pos

private lemma klDiv_unbiased_of_corr_eq {f g : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hg : IsBoolValued g) (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hc : cubeInner f (noiseOp ρ₀ g) = cubeInner f (noiseOp ρ₁ g)) :
    klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) = 0 := by
  rw [realOutputJointMeasure_eq_of_real_singleton_eq hf hg hρ₀ hρ₁ fun u v ↦ by
    rw [realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₀ hρ₀ u v,
      realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₁ hρ₁ u v, hc],
    klDiv_self]

/-- Exact Kullback–Leibler divergence identity for unbiased Boolean-valued functions. -/
theorem klDiv_realOutputJointMeasure_eq_of_unbiased
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) =
      binaryKL ⟨(1 + cubeInner f (noiseOp ρ₀ g)) / 2,
          half_one_add_cubeInner_mem_unitInterval hf hg hf0 hg0 hρ₀⟩
        ⟨(1 + cubeInner f (noiseOp ρ₁ g)) / 2,
          half_one_add_cubeInner_mem_unitInterval hf hg hf0 hg0 hρ₁⟩ := by
  set c₀ := cubeInner f (noiseOp ρ₀ g); set c₁ := cubeInner f (noiseOp ρ₁ g)
  let p₀ : unitInterval := ⟨(1 + c₀) / 2, half_one_add_cubeInner_mem_unitInterval hf hg hf0 hg0 hρ₀⟩
  let p₁ : unitInterval := ⟨(1 + c₁) / 2, half_one_add_cubeInner_mem_unitInterval hf hg hf0 hg0 hρ₁⟩
  have hc₀_b := abs_le.mp (abs_cubeInner_noiseOp_le hf hg hf0 hg0 hρ₀)
  have hc₁_b := abs_le.mp (abs_cubeInner_noiseOp_le hf hg hf0 hg0 hρ₁)
  change _ = binaryKL p₀ p₁
  rcases eq_or_lt_of_le hc₁_b.1 with hc₁_neg | hc₁_gt
  · rw [show p₁ = 0 from Subtype.ext (by change (1 + c₁) / 2 = 0; linarith), binaryKL_zero_right]
    split_ifs with hp₀_z
    · exact klDiv_unbiased_of_corr_eq hf hg hf0 hg0 hρ₀ hρ₁ (by
        have hv : (p₀ : ℝ) = 0 := congrArg Subtype.val hp₀_z
        change (1 + c₀) / 2 = 0 at hv; change c₀ = c₁; linarith)
    · have hc₀_gt : -1 < c₀ := lt_of_le_of_ne hc₀_b.1 fun h ↦
        hp₀_z (Subtype.ext (by change (1 + c₀) / 2 = 0; linarith))
      exact klDiv_top_of_singleton_zero_pos (q := (1, 1))
        (by simpa [boolSign_false, c₁, ← hc₁_neg] using
          realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₁ hρ₁ false false)
        (by have hr := realOutputJointMeasure_real_singleton_of_unbiased
              hf hg hf0 hg0 ρ₀ hρ₀ false false
            simp only [boolSign_false, mul_one, one_mul] at hr; linarith)
  · rcases eq_or_lt_of_le hc₁_b.2 with hc₁_pos | hc₁_lt
    · rw [show p₁ = 1 from Subtype.ext (by change (1 + c₁) / 2 = 1; linarith), binaryKL_one_right]
      split_ifs with hp₀_o
      · exact klDiv_unbiased_of_corr_eq hf hg hf0 hg0 hρ₀ hρ₁ (by
          have hv : (p₀ : ℝ) = 1 := congrArg Subtype.val hp₀_o
          change (1 + c₀) / 2 = 1 at hv; change c₀ = c₁; linarith)
      · have hc₀_lt : c₀ < 1 := lt_of_le_of_ne hc₀_b.2 fun h ↦
          hp₀_o (Subtype.ext (by change (1 + c₀) / 2 = 1; linarith))
        exact klDiv_top_of_singleton_zero_pos (q := (1, -1))
          (by simpa [boolSign_false, boolSign_true, c₁, hc₁_pos] using
            realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₁ hρ₁ false true)
          (by have hr := realOutputJointMeasure_real_singleton_of_unbiased
                hf hg hf0 hg0 ρ₀ hρ₀ false true
              simp only [boolSign_false, boolSign_true] at hr; linarith)
    · have hν_ne : ∀ u v : Bool, realOutputJointMeasure f g ρ₁ hρ₁ {(σ u, σ v)} ≠ 0 :=
        fun u v h0 ↦ by
          have hp : 0 < (realOutputJointMeasure f g ρ₁ hρ₁).real {(σ u, σ v)} := by
            rw [realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₁ hρ₁ u v]
            rcases boolSign_eq_one_or_neg_one u with hu | hu <;>
              rcases boolSign_eq_one_or_neg_one v with hv | hv <;> rw [hu, hv] <;> linarith
          simp [Measure.real, h0] at hp
      have hac : realOutputJointMeasure f g ρ₀ hρ₀ ≪ realOutputJointMeasure f g ρ₁ hρ₁ := by
        rw [realOutputJointMeasure_eq_four_dirac hf hg ρ₀ hρ₀]
        have hda : ∀ u v : Bool, Measure.dirac (σ u, σ v) ≪ realOutputJointMeasure f g ρ₁ hρ₁ :=
          fun u v ↦ Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
            by_cases hm : (σ u, σ v) ∈ s
            · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hm) hνs) (hν_ne u v)
            · rw [Measure.dirac_apply, Set.indicator_of_notMem hm]
        have h00 := hda false false; have h01 := hda false true
        have h10 := hda true false; have h11 := hda true true
        simp only [boolSign_false, boolSign_true] at h00 h01 h10 h11
        exact (((h00.smul_left _).add_left (h01.smul_left _)).add_left
          (h10.smul_left _)).add_left (h11.smul_left _)
      have hint : Integrable (llr (realOutputJointMeasure f g ρ₀ hρ₀)
          (realOutputJointMeasure f g ρ₁ hρ₁)) (realOutputJointMeasure f g ρ₀ hρ₀) := by
        rw [realOutputJointMeasure_def, integrable_map_measure
          (measurable_llr _ _).aestronglyMeasurable (measurable_of_finite _).aemeasurable]
        exact Integrable.of_finite
      rw [klDiv_of_ac_of_integrable hac hint,
        integral_realOutputJointMeasure_of_boolValued hf hg ρ₀ hρ₀ _]
      have hllr : ∀ u v : Bool,
          llr (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) (σ u, σ v) =
            Real.log ((realOutputJointMeasure f g ρ₀ hρ₀).real {(σ u, σ v)} /
              (realOutputJointMeasure f g ρ₁ hρ₁).real {(σ u, σ v)}) := fun u v ↦
        Measure.llr_eq_log_real_div_real_singleton _ _ (σ u, σ v) (hν_ne u v) (measure_ne_top _ _)
      simp_rw [hllr, realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₀ hρ₀,
        realOutputJointMeasure_real_singleton_of_unbiased hf hg hf0 hg0 ρ₁ hρ₁,
        Fintype.sum_bool, boolSign_false, boolSign_true, probReal_univ]
      rw [binaryKL_of_pos_of_lt_one p₀ (by change 0 < (1 + c₁) / 2; linarith)
        (by change (1 + c₁) / 2 < 1; linarith)]
      congr 1; dsimp only [p₀, p₁]
      have hd1 : ((1 + c₀) / 4) / ((1 + c₁) / 4) = ((1 + c₀) / 2) / ((1 + c₁) / 2) := by field_simp
      have hd2 : ((1 - c₀) / 4) / ((1 - c₁) / 4) = ((1 - c₀) / 2) / ((1 - c₁) / 2) := by field_simp
      simp only [c₀, c₁, mul_one, mul_neg, neg_mul, one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
      rw [hd1, hd2, show 1 - (1 + c₀) / 2 = (1 - c₀) / 2 by ring,
        show 1 - (1 + c₁) / 2 = (1 - c₁) / 2 by ring]; ring

/-- Real-valued Kullback–Leibler divergence identity for unbiased Boolean-valued functions. -/
theorem toReal_klDiv_realOutputJointMeasure_eq_of_unbiased
    {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf0 : fourierCoeff f ∅ = 0) (hg0 : fourierCoeff g ∅ = 0)
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁)).toReal =
      (binaryKL ⟨(1 + cubeInner f (noiseOp ρ₀ g)) / 2,
          half_one_add_cubeInner_mem_unitInterval hf hg hf0 hg0 hρ₀⟩
        ⟨(1 + cubeInner f (noiseOp ρ₁ g)) / 2,
          half_one_add_cubeInner_mem_unitInterval hf hg hf0 hg0 hρ₁⟩).toReal := by
  rw [klDiv_realOutputJointMeasure_eq_of_unbiased hf hg hf0 hg0 ρ₀ ρ₁ hρ₀ hρ₁]

/-- Membership of $(1 + \rho^k \langle f, g \rangle)/2$ in $[0, 1]$ for level-$k$ Boolean
functions. -/
lemma half_one_add_pow_mul_cubeInner_mem_unitInterval
    {k : ℕ} (hk : 0 < k) {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hfk : IsLevelK k f) (hgk : IsLevelK k g) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + ρ ^ k * cubeInner f g) / 2 ∈ unitInterval := by
  have h := half_one_add_cubeInner_mem_unitInterval hf hg
    (hfk.fourierCoeff_empty_of_pos hk) (hgk.fourierCoeff_empty_of_pos hk) hρ
  rwa [hgk.noiseOp_eq_of_pos hk ρ, cubeInner_smul_right] at h

/-- Exact Kullback–Leibler divergence identity for level-$k$ Boolean-valued functions ($k > 0$). -/
theorem klDiv_realOutputJointMeasure_eq_of_isLevelK
    {k : ℕ} (hk : 0 < k) {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hfk : IsLevelK k f) (hgk : IsLevelK k g)
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁) =
      binaryKL ⟨(1 + ρ₀ ^ k * cubeInner f g) / 2,
          half_one_add_pow_mul_cubeInner_mem_unitInterval hk hf hg hfk hgk hρ₀⟩
        ⟨(1 + ρ₁ ^ k * cubeInner f g) / 2,
          half_one_add_pow_mul_cubeInner_mem_unitInterval hk hf hg hfk hgk hρ₁⟩ := by
  rw [klDiv_realOutputJointMeasure_eq_of_unbiased hf hg
    (hfk.fourierCoeff_empty_of_pos hk) (hgk.fourierCoeff_empty_of_pos hk) ρ₀ ρ₁ hρ₀ hρ₁]
  congr 1 <;> apply Subtype.ext <;> simp [hgk.noiseOp_eq_of_pos hk, cubeInner_smul_right]

/-- Real-valued Kullback–Leibler divergence identity for level-$k$ Boolean-valued functions. -/
theorem toReal_klDiv_realOutputJointMeasure_eq_of_isLevelK
    {k : ℕ} (hk : 0 < k) {f g : Ω[ι] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hfk : IsLevelK k f) (hgk : IsLevelK k g)
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (klDiv (realOutputJointMeasure f g ρ₀ hρ₀) (realOutputJointMeasure f g ρ₁ hρ₁)).toReal =
      (binaryKL ⟨(1 + ρ₀ ^ k * cubeInner f g) / 2,
          half_one_add_pow_mul_cubeInner_mem_unitInterval hk hf hg hfk hgk hρ₀⟩
        ⟨(1 + ρ₁ ^ k * cubeInner f g) / 2,
          half_one_add_pow_mul_cubeInner_mem_unitInterval hk hf hg hfk hgk hρ₁⟩).toReal := by
  rw [klDiv_realOutputJointMeasure_eq_of_isLevelK hk hf hg hfk hgk ρ₀ ρ₁ hρ₀ hρ₁]

end MarginalsAndKL

end BooleanFunction
