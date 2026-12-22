module

public import PaperLib.Logic.ManyValued.FuzzyImplication
public import PaperLib.Logic.ManyValued.UnitCopula

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Generated Families of Fuzzy Implications

This module develops constructive generator families of fuzzy implications on `unitInterval`:
disjunctor-negation $(A, N)$-operators and Pradera's universal disjunctor representation, Yager's
additive $f$-generated and multiplicative $g$-generated fuzzy implications via `ENNReal`-valued
pseudoinverses, and Grzegorzewski's copula-based probabilistic implications and probabilistic
$S$-implications.

## Main declarations

- `anImplication`, `disjunctorOfImplication`, `isFuzzyImplication_anImplication_iff`,
  `IsFuzzyImplication.exists_isDisjunctor_anImplication_eq`: $(A, N)$-implications $I_{A, N}(x, y) =
  A(N(x), y)$, characterization via `IsDisjunctor`, canonical $(S, N)$-implications, and Pradera's
  universal disjunctor representation $I = I_{D_I, \sigma}$.
- `IsFGenerator`, `fPseudoInv`, `fImplication`, `stdFGenerator`: additive `ENNReal`-valued
  $f$-generators, pseudoinverse calculus, $f$-generated fuzzy implications $I_f(x, y) =
  f^{(-1)}(x \cdot f(y))$ (satisfying left neutrality, exchange, and right-continuity), and
  identification of $I_{f_0}$ with `reichenbachImplication`.
- `IsGGenerator`, `gPseudoInv`, `gImplication`, `stdGGenerator`: multiplicative `ENNReal`-valued
  $g$-generators, pseudoinverse calculus, $g$-generated fuzzy implications $I_g(x, y) =
  g^{(-1)}(g(y) / x)$ ($x > 0$) with $I_g(0, y) = 1$, and identification of $I_{g_0}$ with
  `goguenImplication`.
- `probImplicationReal`, `probImplication`, `IsLeftTailDecreasing`, `probSImplication`:
  Grzegorzewski's copula-based conditional ratio $I_C$, its characterization as a fuzzy implication
  via `IsLeftTailDecreasing` (holding for `TNorm.{product,godel}` and failing for
  `TNorm.lukasiewicz`), and the unconditionally valid jointly continuous probabilistic
  $S$-implication $\tilde{I}_C(x, y) = C(x, y) - x + 1$.
-/

@[expose] public section

section ANImplications

open unitInterval

variable {A : I → I → I} {N : I → I} {J : I → I → I}

/-- The $(A, N)$-operator $I_{A, N}(x, y) = A(N(x), y)$ associated with a binary operation $A$
and unary operation $N$ on $[0, 1]$. -/
def anImplication (A : I → I → I) (N : I → I) (x y : I) : I := A (N x) y

/-- Function-level definitional unfolding of `anImplication`. -/
lemma anImplication_def (A : I → I → I) (N : I → I) :
    anImplication A N = fun x y ↦ A (N x) y := rfl

/-- Pointwise evaluation of `anImplication`. -/
@[simp, grind =] lemma anImplication_apply (A : I → I → I) (N : I → I) (x y : I) :
    anImplication A N x y = A (N x) y := rfl

/-- Evaluation of an $(A, N)$-operator at $x = 1$ when $N$ is a fuzzy negation:
$I_{A, N}(1, y) = A(0, y)$. -/
theorem IsFuzzyNegation.anImplication_one_left (hN : IsFuzzyNegation N) (y : I) :
    anImplication A N 1 y = A 0 y := by rw [anImplication_apply, hN.map_one]

/-- When $N(1) = 0$, $I_{A, N}$ satisfies left neutrality iff $0$ is a left neutral element of
$A$. -/
theorem hasLeftNeutrality_anImplication_iff (hN : N 1 = 0) :
    HasLeftNeutrality (anImplication A N) ↔ IsLeftNeutral A 0 := by
  simp only [hasLeftNeutrality_iff, isLeftNeutral_iff, anImplication_apply, hN]

/-- When $N(1) = 0$, the section $y \mapsto I_{A, N}(1, y)$ is strictly increasing iff
$y \mapsto A(0, y)$ is strictly increasing. -/
theorem strictMono_anImplication_one_iff (hN : N 1 = 0) :
    StrictMono (anImplication A N 1) ↔ StrictMono (A 0) := by
  rw [show anImplication A N 1 = A 0 from funext fun y ↦ by rw [anImplication_apply, hN]]

/-- Characterization of $(A, N)$-implications: for a binary aggregation function $A$ and a fuzzy
negation $N$, the operation $I_{A, N}(x, y) = A(N(x), y)$ is a fuzzy implication if and only if $A$
is a disjunctor ($1$ is a two-sided annihilator of $A$). -/
theorem isFuzzyImplication_anImplication_iff (hA : IsBinaryAggregation A)
    (hN : IsFuzzyNegation N) : IsFuzzyImplication (anImplication A N) ↔ IsDisjunctor A := by
  rw [isDisjunctor_iff_eval_corners]
  refine ⟨fun hI ↦ ⟨hA, ?_, ?_⟩, fun hD ↦ isFuzzyImplication_iff.mpr
    ⟨fun _ _ _ hx ↦ hA.mono (hN.antitone hx) le_rfl, fun _ _ _ hy ↦ hA.mono le_rfl hy,
      ?_, ?_, ?_⟩⟩
  · simpa only [anImplication_apply, hN.map_zero] using hI.zero_zero
  · simpa only [anImplication_apply, hN.map_one] using hI.one_one
  · simpa only [anImplication_apply, hN.map_zero] using hD.2.1
  · simpa only [anImplication_apply, hN.map_one] using hD.2.2
  · simpa only [anImplication_apply, hN.map_one] using hA.map_zero_zero

/-- For any conjunctor $A$ ($0$ is an annihilator of $A$) and any fuzzy negation $N$, the operator
$I_{A, N}(x, y) = A(N(x), y)$ is never a fuzzy implication. -/
theorem IsConjunctor.not_isFuzzyImplication_anImplication (hA : IsConjunctor A)
    (hN : IsFuzzyNegation N) : ¬ IsFuzzyImplication (anImplication A N) := fun hI ↦ by
  have h11 := hI.one_one
  have h0 : A 0 1 = 0 :=
    isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp (isConjunctor_iff.mp hA).2).1 1
  rw [anImplication_apply, hN.map_one, h0] at h11
  exact zero_ne_one h11

/-- Every $(S, N)$-implication built from a triangular conorm $S$ and fuzzy negation $N$ is a fuzzy
implication. -/
theorem SNorm.isFuzzyImplication_anImplication (S : SNorm) (hN : IsFuzzyNegation N) :
    IsFuzzyImplication (anImplication S N) :=
  (isFuzzyImplication_anImplication_iff
    (isDisjunctiveAggregation_iff.mp S.isDisjunctiveAggregation).1 hN).mpr
    S.isDisjunctiveAggregation.isDisjunctor

/-- Every $(S, N)$-implication built from a triangular conorm $S$ and fuzzy negation $N$ satisfies
left neutrality. -/
theorem SNorm.hasLeftNeutrality_anImplication (S : SNorm) (hN : IsFuzzyNegation N) :
    HasLeftNeutrality (anImplication S N) :=
  (hasLeftNeutrality_anImplication_iff hN.map_one).mpr (isLeftNeutral_iff.mpr S.zero_left)

/-- The $(S, N)$-implication of the Gödel conorm $S_{\mathrm{G}}$ and standard negation $\sigma$
is `kleeneDienesImplication`. -/
theorem anImplication_godel_symm : anImplication SNorm.godel σ = kleeneDienesImplication := by
  funext x y; rw [anImplication_apply, SNorm.godel_apply, kleeneDienesImplication_apply]

/-- The $(S, N)$-implication of the probabilistic sum $S_{\mathrm{P}}$ and standard negation
$\sigma$ is `reichenbachImplication`. -/
theorem anImplication_product_symm : anImplication SNorm.product σ = reichenbachImplication := by
  funext x y; ext
  simp only [anImplication_apply, SNorm.coe_product, coe_symm_eq, coe_reichenbachImplication]
  ring

/-- The $(S, N)$-implication of the Łukasiewicz conorm $S_{\mathrm{L}}$ and standard negation
$\sigma$ is `lukasiewiczImplication`. -/
theorem anImplication_lukasiewicz_symm :
    anImplication SNorm.lukasiewicz σ = lukasiewiczImplication := by
  funext x y; ext
  simp only [anImplication_apply, SNorm.coe_lukasiewicz, coe_symm_eq, coe_lukasiewiczImplication]

/-- The associated disjunctor $D_I(x, y) = I(1 - x, y)$ of a binary operation $I$ on $[0, 1]$
relative to the standard negation $\sigma(x) = 1 - x$. -/
def disjunctorOfImplication (J : I → I → I) (x y : I) : I := J (σ x) y

/-- Function-level definitional unfolding of `disjunctorOfImplication`. -/
lemma disjunctorOfImplication_def (J : I → I → I) :
    disjunctorOfImplication J = fun x y ↦ J (σ x) y := rfl

/-- Pointwise evaluation of `disjunctorOfImplication`. -/
@[simp, grind =] lemma disjunctorOfImplication_apply (J : I → I → I) (x y : I) :
    disjunctorOfImplication J x y = J (σ x) y := rfl

/-- Pradera's representation (disjunctor part): if $I$ is a fuzzy implication on $[0, 1]$, then
$D_I(x, y) = I(1 - x, y)$ is a disjunctor. -/
theorem IsFuzzyImplication.isDisjunctor_disjunctorOfImplication (hJ : IsFuzzyImplication J) :
    IsDisjunctor (disjunctorOfImplication J) := by
  rw [isDisjunctor_iff_eval_corners, isBinaryAggregation_iff]
  refine ⟨⟨by simp only [disjunctorOfImplication_apply, symm_zero, hJ.one_zero],
    by simp only [disjunctorOfImplication_apply, symm_one, hJ.zero_left],
    fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩,
    by simp only [disjunctorOfImplication_apply, symm_one, hJ.zero_zero],
    by simp only [disjunctorOfImplication_apply, symm_zero, hJ.one_one]⟩
  simpa only [disjunctorOfImplication_apply] using
    (hJ.anti_left y₁ (symm_le_symm.mpr hx)).trans (hJ.mono_right (σ x₂) hy)

/-- Pradera's representation (reconstruction part): the $(A, N)$-operator of
$D_I(x, y) = I(1 - x, y)$ with the standard negation $\sigma(x) = 1 - x$ recovers $I$. -/
@[simp, grind =] theorem anImplication_disjunctorOfImplication (J : I → I → I) :
    anImplication (disjunctorOfImplication J) σ = J := by
  funext x y; simp only [anImplication_apply, disjunctorOfImplication_apply, symm_symm]

/-- Every fuzzy implication on $[0, 1]$ arises as $I_{A, \sigma}$ for some disjunctor $A$. -/
theorem IsFuzzyImplication.exists_isDisjunctor_anImplication_eq (hJ : IsFuzzyImplication J) :
    ∃ A, IsDisjunctor A ∧ anImplication A σ = J :=
  ⟨disjunctorOfImplication J, hJ.isDisjunctor_disjunctorOfImplication,
    anImplication_disjunctorOfImplication J⟩

end ANImplications

section AdditiveAndMultiplicativeGenerators

open scoped ENNReal
open unitInterval

/-- An additive $f$-generator on $[0, 1]$ is a strictly decreasing, continuous map
$f : [0, 1] \to [0, \infty]$ satisfying $f(1) = 0$. -/
def IsFGenerator (f : I → ℝ≥0∞) : Prop := StrictAnti f ∧ Continuous f ∧ f 1 = 0

/-- Definitional unfolding of `IsFGenerator`. -/
@[simp, grind =] lemma isFGenerator_iff {f : I → ℝ≥0∞} :
    IsFGenerator f ↔ StrictAnti f ∧ Continuous f ∧ f 1 = 0 := Iff.rfl

/-- Strict antitonicity of an $f$-generator. -/
lemma IsFGenerator.strictAnti {f : I → ℝ≥0∞} (hf : IsFGenerator f) : StrictAnti f := hf.1

/-- Continuity of an $f$-generator. -/
lemma IsFGenerator.continuous {f : I → ℝ≥0∞} (hf : IsFGenerator f) : Continuous f := hf.2.1

/-- Boundary law $f(1) = 0$ of an $f$-generator. -/
lemma IsFGenerator.map_one {f : I → ℝ≥0∞} (hf : IsFGenerator f) : f 1 = 0 := hf.2.2

/-- Upper bound $f(x) \le f(0)$ for an $f$-generator on $[0, 1]$. -/
lemma IsFGenerator.le_apply_zero {f : I → ℝ≥0∞} (hf : IsFGenerator f) (x : I) : f x ≤ f 0 :=
  hf.strictAnti.antitone nonneg'

/-- Any strictly decreasing continuous real-valued map $f : [0, 1] \to \mathbb{R}$ with $f(1) = 0$
lifts via `ENNReal.ofReal` to an `ENNReal`-valued $f$-generator. -/
theorem IsFGenerator.ofReal {f : I → ℝ} (hanti : StrictAnti f) (hcont : Continuous f)
    (h1 : f 1 = 0) : IsFGenerator (fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨fun x₁ x₂ hlt ↦ ?_, ENNReal.continuous_ofReal.comp hcont,
    by simp only [h1, ENNReal.ofReal_zero]⟩
  have hnonneg : 0 ≤ f x₂ := h1 ▸ hanti.antitone (le_one x₂)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mpr (hanti hlt)

/-- Surjectivity of an $f$-generator onto $[0, f(0)]$. -/
lemma IsFGenerator.exists_apply_eq {f : I → ℝ≥0∞} (hf : IsFGenerator f) {t : ℝ≥0∞}
    (ht : t ≤ f 0) : ∃ z : I, f z = t := by
  have hmem : t ∈ Set.Icc (f 1) (f 0) := ⟨hf.map_one.trans_le zero_le, ht⟩
  rcases intermediate_value_Icc' nonneg' hf.continuous.continuousOn hmem with ⟨z, -, hz⟩
  exact ⟨z, hz⟩

/-- Pseudoinverse $f^{(-1)} : [0, \infty] \to [0, 1]$ of an $f$-generator $f$, equal to the unique
$z \in [0, 1]$ with $f(z) = t$ when $t \le f(0)$ and $0$ when $t > f(0)$. -/
noncomputable def fPseudoInv (f : I → ℝ≥0∞) (hf : IsFGenerator f) (t : ℝ≥0∞) : I := by
  classical exact if ht : t ≤ f 0 then (hf.exists_apply_eq ht).choose else 0

/-- Piecewise definitional unfolding of `fPseudoInv`. -/
lemma fPseudoInv_def (f : I → ℝ≥0∞) (hf : IsFGenerator f) (t : ℝ≥0∞) [Decidable (t ≤ f 0)] :
    fPseudoInv f hf t = if ht : t ≤ f 0 then (hf.exists_apply_eq ht).choose else 0 := by
  dsimp only [fPseudoInv]; split_ifs <;> rfl

/-- Right-inverse law $f(f^{(-1)}(t)) = t$ on $[0, f(0)]$ for an $f$-generator. -/
theorem apply_fPseudoInv {f : I → ℝ≥0∞} (hf : IsFGenerator f) {t : ℝ≥0∞} (ht : t ≤ f 0) :
    f (fPseudoInv f hf t) = t := by
  simp only [fPseudoInv, ht, ↓reduceDIte]; exact (hf.exists_apply_eq ht).choose_spec

/-- Left-inverse law $f^{(-1)}(f(x)) = x$ on $[0, 1]$ for an $f$-generator. -/
@[simp] theorem fPseudoInv_apply {f : I → ℝ≥0∞} (hf : IsFGenerator f) (x : I) :
    fPseudoInv f hf (f x) = x :=
  hf.strictAnti.injective (apply_fPseudoInv hf (hf.le_apply_zero x))

/-- Boundary evaluation $f^{(-1)}(0) = 1$ for an $f$-generator. -/
@[simp, grind =] theorem fPseudoInv_zero {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    fPseudoInv f hf 0 = 1 := by rw [← hf.map_one, fPseudoInv_apply]

/-- Truncation law $f^{(-1)}(t) = 0$ for $t \ge f(0)$. -/
theorem fPseudoInv_of_ge {f : I → ℝ≥0∞} (hf : IsFGenerator f) {t : ℝ≥0∞} (ht : f 0 ≤ t) :
    fPseudoInv f hf t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · simp only [fPseudoInv, not_le_of_gt hlt, ↓reduceDIte]
  · rw [← heq, fPseudoInv_apply]

/-- The pseudoinverse $f^{(-1)} : [0, \infty] \to [0, 1]$ of an $f$-generator is antitone. -/
theorem fPseudoInv_antitone {f : I → ℝ≥0∞} (hf : IsFGenerator f) : Antitone (fPseudoInv f hf) :=
  fun _ t₂ h ↦ by
    by_cases ht₂ : f 0 ≤ t₂
    · rw [fPseudoInv_of_ge hf ht₂]; exact nonneg'
    · push Not at ht₂
      rw [← hf.strictAnti.le_iff_ge, apply_fPseudoInv hf (h.trans ht₂.le),
        apply_fPseudoInv hf ht₂.le]
      exact h

/-- The pseudoinverse $f^{(-1)} : [0, \infty] \to [0, 1]$ of an $f$-generator is continuous. -/
theorem continuous_fPseudoInv {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    Continuous (fPseudoInv f hf) :=
  unitInterval.continuous_of_antitone_surjective (fPseudoInv_antitone hf)
    fun x ↦ ⟨f x, fPseudoInv_apply hf x⟩

/-- Yager's $f$-generated operation $I_f(x, y) = f^{(-1)}(x \cdot f(y))$ on $[0, 1]$. -/
noncomputable def fImplication (f : I → ℝ≥0∞) (hf : IsFGenerator f) (x y : I) : I :=
  fPseudoInv f hf (ENNReal.ofReal (x : ℝ) * f y)

/-- Function-level definitional unfolding of `fImplication`. -/
lemma fImplication_def (f : I → ℝ≥0∞) (hf : IsFGenerator f) :
    fImplication f hf = fun x y : I ↦ fPseudoInv f hf (ENNReal.ofReal (x : ℝ) * f y) := rfl

/-- Pointwise evaluation of `fImplication`. -/
@[simp, grind =] lemma fImplication_apply (f : I → ℝ≥0∞) (hf : IsFGenerator f) (x y : I) :
    fImplication f hf x y = fPseudoInv f hf (ENNReal.ofReal (x : ℝ) * f y) := rfl

/-- Every $f$-generated operation $I_f$ is a fuzzy implication on $[0, 1]$. -/
theorem isFuzzyImplication_fImplication {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    IsFuzzyImplication (fImplication f hf) := by
  refine isFuzzyImplication_iff.mpr ⟨fun _ _ y hx ↦ ?_, fun x _ _ hy ↦ ?_, ?_, ?_, ?_⟩
  · exact fPseudoInv_antitone hf
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Subtype.coe_le_coe.mpr hx)) zero_le)
  · exact fPseudoInv_antitone hf
      (mul_le_mul_of_nonneg_left (hf.strictAnti.antitone hy) zero_le)
  · simp only [fImplication_apply, Set.Icc.coe_zero, ENNReal.ofReal_zero, zero_mul, fPseudoInv_zero]
  · simp only [fImplication_apply, hf.map_one, mul_zero, fPseudoInv_zero]
  · simp only [fImplication_apply, Set.Icc.coe_one, ENNReal.ofReal_one, one_mul, fPseudoInv_apply]

/-- Every $f$-generated implication satisfies left neutrality $I_f(1, y) = y$. -/
theorem hasLeftNeutrality_fImplication {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    HasLeftNeutrality (fImplication f hf) :=
  hasLeftNeutrality_iff.mpr fun y ↦ by
    simp only [fImplication_apply, Set.Icc.coe_one, ENNReal.ofReal_one, one_mul, fPseudoInv_apply]

/-- For every $f$-generator $f$, the section $y \mapsto I_f(1, y)$ is strictly increasing. -/
theorem strictMono_fImplication_one {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    StrictMono (fImplication f hf 1) := (hasLeftNeutrality_fImplication hf).strictMono_one

/-- Every $f$-generated implication satisfies the exchange principle. -/
theorem hasExchangePrinciple_fImplication {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    HasExchangePrinciple (fImplication f hf) :=
  hasExchangePrinciple_iff.mpr fun x y z ↦ by
    have hle : ∀ u : I, ENNReal.ofReal (u : ℝ) * f z ≤ f 0 := fun u ↦ by
      calc
        ENNReal.ofReal (u : ℝ) * f z ≤ ENNReal.ofReal 1 * f 0 :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (le_one u)) (hf.le_apply_zero z) zero_le zero_le
        _ = f 0 := by simp only [ENNReal.ofReal_one, one_mul]
    simp only [fImplication_apply, apply_fPseudoInv hf (hle y), apply_fPseudoInv hf (hle x),
      ← mul_assoc, mul_comm (ENNReal.ofReal (x : ℝ)) (ENNReal.ofReal (y : ℝ))]

/-- Every second-variable section $y \mapsto I_f(x, y)$ of an $f$-generated implication is
continuous. -/
theorem continuous_fImplication_right {f : I → ℝ≥0∞} (hf : IsFGenerator f) (x : I) :
    Continuous (fImplication f hf x) :=
  (continuous_fPseudoInv hf).comp
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp hf.continuous)

/-- Every $f$-generated implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_fImplication {f : I → ℝ≥0∞} (hf : IsFGenerator f) :
    IsRightContinuousSecond (fImplication f hf) :=
  isRightContinuousSecond_of_continuous_right (continuous_fImplication_right hf)

/-- Standard additive generator $f_0(x) = 1 - x$ valued in `ENNReal`. -/
noncomputable def stdFGenerator (x : I) : ℝ≥0∞ := ENNReal.ofReal (1 - (x : ℝ))

/-- Function-level definitional unfolding of `stdFGenerator`. -/
lemma stdFGenerator_def : stdFGenerator = fun x : I ↦ ENNReal.ofReal (1 - (x : ℝ)) := rfl

/-- Pointwise evaluation of `stdFGenerator`. -/
@[simp, grind =] lemma stdFGenerator_apply (x : I) :
    stdFGenerator x = ENNReal.ofReal (1 - (x : ℝ)) := rfl

/-- The standard linear map $f_0(x) = 1 - x$ is an $f$-generator. -/
theorem isFGenerator_stdFGenerator : IsFGenerator stdFGenerator :=
  IsFGenerator.ofReal (fun _ _ h ↦ sub_lt_sub_left (Subtype.coe_lt_coe.mpr h) 1)
    (continuous_const.sub continuous_subtypeVal) (by simp only [Set.Icc.coe_one, sub_self])

/-- The $f$-implication generated by $f_0(x) = 1 - x$ is `reichenbachImplication`. -/
theorem fImplication_stdFGenerator :
    fImplication stdFGenerator isFGenerator_stdFGenerator = reichenbachImplication := by
  funext x y
  have heq : ENNReal.ofReal (x : ℝ) * stdFGenerator y =
      stdFGenerator (reichenbachImplication x y) := by
    simp only [stdFGenerator_apply, coe_reichenbachImplication, ← ENNReal.ofReal_mul (nonneg x)]
    congr 1; ring
  rw [fImplication_apply, heq, fPseudoInv_apply]

/-- Positive witness: there exists an `ENNReal`-valued $f$-generator on $[0, 1]$. -/
lemma exists_isFGenerator : ∃ f, IsFGenerator f := ⟨stdFGenerator, isFGenerator_stdFGenerator⟩

/-- Negative witness: not every map $[0, 1] \to [0, \infty]$ is an $f$-generator. -/
lemma exists_not_isFGenerator : ∃ f, ¬ IsFGenerator f := by
  refine ⟨fun x ↦ ENNReal.ofReal ((x : ℝ) * (1 - x)), fun h ↦ ?_⟩
  have hanti := h.strictAnti zero_lt_halfUnitInterval
  simp only [Set.Icc.coe_zero, zero_mul, ENNReal.ofReal_zero] at hanti
  exact not_lt_of_ge zero_le hanti

/-- A multiplicative $g$-generator on $[0, 1]$ is a strictly increasing, continuous map
$g : [0, 1] \to [0, \infty]$ satisfying $g(0) = 0$. -/
def IsGGenerator (g : I → ℝ≥0∞) : Prop := StrictMono g ∧ Continuous g ∧ g 0 = 0

/-- Definitional unfolding of `IsGGenerator`. -/
@[simp, grind =] lemma isGGenerator_iff {g : I → ℝ≥0∞} :
    IsGGenerator g ↔ StrictMono g ∧ Continuous g ∧ g 0 = 0 := Iff.rfl

/-- Strict monotonicity of a $g$-generator. -/
lemma IsGGenerator.strictMono {g : I → ℝ≥0∞} (hg : IsGGenerator g) : StrictMono g := hg.1

/-- Continuity of a $g$-generator. -/
lemma IsGGenerator.continuous {g : I → ℝ≥0∞} (hg : IsGGenerator g) : Continuous g := hg.2.1

/-- Boundary law $g(0) = 0$ of a $g$-generator. -/
lemma IsGGenerator.map_zero {g : I → ℝ≥0∞} (hg : IsGGenerator g) : g 0 = 0 := hg.2.2

/-- Upper bound $g(x) \le g(1)$ for a $g$-generator on $[0, 1]$. -/
lemma IsGGenerator.apply_le_one {g : I → ℝ≥0∞} (hg : IsGGenerator g) (x : I) : g x ≤ g 1 :=
  hg.strictMono.monotone le_one'

/-- Any strictly increasing continuous real-valued map $g : [0, 1] \to \mathbb{R}$ with $g(0) = 0$
lifts via `ENNReal.ofReal` to an `ENNReal`-valued $g$-generator. -/
theorem IsGGenerator.ofReal {g : I → ℝ} (hmono : StrictMono g) (hcont : Continuous g)
    (h0 : g 0 = 0) : IsGGenerator (fun x ↦ ENNReal.ofReal (g x)) := by
  refine ⟨fun x₁ x₂ hlt ↦ ?_, ENNReal.continuous_ofReal.comp hcont,
    by simp only [h0, ENNReal.ofReal_zero]⟩
  have hnonneg : 0 ≤ g x₁ := h0 ▸ hmono.monotone (nonneg' : 0 ≤ x₁)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mpr (hmono hlt)

/-- Surjectivity of a $g$-generator onto $[0, g(1)]$. -/
lemma IsGGenerator.exists_apply_eq {g : I → ℝ≥0∞} (hg : IsGGenerator g) {t : ℝ≥0∞}
    (ht : t ≤ g 1) : ∃ z : I, g z = t := by
  have hmem : t ∈ Set.Icc (g 0) (g 1) := ⟨hg.map_zero.trans_le zero_le, ht⟩
  rcases intermediate_value_Icc nonneg' hg.continuous.continuousOn hmem with ⟨z, -, hz⟩
  exact ⟨z, hz⟩

/-- Pseudoinverse $g^{(-1)} : [0, \infty] \to [0, 1]$ of a $g$-generator $g$, equal to the unique
$z \in [0, 1]$ with $g(z) = t$ when $t \le g(1)$ and $1$ when $t > g(1)$. -/
noncomputable def gPseudoInv (g : I → ℝ≥0∞) (hg : IsGGenerator g) (t : ℝ≥0∞) : I := by
  classical exact if ht : t ≤ g 1 then (hg.exists_apply_eq ht).choose else 1

/-- Piecewise definitional unfolding of `gPseudoInv`. -/
lemma gPseudoInv_def (g : I → ℝ≥0∞) (hg : IsGGenerator g) (t : ℝ≥0∞) [Decidable (t ≤ g 1)] :
    gPseudoInv g hg t = if ht : t ≤ g 1 then (hg.exists_apply_eq ht).choose else 1 := by
  dsimp only [gPseudoInv]; split_ifs <;> rfl

/-- Right-inverse law $g(g^{(-1)}(t)) = t$ on $[0, g(1)]$ for a $g$-generator. -/
theorem apply_gPseudoInv {g : I → ℝ≥0∞} (hg : IsGGenerator g) {t : ℝ≥0∞} (ht : t ≤ g 1) :
    g (gPseudoInv g hg t) = t := by
  simp only [gPseudoInv, ht, ↓reduceDIte]; exact (hg.exists_apply_eq ht).choose_spec

/-- Left-inverse law $g^{(-1)}(g(x)) = x$ on $[0, 1]$ for a $g$-generator. -/
@[simp] theorem gPseudoInv_apply {g : I → ℝ≥0∞} (hg : IsGGenerator g) (x : I) :
    gPseudoInv g hg (g x) = x :=
  hg.strictMono.injective (apply_gPseudoInv hg (hg.apply_le_one x))

/-- Boundary evaluation $g^{(-1)}(0) = 0$ for a $g$-generator. -/
@[simp, grind =] theorem gPseudoInv_zero {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    gPseudoInv g hg 0 = 0 := by rw [← hg.map_zero, gPseudoInv_apply]

/-- Truncation law $g^{(-1)}(t) = 1$ for $t \ge g(1)$. -/
theorem gPseudoInv_of_ge {g : I → ℝ≥0∞} (hg : IsGGenerator g) {t : ℝ≥0∞} (ht : g 1 ≤ t) :
    gPseudoInv g hg t = 1 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · simp only [gPseudoInv, not_le_of_gt hlt, ↓reduceDIte]
  · rw [← heq, gPseudoInv_apply]

/-- The pseudoinverse $g^{(-1)} : [0, \infty] \to [0, 1]$ of a $g$-generator is monotone. -/
theorem gPseudoInv_monotone {g : I → ℝ≥0∞} (hg : IsGGenerator g) : Monotone (gPseudoInv g hg) :=
  fun _ t₂ h ↦ by
    by_cases ht₂ : g 1 ≤ t₂
    · rw [gPseudoInv_of_ge hg ht₂]; exact le_one'
    · push Not at ht₂
      rw [← hg.strictMono.le_iff_le, apply_gPseudoInv hg (h.trans ht₂.le),
        apply_gPseudoInv hg ht₂.le]
      exact h

/-- The pseudoinverse $g^{(-1)} : [0, \infty] \to [0, 1]$ of a $g$-generator is continuous. -/
theorem continuous_gPseudoInv {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    Continuous (gPseudoInv g hg) :=
  (gPseudoInv_monotone hg).continuous_of_surjective fun x ↦ ⟨g x, gPseudoInv_apply hg x⟩

/-- Yager's $g$-generated operation $I_g(x, y)$, equal to $1$ at $x = 0$ and
$g^{(-1)}(g(y) / x)$ for $x > 0$. -/
noncomputable def gImplication (g : I → ℝ≥0∞) (hg : IsGGenerator g) (x y : I) : I := by
  classical exact if x = 0 then 1 else gPseudoInv g hg (g y / ENNReal.ofReal (x : ℝ))

/-- Piecewise definitional unfolding of `gImplication`. -/
lemma gImplication_def (g : I → ℝ≥0∞) (hg : IsGGenerator g) (x y : I) [Decidable (x = 0)] :
    gImplication g hg x y =
      if x = 0 then 1 else gPseudoInv g hg (g y / ENNReal.ofReal (x : ℝ)) := by
  dsimp only [gImplication]; split_ifs <;> rfl

/-- Boundary evaluation $I_g(0, y) = 1$ for a $g$-generated operation. -/
@[simp, grind =] lemma gImplication_zero_left (g : I → ℝ≥0∞) (hg : IsGGenerator g) (y : I) :
    gImplication g hg 0 y = 1 := by dsimp only [gImplication]; simp only [↓reduceIte]

/-- Evaluation $I_g(x, y) = g^{(-1)}(g(y) / x)$ of a $g$-generated operation for $x > 0$. -/
@[simp, grind =] lemma gImplication_of_pos {g : I → ℝ≥0∞} (hg : IsGGenerator g) {x : I}
    (hx : 0 < x) (y : I) :
    gImplication g hg x y = gPseudoInv g hg (g y / ENNReal.ofReal (x : ℝ)) := by
  dsimp only [gImplication]; simp only [ne_of_gt hx, ↓reduceIte]

/-- Every $g$-generated operation $I_g$ is a fuzzy implication on $[0, 1]$. -/
theorem isFuzzyImplication_gImplication {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    IsFuzzyImplication (gImplication g hg) := by
  refine isFuzzyImplication_iff.mpr
    ⟨fun x₁ x₂ y hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_, gImplication_zero_left g hg 0, ?_, ?_⟩
  · by_cases hx₁ : x₁ = 0
    · subst hx₁; rw [gImplication_zero_left]; exact le_one'
    · have hx₁pos : 0 < x₁ := unitInterval.pos_iff_ne_zero.mpr hx₁
      have hx₂pos : 0 < x₂ := hx₁pos.trans_le hx
      rw [gImplication_of_pos hg hx₁pos, gImplication_of_pos hg hx₂pos]
      exact gPseudoInv_monotone hg
        (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (Subtype.coe_le_coe.mpr hx)) (g y))
  · by_cases hx : x = 0
    · subst hx; simp only [gImplication_zero_left, le_rfl]
    · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
      rw [gImplication_of_pos hg hxpos, gImplication_of_pos hg hxpos]
      exact gPseudoInv_monotone hg (ENNReal.div_le_div_right (hg.strictMono.monotone hy) _)
  · rw [gImplication_of_pos hg zero_lt_one, Set.Icc.coe_one, ENNReal.ofReal_one, div_one,
      gPseudoInv_apply]
  · rw [gImplication_of_pos hg zero_lt_one, hg.map_zero, ENNReal.zero_div, gPseudoInv_zero]

/-- Every $g$-generated implication satisfies left neutrality $I_g(1, y) = y$. -/
theorem hasLeftNeutrality_gImplication {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    HasLeftNeutrality (gImplication g hg) :=
  hasLeftNeutrality_iff.mpr fun y ↦ by
    rw [gImplication_of_pos hg zero_lt_one, Set.Icc.coe_one, ENNReal.ofReal_one, div_one,
      gPseudoInv_apply]

/-- For every $g$-generator $g$, the section $y \mapsto I_g(1, y)$ is strictly increasing. -/
theorem strictMono_gImplication_one {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    StrictMono (gImplication g hg 1) := (hasLeftNeutrality_gImplication hg).strictMono_one

/-- Every second-variable section $y \mapsto I_g(x, y)$ of a $g$-generated implication is
continuous. -/
theorem continuous_gImplication_right {g : I → ℝ≥0∞} (hg : IsGGenerator g) (x : I) :
    Continuous (gImplication g hg x) := by
  by_cases hx : x = 0
  · subst hx
    rw [show gImplication g hg 0 = fun _ ↦ (1 : I) from funext (gImplication_zero_left g hg)]
    exact continuous_const
  · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
    have hxpos' : 0 < (x : ℝ) := hxpos
    have hinv_ne_top : (ENNReal.ofReal (x : ℝ))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hxpos'))
    have heq : gImplication g hg x =
        fun y ↦ gPseudoInv g hg (g y * (ENNReal.ofReal (x : ℝ))⁻¹) :=
      funext fun y ↦ gImplication_of_pos hg hxpos y
    rw [heq]
    exact (continuous_gPseudoInv hg).comp
      ((ENNReal.continuous_mul_const hinv_ne_top).comp hg.continuous)

/-- Every $g$-generated implication is right-continuous in its second variable. -/
theorem isRightContinuousSecond_gImplication {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    IsRightContinuousSecond (gImplication g hg) :=
  isRightContinuousSecond_of_continuous_right (continuous_gImplication_right hg)

/-- Standard multiplicative generator $g_0(x) = x$ valued in `ENNReal`. -/
noncomputable def stdGGenerator (x : I) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

/-- Function-level definitional unfolding of `stdGGenerator`. -/
lemma stdGGenerator_def : stdGGenerator = fun x : I ↦ ENNReal.ofReal (x : ℝ) := rfl

/-- Pointwise evaluation of `stdGGenerator`. -/
@[simp, grind =] lemma stdGGenerator_apply (x : I) :
    stdGGenerator x = ENNReal.ofReal (x : ℝ) := rfl

/-- The identity map $g_0(x) = x$ is a $g$-generator. -/
theorem isGGenerator_stdGGenerator : IsGGenerator stdGGenerator :=
  IsGGenerator.ofReal (fun _ _ h ↦ Subtype.coe_lt_coe.mpr h) continuous_subtypeVal rfl

/-- The $g$-implication generated by $g_0(x) = x$ is `goguenImplication`. -/
theorem gImplication_stdGGenerator :
    gImplication stdGGenerator isGGenerator_stdGGenerator = goguenImplication := by
  funext x y
  by_cases hx : x = 0
  · subst hx; rw [gImplication_zero_left, goguenImplication_zero_left]
  · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
    have hxpos' : 0 < (x : ℝ) := hxpos
    rw [gImplication_of_pos isGGenerator_stdGGenerator hxpos]
    simp only [stdGGenerator_apply, ← ENNReal.ofReal_div_of_pos hxpos']
    rcases le_total y x with hyx | hxy
    · have hmin : min ((y : ℝ) / x) 1 = (y : ℝ) / x :=
        min_eq_left ((div_le_one hxpos').mpr hyx)
      have heq : ENNReal.ofReal ((y : ℝ) / x) = stdGGenerator (goguenImplication x y) := by
        rw [stdGGenerator_apply, coe_goguenImplication_of_pos hxpos, hmin]
      rw [heq, gPseudoInv_apply]
    · have hge : stdGGenerator 1 ≤ ENNReal.ofReal ((y : ℝ) / x) := by
        rw [stdGGenerator_apply, Set.Icc.coe_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div hxpos').mpr hxy)
      rw [gPseudoInv_of_ge isGGenerator_stdGGenerator hge]
      exact ((hasOrderingProperty_iff.mp hasOrderingProperty_goguenImplication x y).mpr hxy).symm

/-- Positive witness: there exists an `ENNReal`-valued $g$-generator on $[0, 1]$. -/
lemma exists_isGGenerator : ∃ g, IsGGenerator g := ⟨stdGGenerator, isGGenerator_stdGGenerator⟩

/-- Negative witness: not every map $[0, 1] \to [0, \infty]$ is a $g$-generator. -/
lemma exists_not_isGGenerator : ∃ g, ¬ IsGGenerator g := by
  refine ⟨fun x ↦ ENNReal.ofReal ((x : ℝ) * (1 - x)), fun h ↦ ?_⟩
  have hmono := h.strictMono halfUnitInterval_lt_one
  simp only [Set.Icc.coe_one, sub_self, mul_zero, ENNReal.ofReal_zero] at hmono
  exact not_lt_of_ge zero_le hmono

end AdditiveAndMultiplicativeGenerators

section CopulaGeneratedImplications

open unitInterval

variable {C : I → I → I}

/-- Real value of the conditional copula ratio, equal to $1$ at $x = 0$ and $C(x, y) / x$ for
$x > 0$. -/
noncomputable def probImplicationReal (C : I → I → I) (x y : I) : ℝ :=
  if (x : ℝ) = 0 then 1 else (C x y : ℝ) / x

/-- Function-level definitional unfolding of `probImplicationReal`. -/
lemma probImplicationReal_def (C : I → I → I) :
    probImplicationReal C = fun x y : I ↦ if (x : ℝ) = 0 then 1 else (C x y : ℝ) / x := rfl

/-- Boundary evaluation of `probImplicationReal` at $x = 0$. -/
@[simp, grind =] lemma probImplicationReal_zero_left (C : I → I → I) (y : I) :
    probImplicationReal C 0 y = 1 := by
  simp only [probImplicationReal, Set.Icc.coe_zero, ↓reduceIte]

/-- Evaluation of `probImplicationReal` for $x > 0$. -/
@[simp, grind =] lemma probImplicationReal_of_pos (C : I → I → I) {x : I} (hx : 0 < x) (y : I) :
    probImplicationReal C x y = (C x y : ℝ) / x := by
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt (Subtype.coe_lt_coe.mpr hx)
  simp only [probImplicationReal, hx0, ↓reduceIte]

/-- Range bound `probImplicationReal C x y ∈ [0, 1]` for a unit copula $C$. -/
lemma probImplicationReal_mem_Icc (hC : IsUnitCopula C) (x y : I) :
    probImplicationReal C x y ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [probImplicationReal]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact unitInterval.div_mem (nonneg _) (nonneg x)
      (Subtype.coe_le_coe.mpr ((hC.le_min x y).trans (min_le_left x y)))

/-- Grzegorzewski's probabilistic operator $I_C(x, y)$, equal to $1$ at $x = 0$ and $C(x, y) / x$
for $x > 0$, associated with a two-dimensional copula $C$ on $[0, 1]$. -/
noncomputable def probImplication (C : I → I → I) (hC : IsUnitCopula C) (x y : I) : I :=
  ⟨probImplicationReal C x y, probImplicationReal_mem_Icc hC x y⟩

/-- Function-level definitional unfolding of `probImplication`. -/
lemma probImplication_def (C : I → I → I) (hC : IsUnitCopula C) :
    probImplication C hC =
      fun x y ↦ ⟨probImplicationReal C x y, probImplicationReal_mem_Icc hC x y⟩ := rfl

/-- Boundary evaluation $I_C(0, y) = 1$ for the probabilistic operator of a unit copula. -/
@[simp, grind =] lemma probImplication_zero_left (hC : IsUnitCopula C) (y : I) :
    probImplication C hC 0 y = 1 :=
  Subtype.ext (probImplicationReal_zero_left C y)

/-- Real coercion $I_C(x, y) = C(x, y) / x$ of the probabilistic operator for $x > 0$. -/
@[simp, grind =] lemma coe_probImplication_of_pos (hC : IsUnitCopula C) {x : I} (hx : 0 < x)
    (y : I) : (probImplication C hC x y : ℝ) = (C x y : ℝ) / x :=
  probImplicationReal_of_pos C hx y

/-- Every probabilistic operator $I_C$ associated with a unit copula satisfies left neutrality. -/
theorem hasLeftNeutrality_probImplication (hC : IsUnitCopula C) :
    HasLeftNeutrality (probImplication C hC) :=
  hasLeftNeutrality_iff.mpr fun y ↦ Subtype.ext <| by
    have h1 : C 1 y = y :=
      isLeftNeutral_iff.mp (isNeutral_iff.mp (isSemiCopula_iff.mp hC.isSemiCopula).2).1 y
    rw [coe_probImplication_of_pos hC zero_lt_one, h1, Set.Icc.coe_one, div_one]

/-- For every unit copula $C$, the section $y \mapsto I_C(1, y)$ is strictly increasing. -/
theorem strictMono_probImplication_one (hC : IsUnitCopula C) :
    StrictMono (probImplication C hC 1) := (hasLeftNeutrality_probImplication hC).strictMono_one

/-- Every second-variable section $y \mapsto I_C(x, y)$ of a probabilistic operator is
continuous. -/
theorem continuous_probImplication_right (hC : IsUnitCopula C) (x : I) :
    Continuous (probImplication C hC x) := by
  by_cases hx : x = 0
  · subst hx
    rw [show probImplication C hC 0 = fun _ ↦ (1 : I) from funext (probImplication_zero_left hC)]
    exact continuous_const
  · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
    have hcont : Continuous (fun y : I ↦ (C x y : ℝ) / x) :=
      ((continuous_subtypeVal.comp (hC.continuous.comp
        (continuous_const.prodMk continuous_id)))).div_const (x : ℝ)
    have hmem : ∀ y : I, (C x y : ℝ) / x ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
      rw [← coe_probImplication_of_pos hC hxpos y]; exact (probImplication C hC x y).property
    have heq : probImplication C hC x = fun y ↦ ⟨(C x y : ℝ) / x, hmem y⟩ :=
      funext fun y ↦ Subtype.ext (coe_probImplication_of_pos hC hxpos y)
    rw [heq]; exact Continuous.subtype_mk hcont hmem

/-- Every probabilistic operator $I_C$ is right-continuous in its second variable. -/
theorem isRightContinuousSecond_probImplication (hC : IsUnitCopula C) :
    IsRightContinuousSecond (probImplication C hC) :=
  isRightContinuousSecond_of_continuous_right (continuous_probImplication_right hC)

/-- Left-tail decreasing property on $B : [0, 1]^2 \to [0, 1]$: for every $y \in [0, 1]$ and
$0 < x_1 \le x_2$, $B(x_2, y) / x_2 \le B(x_1, y) / x_1$. -/
def IsLeftTailDecreasing (C : I → I → I) : Prop :=
  ∀ ⦃x₁ x₂ : I⦄ (y : I), 0 < x₁ → x₁ ≤ x₂ → (C x₂ y : ℝ) / x₂ ≤ (C x₁ y : ℝ) / x₁

/-- Definitional unfolding of `IsLeftTailDecreasing`. -/
@[simp, grind =] lemma isLeftTailDecreasing_iff :
    IsLeftTailDecreasing C ↔ ∀ ⦃x₁ x₂ : I⦄ (y : I),
      0 < x₁ → x₁ ≤ x₂ → (C x₂ y : ℝ) / x₂ ≤ (C x₁ y : ℝ) / x₁ := Iff.rfl

/-- Grzegorzewski's characterization of probabilistic implications: for a unit copula $C$, the
conditional ratio $I_C$ is a fuzzy implication if and only if $C$ satisfies
`IsLeftTailDecreasing`. -/
theorem isFuzzyImplication_probImplication_iff (hC : IsUnitCopula C) :
    IsFuzzyImplication (probImplication C hC) ↔ IsLeftTailDecreasing C := by
  have hln := hasLeftNeutrality_iff.mp (hasLeftNeutrality_probImplication hC)
  have hagg := (isSemiCopula_iff.mp hC.isSemiCopula).1
  refine ⟨fun hI ↦ isLeftTailDecreasing_iff.mpr fun x₁ x₂ y hx₁ hx ↦ ?_,
    fun hltd ↦ isFuzzyImplication_iff.mpr ⟨fun x₁ x₂ y hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_,
      probImplication_zero_left hC 0, hln 1, hln 0⟩⟩
  · have hx₂ : 0 < x₂ := hx₁.trans_le hx
    have hle := Subtype.coe_le_coe.mpr (hI.anti_left y hx)
    rwa [coe_probImplication_of_pos hC hx₁, coe_probImplication_of_pos hC hx₂] at hle
  · by_cases hx₁ : x₁ = 0
    · subst hx₁; rw [probImplication_zero_left]; exact le_one'
    · have hx₁pos : 0 < x₁ := unitInterval.pos_iff_ne_zero.mpr hx₁
      have hx₂pos : 0 < x₂ := hx₁pos.trans_le hx
      rw [← Subtype.coe_le_coe, coe_probImplication_of_pos hC hx₁pos,
        coe_probImplication_of_pos hC hx₂pos]
      exact isLeftTailDecreasing_iff.mp hltd y hx₁pos hx
  · by_cases hx : x = 0
    · subst hx; simp only [probImplication_zero_left, le_rfl]
    · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
      rw [← Subtype.coe_le_coe, coe_probImplication_of_pos hC hxpos,
        coe_probImplication_of_pos hC hxpos]
      exact div_le_div_of_nonneg_right (Subtype.coe_le_coe.mpr (hagg.mono le_rfl hy)) (nonneg x)

/-- The product copula $T_{\mathrm{P}}$ satisfies `IsLeftTailDecreasing`. -/
theorem isLeftTailDecreasing_product : IsLeftTailDecreasing TNorm.product :=
  isLeftTailDecreasing_iff.mpr fun x₁ x₂ y hx₁ hx ↦ by
    have hx₁' : (x₁ : ℝ) ≠ 0 := ne_of_gt (Subtype.coe_lt_coe.mpr hx₁)
    have hx₂' : (x₂ : ℝ) ≠ 0 := ne_of_gt (Subtype.coe_lt_coe.mpr (hx₁.trans_le hx))
    simp only [TNorm.coe_product, mul_div_cancel_left₀ _ hx₁', mul_div_cancel_left₀ _ hx₂', le_rfl]

/-- The Gödel copula $T_{\mathrm{G}}$ satisfies `IsLeftTailDecreasing`. -/
theorem isLeftTailDecreasing_godel : IsLeftTailDecreasing TNorm.godel :=
  isLeftTailDecreasing_iff.mpr fun x₁ x₂ y hx₁ hx ↦ by
    have hx₁pos : (0 : ℝ) < x₁ := hx₁
    have hx₂pos : (0 : ℝ) < x₂ := hx₁.trans_le hx
    simp only [TNorm.coe_godel]
    rcases le_total (y : ℝ) x₁ with hy₁ | hy₁
    · rw [min_eq_right (hy₁.trans hx), min_eq_right hy₁]
      exact div_le_div_of_nonneg_left (nonneg y) hx₁pos hx
    · rw [min_eq_left hy₁, div_self (ne_of_gt hx₁pos), div_le_one hx₂pos]
      exact min_le_left _ _

/-- The Łukasiewicz copula $T_{\mathrm{L}}$ fails `IsLeftTailDecreasing`. -/
theorem not_isLeftTailDecreasing_lukasiewicz : ¬ IsLeftTailDecreasing TNorm.lukasiewicz := by
  intro h
  have hle :=
    isLeftTailDecreasing_iff.mp h threeQuartersUnitInterval zero_lt_halfUnitInterval le_one'
  simp only [TNorm.coe_lukasiewicz, Set.Icc.coe_one, coe_threeQuartersUnitInterval,
    coe_halfUnitInterval] at hle
  norm_num at hle

/-- The probabilistic operator $I_{T_{\mathrm{L}}}$ induced by the Łukasiewicz copula is not a
fuzzy implication. -/
theorem not_isFuzzyImplication_probImplication_lukasiewicz :
    ¬ IsFuzzyImplication (probImplication TNorm.lukasiewicz isUnitCopula_lukasiewicz) :=
  mt (isFuzzyImplication_probImplication_iff isUnitCopula_lukasiewicz).mp
    not_isLeftTailDecreasing_lukasiewicz

/-- Positive witness: there exists a binary operation on $[0, 1]$ satisfying
`IsLeftTailDecreasing`. -/
lemma exists_isLeftTailDecreasing : ∃ C, IsLeftTailDecreasing C :=
  ⟨TNorm.product, isLeftTailDecreasing_product⟩

/-- Negative witness: not every binary operation on $[0, 1]$ satisfies `IsLeftTailDecreasing`. -/
lemma exists_not_isLeftTailDecreasing : ∃ C, ¬ IsLeftTailDecreasing C :=
  ⟨TNorm.lukasiewicz, not_isLeftTailDecreasing_lukasiewicz⟩

/-- Range bound `C x y - x + 1 ∈ [0, 1]` for a unit copula $C$. -/
lemma probSImplication_mem_Icc (hC : IsUnitCopula C) (x y : I) :
    (C x y : ℝ) - x + 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hle : (C x y : ℝ) ≤ x :=
    Subtype.coe_le_coe.mpr ((hC.le_min x y).trans (min_le_left x y))
  exact ⟨by linarith [nonneg (C x y), le_one x], by linarith⟩

/-- Grzegorzewski's probabilistic $S$-implication $\tilde{I}_C(x, y) = C(x, y) - x + 1$ associated
with a two-dimensional copula $C$ on $[0, 1]$. -/
def probSImplication (C : I → I → I) (hC : IsUnitCopula C) (x y : I) : I :=
  ⟨(C x y : ℝ) - x + 1, probSImplication_mem_Icc hC x y⟩

/-- Function-level definitional unfolding of `probSImplication`. -/
lemma probSImplication_def (C : I → I → I) (hC : IsUnitCopula C) :
    probSImplication C hC = fun x y ↦ ⟨(C x y : ℝ) - x + 1, probSImplication_mem_Icc hC x y⟩ := rfl

/-- Real coercion $\tilde{I}_C(x, y) = C(x, y) - x + 1$ of `probSImplication`. -/
@[simp, grind =] lemma coe_probSImplication (hC : IsUnitCopula C) (x y : I) :
    (probSImplication C hC x y : ℝ) = (C x y : ℝ) - x + 1 := rfl

/-- For every unit copula $C$, the probabilistic $S$-implication $\tilde{I}_C$ is unconditionally
a fuzzy implication on $[0, 1]$. -/
theorem isFuzzyImplication_probSImplication (hC : IsUnitCopula C) :
    IsFuzzyImplication (probSImplication C hC) := by
  have hagg := (isSemiCopula_iff.mp hC.isSemiCopula).1
  have h10 : C 1 0 = 0 :=
    isRightAnnihilator_iff.mp
      (isAnnihilator_iff.mp hC.isConjunctiveAggregation.isAnnihilator_zero).2 1
  refine isFuzzyImplication_iff.mpr ⟨fun x₁ x₂ y hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_, ?_, ?_, ?_⟩
  · rw [← Subtype.coe_le_coe, coe_probSImplication, coe_probSImplication]
    linarith [hC.sub_le_sub_left hx y]
  · rw [← Subtype.coe_le_coe, coe_probSImplication, coe_probSImplication]
    linarith [Subtype.coe_le_coe.mpr (hagg.mono (le_rfl : x ≤ x) hy)]
  · ext; simp only [coe_probSImplication, hagg.map_zero_zero, Set.Icc.coe_zero, sub_zero, zero_add,
      Set.Icc.coe_one]
  · ext; simp only [coe_probSImplication, hagg.map_one_one, Set.Icc.coe_one, sub_self, zero_add]
  · ext; simp only [coe_probSImplication, h10, Set.Icc.coe_zero, Set.Icc.coe_one, zero_sub,
      neg_add_cancel]

/-- Every probabilistic $S$-implication satisfies left neutrality. -/
theorem hasLeftNeutrality_probSImplication (hC : IsUnitCopula C) :
    HasLeftNeutrality (probSImplication C hC) :=
  hasLeftNeutrality_iff.mpr fun y ↦ Subtype.ext <| by
    have h1 : C 1 y = y :=
      isLeftNeutral_iff.mp (isNeutral_iff.mp (isSemiCopula_iff.mp hC.isSemiCopula).2).1 y
    simp only [coe_probSImplication, h1, Set.Icc.coe_one, sub_add_cancel]

/-- For every unit copula $C$, the section $y \mapsto \tilde{I}_C(1, y)$ is strictly increasing. -/
theorem strictMono_probSImplication_one (hC : IsUnitCopula C) :
    StrictMono (probSImplication C hC 1) := (hasLeftNeutrality_probSImplication hC).strictMono_one

/-- Every probabilistic $S$-implication $\tilde{I}_C$ is jointly continuous on $[0, 1]^2$. -/
theorem continuous_probSImplication (hC : IsUnitCopula C) :
    Continuous (fun p : I × I ↦ probSImplication C hC p.1 p.2) :=
  Continuous.subtype_mk
    (((continuous_subtypeVal.comp hC.continuous).sub
      (continuous_subtypeVal.comp continuous_fst)).add continuous_const) _

/-- Every probabilistic $S$-implication $\tilde{I}_C$ is right-continuous in its second variable. -/
theorem isRightContinuousSecond_probSImplication (hC : IsUnitCopula C) :
    IsRightContinuousSecond (probSImplication C hC) :=
  isRightContinuousSecond_of_continuous (continuous_probSImplication hC)

end CopulaGeneratedImplications
