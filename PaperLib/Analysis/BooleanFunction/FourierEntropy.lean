module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Fourier Shannon Entropy, Fourier Min-Entropy, and the Fourier Entropy–Influence Conjecture

Base-2 Shannon entropy and min-entropy of the Walsh–Fourier probability distribution
`BooleanFunction.fourierDist` on `Finset ι`, their `PMF` bridge via
`BooleanFunction.fourierPMF` to `InformationTheory.pmfEntropyBase` and
`InformationTheory.pmfMinEntropy`, coordinate-reindexing invariance, the open
Friedgut–Kalai Fourier Entropy–Influence (FEI) and Fourier Min-Entropy–Influence (FMEI) conjecture
predicates, unconditional FEI bounds for degree-$\le 1$ functions and $J$-juntas, and concrete
small-cube witnesses establishing sharpness of $C \ge 2$ and strict min-entropy separation.

## Main declarations

- `BooleanFunction.fourierDist`, `BooleanFunction.fourierDist_nonneg`,
  `BooleanFunction.sum_fourierDist_eq_one`, `BooleanFunction.fourierPMF`,
  `BooleanFunction.fourierPMF_apply`: the Walsh–Fourier squared-coefficient distribution
  $\widehat{f}(S)^2$ and its `PMF (Finset ι)` realization for unit-$L^2$-norm functions.
- `BooleanFunction.fourierShannonEntropy`,
  `BooleanFunction.fourierShannonEntropy_eq_pmfEntropyBase`,
  `BooleanFunction.fourierShannonEntropy_nonneg_of_cubeExpect_sq_eq_one`,
  `BooleanFunction.IsBoolValued.fourierShannonEntropy_nonneg`,
  `BooleanFunction.IsBoolValued.fourierShannonEntropy_le_card`,
  `BooleanFunction.fourierShannonEntropy_eq_zero_of_fourierCoeff_sq_eq_one`,
  `BooleanFunction.fourierShannonEntropy_eq_zero_iff`,
  `BooleanFunction.fourierShannonEntropy_walshChar`,
  `BooleanFunction.fourierShannonEntropy_const`: base-2 Fourier Shannon entropy
  $H(\widehat{f}^2)$, `pmfEntropyBase 2` bridge, nonnegativity, dimension upper bound, and exact
  zero-entropy characterization.
- `BooleanFunction.maxFourierWeight`, `BooleanFunction.one_div_card_le_maxFourierWeight`,
  `BooleanFunction.maxFourierWeight_pos`, `BooleanFunction.maxFourierWeight_le_one`,
  `BooleanFunction.fourierMinEntropy`,
  `BooleanFunction.fourierMinEntropy_eq_pmfMinEntropy_div_log_two`,
  `BooleanFunction.IsBoolValued.fourierMinEntropy_nonneg`,
  `BooleanFunction.IsBoolValued.fourierMinEntropy_le_fourierShannonEntropy`: maximal squared
  Fourier weight, Fourier min-entropy $H_\infty(\widehat{f}^2) = -\log_2 \max_S \widehat{f}(S)^2$,
  `pmfMinEntropy` bridge, and $H_\infty \le H$.
- `BooleanFunction.HasFourierEntropyInfluenceBound`,
  `BooleanFunction.HasFourierMinEntropyInfluenceBound`,
  `BooleanFunction.FourierEntropyInfluenceConjecture`,
  `BooleanFunction.FourierMinEntropyInfluenceConjecture`,
  `BooleanFunction.fourierEntropyInfluenceConjecture_iff_forall_fintype`,
  `BooleanFunction.fourierMinEntropyInfluenceConjecture_iff_forall_fintype`,
  `BooleanFunction.HasFourierEntropyInfluenceBound.to_minEntropy`,
  `BooleanFunction.FourierEntropyInfluenceConjecture.to_minEntropy`: canonical `Prop` predicates for
  the FEI and FMEI conjectures, equivalence across all finite coordinate types, and implication
  `FEI → FMEI`.
- `BooleanFunction.fourierShannonEntropy_le_totalInf_of_hasFourierDegreeLE_one`,
  `BooleanFunction.fourierShannonEntropy_le_card_of_dependsOnlyOn`,
  `BooleanFunction.fourierShannonEntropy_le_mul_totalInf_of_dependsOnlyOn`: unconditional FEI
  bounds for degree-$\le 1$ Boolean functions and arbitrary $J$-juntas.
- `BooleanFunction.andTwo`, `BooleanFunction.fourierCoeff_andTwo_sq`,
  `BooleanFunction.fourierShannonEntropy_andTwo`, `BooleanFunction.fourierMinEntropy_andTwo`,
  `BooleanFunction.totalInf_andTwo`,
  `BooleanFunction.not_forall_hasFourierEntropyInfluenceBound_of_lt_two`,
  `BooleanFunction.not_forall_hasFourierMinEntropyInfluenceBound_of_lt_two`,
  `BooleanFunction.hasFourierEntropyInfluenceBound_walshChar`,
  `BooleanFunction.andThree`: two- and three-variable conjunction witnesses, sharpness of $C \ge 2$
  for both FEI and FMEI, Walsh-character positive witnesses, and strict $H_\infty < H$ separation.

## References

* Aniruddha Biswas, Palash Sarkar, *Influence of a Set of Variables on a Boolean Function*,
  arXiv:2107.08676 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction ENNReal
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Walsh–Fourier Probability Distribution and `PMF` Bridge -/

section DistributionAndPMF

variable {ι : Type*} [Fintype ι]

/-- Walsh–Fourier spectral weight $\widehat{f}(S)^2$ at subset $S \subseteq \iota$. -/
def fourierDist (f : Ω[ι] → ℝ) (S : Finset ι) : ℝ :=
  fourierCoeff f S ^ 2

/-- Definitional unfolding of `BooleanFunction.fourierDist`. -/
lemma fourierDist_def (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierDist f S = fourierCoeff f S ^ 2 :=
  rfl

/-- Every Walsh–Fourier spectral weight is nonnegative. -/
lemma fourierDist_nonneg (f : Ω[ι] → ℝ) (S : Finset ι) : 0 ≤ fourierDist f S :=
  sq_nonneg _

@[simp] lemma fourierDist_neg (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierDist (fun x ↦ -f x) S = fourierDist f S := by
  simp [fourierDist_def]

/-- Total Walsh–Fourier probability mass equals $1$ whenever $\mathbb{E}[f^2] = 1$. -/
theorem sum_fourierDist_eq_one {f : Ω[ι] → ℝ} (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    ∑ S : Finset ι, fourierDist f S = 1 := by
  simp_rw [fourierDist_def]
  rw [← parseval f, hf]

/-- Total Walsh–Fourier probability mass equals $1$ for every Boolean-valued ($\pm 1$) function. -/
theorem IsBoolValued.sum_fourierDist_eq_one {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    ∑ S : Finset ι, fourierDist f S = 1 :=
  BooleanFunction.sum_fourierDist_eq_one hf.cubeExpect_sq

/-- The Walsh–Fourier probability mass function on `Finset ι` induced by a unit-$L^2$-norm
function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
def fourierPMF (f : Ω[ι] → ℝ) (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) : PMF (Finset ι) :=
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (fourierDist f S)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ fourierDist_nonneg f S,
      sum_fourierDist_eq_one hf, ENNReal.ofReal_one])

/-- Definitional unfolding of `BooleanFunction.fourierPMF`. -/
lemma fourierPMF_def (f : Ω[ι] → ℝ) (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    fourierPMF f hf = PMF.ofFintype (fun S ↦ ENNReal.ofReal (fourierDist f S)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ fourierDist_nonneg f S,
        sum_fourierDist_eq_one hf, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise mass evaluation of `BooleanFunction.fourierPMF`. -/
@[simp, grind =] lemma fourierPMF_apply (f : Ω[ι] → ℝ) (hf : cubeExpect (fun x ↦ f x ^ 2) = 1)
    (S : Finset ι) :
    fourierPMF f hf S = ENNReal.ofReal (fourierDist f S) :=
  rfl

lemma toReal_fourierPMF_apply (f : Ω[ι] → ℝ) (hf : cubeExpect (fun x ↦ f x ^ 2) = 1)
    (S : Finset ι) :
    (fourierPMF f hf S).toReal = fourierDist f S :=
  ENNReal.toReal_ofReal (fourierDist_nonneg f S)

end DistributionAndPMF

/-! ### Base-2 Fourier Shannon Entropy and Min-Entropy -/

section EntropyAndMinEntropy

variable {ι : Type*} [Fintype ι]

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

private lemma one_div_log_two_lt_two : 1 / Real.log 2 < 2 := by
  have hlt := Real.self_sub_one_lt_mul_log (x := (2 : ℝ)) (by norm_num) (by norm_num)
  rw [div_lt_iff₀ log_two_pos]
  linarith

/-- Base-2 Fourier Shannon entropy $H(\widehat{f}^2) := -\sum_{S \subseteq \iota}
\widehat{f}(S)^2 \log_2(\widehat{f}(S)^2)$ of $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
def fourierShannonEntropy (f : Ω[ι] → ℝ) : ℝ :=
  - ∑ S : Finset ι, fourierCoeff f S ^ 2 * Real.logb 2 (fourierCoeff f S ^ 2)

/-- Definitional unfolding of `BooleanFunction.fourierShannonEntropy`. -/
lemma fourierShannonEntropy_def (f : Ω[ι] → ℝ) :
    fourierShannonEntropy f =
      - ∑ S : Finset ι, fourierCoeff f S ^ 2 * Real.logb 2 (fourierCoeff f S ^ 2) :=
  rfl

@[simp] lemma fourierShannonEntropy_zero : fourierShannonEntropy (0 : Ω[ι] → ℝ) = 0 := by
  simp [fourierShannonEntropy_def]

@[simp] lemma fourierShannonEntropy_neg (f : Ω[ι] → ℝ) :
    fourierShannonEntropy (fun x ↦ -f x) = fourierShannonEntropy f := by
  simp [fourierShannonEntropy_def]

/-- Bridge identifying `BooleanFunction.fourierShannonEntropy` with
`InformationTheory.pmfEntropyBase 2` of `BooleanFunction.fourierPMF`. -/
theorem fourierShannonEntropy_eq_pmfEntropyBase (f : Ω[ι] → ℝ)
    (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    fourierShannonEntropy f = InformationTheory.pmfEntropyBase 2 (fourierPMF f hf) := by
  rw [fourierShannonEntropy_def, InformationTheory.pmfEntropyBase_def, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [toReal_fourierPMF_apply, fourierDist_def, Real.negMulLog_def, Real.logb]
  simp only [Nat.cast_ofNat]
  ring

/-- Nonnegativity of `BooleanFunction.fourierShannonEntropy` whenever $\mathbb{E}[f^2] = 1$. -/
theorem fourierShannonEntropy_nonneg_of_cubeExpect_sq_eq_one {f : Ω[ι] → ℝ}
    (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) : 0 ≤ fourierShannonEntropy f := by
  rw [fourierShannonEntropy_eq_pmfEntropyBase f hf]
  exact InformationTheory.pmfEntropyBase_nonneg 2 (fourierPMF f hf)

/-- Nonnegativity of `BooleanFunction.fourierShannonEntropy` for Boolean-valued ($\pm 1$)
functions. -/
theorem IsBoolValued.fourierShannonEntropy_nonneg {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    0 ≤ fourierShannonEntropy f :=
  fourierShannonEntropy_nonneg_of_cubeExpect_sq_eq_one hf.cubeExpect_sq

/-- Uniform dimension upper bound $H(\widehat{f}^2) \le |\iota|$ for every Boolean-valued
($\pm 1$) function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
theorem IsBoolValued.fourierShannonEntropy_le_card {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    fourierShannonEntropy f ≤ Fintype.card ι := by
  let p := fourierPMF f hf.cubeExpect_sq
  have hle := InformationTheory.pmfRenyiEntropy_le_log_card 1 p
  rw [InformationTheory.pmfRenyiEntropy_one,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by norm_num : 2 ≤ 2) p,
    ← fourierShannonEntropy_eq_pmfEntropyBase f hf.cubeExpect_sq] at hle
  have hcard : (Fintype.card (Finset ι) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_finset]; push_cast; rfl
  have h1le : (1 : ℝ) ≤ Fintype.card (Finset ι) := by
    rw [hcard]; exact one_le_pow₀ (by norm_num)
  have hreal : Real.log 2 * fourierShannonEntropy f ≤ Real.log (Fintype.card (Finset ι)) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg h1le)).mp hle
  rw [hcard, Real.log_pow] at hreal
  exact (mul_le_mul_iff_right₀ log_two_pos).mp (by linarith)

/-- Any unit-$L^2$-norm function concentrated on a single Walsh character ($\widehat{f}(T)^2 = 1$)
has vanishing `BooleanFunction.fourierShannonEntropy`. -/
theorem fourierShannonEntropy_eq_zero_of_fourierCoeff_sq_eq_one {f : Ω[ι] → ℝ}
    (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) {T : Finset ι} (hT : fourierCoeff f T ^ 2 = 1) :
    fourierShannonEntropy f = 0 := by
  classical
  have hsum := sum_fourierDist_eq_one hf
  simp_rw [fourierDist_def] at hsum
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset ι))
    (fun S ↦ fourierCoeff f S ^ 2) (Finset.mem_univ T)
  rw [hT, hsum] at hsplit
  have herase0 : ∑ S ∈ Finset.univ.erase T, fourierCoeff f S ^ 2 = 0 := by linarith
  have hzero : ∀ S ≠ T, fourierCoeff f S ^ 2 = 0 := fun S hST ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase0 S
      (Finset.mem_erase.mpr ⟨hST, Finset.mem_univ S⟩)
  rw [fourierShannonEntropy_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hST : S = T
  · rw [hST, hT, Real.logb_one, mul_zero]
  · rw [hzero S hST, zero_mul]

/-- Every Walsh character $\chi_T$ has vanishing `BooleanFunction.fourierShannonEntropy`. -/
@[simp] theorem fourierShannonEntropy_walshChar (T : Finset ι) :
    fourierShannonEntropy (walshChar T) = 0 := by
  classical
  refine fourierShannonEntropy_eq_zero_of_fourierCoeff_sq_eq_one
    (isBoolValued_iff.mpr (walshChar_eq_one_or_neg_one T)).cubeExpect_sq (T := T) ?_
  simp [fourierCoeff_walshChar]

/-- Every constant $\pm 1$ function has vanishing `BooleanFunction.fourierShannonEntropy`. -/
theorem fourierShannonEntropy_const (c : ℝ) (hc : c = 1 ∨ c = -1) :
    fourierShannonEntropy (fun _ : Ω[ι] ↦ c) = 0 := by
  have hbool : IsBoolValued (fun _ : Ω[ι] ↦ c) := fun _ ↦ hc
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  exact fourierShannonEntropy_eq_zero_of_fourierCoeff_sq_eq_one hbool.cubeExpect_sq (T := ∅)
    (by simp [hc2])

/-- Zero-entropy characterization for Boolean-valued ($\pm 1$) functions:
$H(\widehat{f}^2) = 0 \iff \exists S \subseteq \iota,\, |\widehat{f}(S)| = 1$. -/
theorem fourierShannonEntropy_eq_zero_iff {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    fourierShannonEntropy f = 0 ↔ ∃ S : Finset ι, |fourierCoeff f S| = 1 := by
  classical
  let p := fourierPMF f hf.cubeExpect_sq
  have hbridge : fourierShannonEntropy f = 0 ↔ InformationTheory.pmfRenyiEntropy 1 p = 0 := by
    rw [InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by norm_num : 2 ≤ 2) p,
      ← fourierShannonEntropy_eq_pmfEntropyBase f hf.cubeExpect_sq]
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    have hle : Real.log 2 * fourierShannonEntropy f ≤ 0 := ENNReal.ofReal_eq_zero.mp h
    have hge : 0 ≤ Real.log 2 * fourierShannonEntropy f :=
      mul_nonneg log_two_pos.le hf.fourierShannonEntropy_nonneg
    exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left log_two_pos.ne'
  rw [hbridge, InformationTheory.pmfRenyiEntropy_eq_zero_iff]
  refine ⟨fun ⟨S, hpS⟩ ↦ ⟨S, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S, ?_⟩⟩
  · have h1 : p S = 1 := by simp [hpS]
    rw [show p S = ENNReal.ofReal (fourierDist f S) from rfl,
      ENNReal.ofReal_eq_one, fourierDist_def, sq_eq_one_iff] at h1
    exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mpr h1
  · ext T
    by_cases hTS : T = S
    · subst hTS
      have hsq : fourierCoeff f T ^ 2 = 1 :=
        sq_eq_one_iff.mpr ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hS)
      simp [p, fourierDist_def, hsq]
    · have hsum := sum_fourierDist_eq_one hf.cubeExpect_sq
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset ι))
        (fun U ↦ fourierDist f U) (Finset.mem_univ S)
      have hSsq : fourierDist f S = 1 := by
        rw [fourierDist_def, sq_eq_one_iff]
        exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hS
      rw [hSsq, hsum] at hsplit
      have herase0 : ∑ U ∈ Finset.univ.erase S, fourierDist f U = 0 := by linarith
      have hT0 : fourierDist f T = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ fourierDist_nonneg f _).mp
          herase0 T (Finset.mem_erase.mpr ⟨hTS, Finset.mem_univ T⟩)
      simp [p, hTS, hT0]

/-- Maximal squared Walsh–Fourier coefficient $\max_{S \subseteq \iota} \widehat{f}(S)^2$
over the nonempty finite type `Finset ι`. -/
def maxFourierWeight (f : Ω[ι] → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun S ↦ fourierCoeff f S ^ 2)

/-- Definitional unfolding of `BooleanFunction.maxFourierWeight`. -/
lemma maxFourierWeight_def (f : Ω[ι] → ℝ) :
    maxFourierWeight f = Finset.univ.sup' Finset.univ_nonempty (fun S ↦ fourierCoeff f S ^ 2) :=
  rfl

lemma maxFourierWeight_nonneg (f : Ω[ι] → ℝ) : 0 ≤ maxFourierWeight f := by
  rw [maxFourierWeight_def]
  have hle : fourierCoeff f ∅ ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun S ↦ fourierCoeff f S ^ 2) :=
    Finset.le_sup' (fun S : Finset ι ↦ fourierCoeff f S ^ 2) (Finset.mem_univ (∅ : Finset ι))
  exact (sq_nonneg _).trans hle

lemma fourierDist_le_maxFourierWeight (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierDist f S ≤ maxFourierWeight f :=
  Finset.le_sup' (fun T : Finset ι ↦ fourierCoeff f T ^ 2) (Finset.mem_univ S)

@[simp] lemma maxFourierWeight_neg (f : Ω[ι] → ℝ) :
    maxFourierWeight (fun x ↦ -f x) = maxFourierWeight f := by
  simp [maxFourierWeight_def]

/-- Pigeonhole lower bound $\max_{S \subseteq \iota} \widehat{f}(S)^2 \ge 1 / |\mathcal{P}(\iota)|$
whenever $\mathbb{E}[f^2] = 1$. -/
theorem one_div_card_le_maxFourierWeight {f : Ω[ι] → ℝ}
    (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    1 / (Fintype.card (Finset ι) : ℝ) ≤ maxFourierWeight f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Finset ι) : ℝ) := by
    rw [Fintype.card_finset]; positivity
  have hsum : (1 : ℝ) ≤ (Fintype.card (Finset ι) : ℝ) * maxFourierWeight f := by
    calc (1 : ℝ) = ∑ S : Finset ι, fourierDist f S := (sum_fourierDist_eq_one hf).symm
      _ ≤ ∑ _S : Finset ι, maxFourierWeight f :=
          Finset.sum_le_sum fun S _ ↦ fourierDist_le_maxFourierWeight f S
      _ = (Fintype.card (Finset ι) : ℝ) * maxFourierWeight f := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (div_le_iff₀' hcard_pos).mpr hsum

/-- Strict positivity of `BooleanFunction.maxFourierWeight` whenever $\mathbb{E}[f^2] = 1$. -/
theorem maxFourierWeight_pos {f : Ω[ι] → ℝ} (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    0 < maxFourierWeight f :=
  lt_of_lt_of_le (by rw [Fintype.card_finset]; positivity) (one_div_card_le_maxFourierWeight hf)

/-- Upper bound $\max_{S \subseteq \iota} \widehat{f}(S)^2 \le 1$ whenever $\mathbb{E}[f^2] = 1$. -/
theorem maxFourierWeight_le_one {f : Ω[ι] → ℝ} (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    maxFourierWeight f ≤ 1 := by
  refine Finset.sup'_le _ _ fun S _ ↦ ?_
  have hle : fourierDist f S ≤ ∑ T : Finset ι, fourierDist f T :=
    Finset.single_le_sum (fun T _ ↦ fourierDist_nonneg f T) (Finset.mem_univ S)
  exact hle.trans_eq (sum_fourierDist_eq_one hf)

/-- Base-2 Fourier min-entropy $H_\infty(\widehat{f}^2) := -\log_2 \max_{S \subseteq \iota}
\widehat{f}(S)^2$ of $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
def fourierMinEntropy (f : Ω[ι] → ℝ) : ℝ :=
  - Real.logb 2 (maxFourierWeight f)

/-- Definitional unfolding of `BooleanFunction.fourierMinEntropy`. -/
lemma fourierMinEntropy_def (f : Ω[ι] → ℝ) :
    fourierMinEntropy f = - Real.logb 2 (maxFourierWeight f) :=
  rfl

@[simp] lemma fourierMinEntropy_zero : fourierMinEntropy (0 : Ω[ι] → ℝ) = 0 := by
  have h0 : maxFourierWeight (0 : Ω[ι] → ℝ) = 0 :=
    le_antisymm
      (by rw [maxFourierWeight_def]; exact Finset.sup'_le _ _ fun _ _ ↦ by simp)
      (maxFourierWeight_nonneg 0)
  simp [fourierMinEntropy_def, h0]

@[simp] lemma fourierMinEntropy_neg (f : Ω[ι] → ℝ) :
    fourierMinEntropy (fun x ↦ -f x) = fourierMinEntropy f := by
  simp [fourierMinEntropy_def]

/-- Bridge identifying `BooleanFunction.fourierMinEntropy` with
`InformationTheory.pmfMinEntropy / log 2` of `BooleanFunction.fourierPMF`. -/
theorem fourierMinEntropy_eq_pmfMinEntropy_div_log_two (f : Ω[ι] → ℝ)
    (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) :
    fourierMinEntropy f =
      (InformationTheory.pmfMinEntropy (fourierPMF f hf)).toReal / Real.log 2 := by
  have hM_pos : 0 < maxFourierWeight f := maxFourierWeight_pos hf
  have hM_le : maxFourierWeight f ≤ 1 := maxFourierWeight_le_one hf
  have hiSup : (⨆ S : Finset ι, fourierPMF f hf S) = ENNReal.ofReal (maxFourierWeight f) := by
    refine le_antisymm
      (iSup_le fun S ↦ ENNReal.ofReal_le_ofReal (fourierDist_le_maxFourierWeight f S)) ?_
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun S : Finset ι ↦ fourierCoeff f S ^ 2)
    rw [← maxFourierWeight_def] at hS₀
    rw [hS₀]
    exact le_iSup (fun S : Finset ι ↦ fourierPMF f hf S) S₀
  rw [InformationTheory.pmfMinEntropy_def, hiSup, ENNReal.log_ofReal_of_pos hM_pos,
    ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hM_pos.le hM_le)),
    fourierMinEntropy_def, Real.logb, neg_div]

/-- Nonnegativity of `BooleanFunction.fourierMinEntropy` whenever $\mathbb{E}[f^2] = 1$. -/
theorem fourierMinEntropy_nonneg_of_cubeExpect_sq_eq_one {f : Ω[ι] → ℝ}
    (hf : cubeExpect (fun x ↦ f x ^ 2) = 1) : 0 ≤ fourierMinEntropy f := by
  rw [fourierMinEntropy_eq_pmfMinEntropy_div_log_two f hf]
  exact div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Nonnegativity of `BooleanFunction.fourierMinEntropy` for Boolean-valued ($\pm 1$) functions. -/
theorem IsBoolValued.fourierMinEntropy_nonneg {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    0 ≤ fourierMinEntropy f :=
  fourierMinEntropy_nonneg_of_cubeExpect_sq_eq_one hf.cubeExpect_sq

/-- Min-entropy upper bound $H_\infty(\widehat{f}^2) \le H(\widehat{f}^2)$ for every
Boolean-valued ($\pm 1$) function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
theorem IsBoolValued.fourierMinEntropy_le_fourierShannonEntropy {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) :
    fourierMinEntropy f ≤ fourierShannonEntropy f := by
  let p := fourierPMF f hf.cubeExpect_sq
  have hanti := InformationTheory.pmfRenyiEntropy_anti p (le_top : (1 : ℝ≥0∞) ≤ ∞)
  dsimp only at hanti
  rw [InformationTheory.pmfRenyiEntropy_top, InformationTheory.pmfRenyiEntropy_one,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by norm_num : 2 ≤ 2) p,
    ← fourierShannonEntropy_eq_pmfEntropyBase f hf.cubeExpect_sq] at hanti
  simp only [Nat.cast_ofNat] at hanti
  have hle : (InformationTheory.pmfMinEntropy p).toReal ≤
      Real.log 2 * fourierShannonEntropy f := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hanti
    rwa [ENNReal.toReal_ofReal (mul_nonneg log_two_pos.le hf.fourierShannonEntropy_nonneg)]
      at hmono
  rw [fourierMinEntropy_eq_pmfMinEntropy_div_log_two f hf.cubeExpect_sq, div_le_iff₀ log_two_pos]
  linarith

/-- Every Walsh character $\chi_T$ has vanishing `BooleanFunction.fourierMinEntropy`. -/
@[simp] theorem fourierMinEntropy_walshChar (T : Finset ι) :
    fourierMinEntropy (walshChar T) = 0 := by
  have hbool : IsBoolValued (walshChar T) := isBoolValued_iff.mpr (walshChar_eq_one_or_neg_one T)
  exact le_antisymm
    (hbool.fourierMinEntropy_le_fourierShannonEntropy.trans_eq (fourierShannonEntropy_walshChar T))
    hbool.fourierMinEntropy_nonneg

/-- Every constant $\pm 1$ function has vanishing `BooleanFunction.fourierMinEntropy`. -/
theorem fourierMinEntropy_const (c : ℝ) (hc : c = 1 ∨ c = -1) :
    fourierMinEntropy (fun _ : Ω[ι] ↦ c) = 0 := by
  have hbool : IsBoolValued (fun _ : Ω[ι] ↦ c) := fun _ ↦ hc
  exact le_antisymm
    (hbool.fourierMinEntropy_le_fourierShannonEntropy.trans_eq (fourierShannonEntropy_const c hc))
    hbool.fourierMinEntropy_nonneg

end EntropyAndMinEntropy

/-! ### Coordinate-Reindexing Invariance -/

section EquivInvariance

/-- Coordinate-reindexing invariance of `BooleanFunction.IsBoolValued`. -/
theorem isBoolValued_comp_equiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    IsBoolValued (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) ↔ IsBoolValued f := by
  refine ⟨fun hf y ↦ ?_, fun hf x ↦ hf (x ∘ e.symm)⟩
  simpa [Function.comp_def] using hf (y ∘ e)

/-- Coordinate-reindexing law for Walsh–Fourier coefficients. -/
theorem fourierCoeff_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) (S : Finset ι₁) :
    fourierCoeff (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) S = fourierCoeff f (S.map e.toEmbedding) := by
  let eΩ : Ω[ι₁] ≃ Ω[ι₂] :=
    ⟨fun x ↦ x ∘ e.symm, fun y ↦ y ∘ e, fun x ↦ funext fun i ↦ by simp,
      fun y ↦ funext fun j ↦ by simp⟩
  have hwalsh : ∀ x : Ω[ι₁], walshChar S x = walshChar (S.map e.toEmbedding) (eΩ x) := by
    intro x
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [eΩ]
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, fourierCoeff_def, cubeInner_def,
    cubeExpect_def, Fintype.card_congr e]
  simp_rw [hwalsh]
  congr 1
  exact Fintype.sum_equiv eΩ
    (fun x ↦ f (x ∘ e.symm) * walshChar (S.map e.toEmbedding) (eΩ x))
    (fun y ↦ f y * walshChar (S.map e.toEmbedding) y) fun x ↦ rfl

/-- Coordinate-reindexing invariance of `BooleanFunction.fourierShannonEntropy`. -/
theorem fourierShannonEntropy_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    fourierShannonEntropy (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = fourierShannonEntropy f := by
  rw [fourierShannonEntropy_def, fourierShannonEntropy_def]
  congr 1
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun T _ ↦ ⟨T.map e.symm.toEmbedding, Finset.mem_univ _, by ext j; simp⟩)
    (fun S _ ↦ by rw [fourierCoeff_comp_equiv e f S])

/-- Coordinate-reindexing invariance of `BooleanFunction.maxFourierWeight`. -/
theorem maxFourierWeight_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    maxFourierWeight (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = maxFourierWeight f := by
  rw [maxFourierWeight_def, maxFourierWeight_def]
  refine le_antisymm (Finset.sup'_le _ _ fun S _ ↦ ?_) (Finset.sup'_le _ _ fun T _ ↦ ?_)
  · rw [fourierCoeff_comp_equiv e f S]
    exact Finset.le_sup' (fun T : Finset ι₂ ↦ fourierCoeff f T ^ 2)
      (Finset.mem_univ (S.map e.toEmbedding))
  · have hle := Finset.le_sup'
      (fun S : Finset ι₁ ↦ fourierCoeff (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) S ^ 2)
      (Finset.mem_univ (T.map e.symm.toEmbedding))
    have hmap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext j; simp
    rw [fourierCoeff_comp_equiv e f, hmap] at hle
    exact hle

/-- Coordinate-reindexing invariance of `BooleanFunction.fourierMinEntropy`. -/
theorem fourierMinEntropy_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    fourierMinEntropy (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = fourierMinEntropy f := by
  rw [fourierMinEntropy_def, fourierMinEntropy_def, maxFourierWeight_comp_equiv e f]

/-- Total influence of a constant function vanishes. -/
@[simp] theorem totalInf_const {ι : Type*} [Fintype ι] (c : ℝ) :
    totalInf (fun _ : Ω[ι] ↦ c) = 0 := by
  rw [totalInf_eq_sum_card_mul_fourierCoeff_sq]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hS : S.Nonempty
  · simp [fourierCoeff_const, hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Negating a function preserves its total influence. -/
@[simp] theorem totalInf_neg {ι : Type*} [Fintype ι] (f : Ω[ι] → ℝ) :
    totalInf (fun x ↦ -f x) = totalInf f := by
  simp_rw [totalInf_eq_sum_card_mul_fourierCoeff_sq, fourierCoeff_neg, neg_sq]

/-- Exact total influence of a Walsh character: $\mathbf{I}[\chi_S] = |S|$. -/
@[simp] theorem totalInf_walshChar {ι : Type*} [Fintype ι] (S : Finset ι) :
    totalInf (walshChar S) = (S.card : ℝ) := by
  classical
  rw [totalInf_eq_sum_card_mul_fourierCoeff_sq]
  simp_rw [fourierCoeff_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [Ne.symm hTS])
    (fun hm ↦ absurd (Finset.mem_univ S) hm)]
  simp

/-- Coordinate-reindexing invariance of total influence. -/
theorem totalInf_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) :
    totalInf (fun x : Ω[ι₁] ↦ f (x ∘ e.symm)) = totalInf f := by
  rw [totalInf_eq_sum_card_mul_fourierCoeff_sq, totalInf_eq_sum_card_mul_fourierCoeff_sq]
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun T _ ↦ ⟨T.map e.symm.toEmbedding, Finset.mem_univ _, by ext j; simp⟩)
    (fun S _ ↦ by rw [Finset.card_map, fourierCoeff_comp_equiv e f S])

end EquivInvariance

/-! ### Fourier Entropy–Influence and Min-Entropy–Influence Conjecture Predicates -/

section Conjectures

/-- Predicate asserting that $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ satisfies the
Fourier Entropy–Influence bound $H(\widehat{f}^2) \le C\,\mathbf{I}[f]$. -/
def HasFourierEntropyInfluenceBound {ι : Type*} [Fintype ι] (C : ℝ) (f : Ω[ι] → ℝ) : Prop :=
  fourierShannonEntropy f ≤ C * totalInf f

lemma hasFourierEntropyInfluenceBound_def {ι : Type*} [Fintype ι] (C : ℝ) (f : Ω[ι] → ℝ) :
    HasFourierEntropyInfluenceBound C f = (fourierShannonEntropy f ≤ C * totalInf f) :=
  rfl

@[simp, grind =] lemma hasFourierEntropyInfluenceBound_iff {ι : Type*} [Fintype ι]
    {C : ℝ} {f : Ω[ι] → ℝ} :
    HasFourierEntropyInfluenceBound C f ↔ fourierShannonEntropy f ≤ C * totalInf f :=
  Iff.rfl

/-- Predicate asserting that $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ satisfies the
Fourier Min-Entropy–Influence bound $H_\infty(\widehat{f}^2) \le C\,\mathbf{I}[f]$. -/
def HasFourierMinEntropyInfluenceBound {ι : Type*} [Fintype ι] (C : ℝ) (f : Ω[ι] → ℝ) : Prop :=
  fourierMinEntropy f ≤ C * totalInf f

lemma hasFourierMinEntropyInfluenceBound_def {ι : Type*} [Fintype ι] (C : ℝ) (f : Ω[ι] → ℝ) :
    HasFourierMinEntropyInfluenceBound C f = (fourierMinEntropy f ≤ C * totalInf f) :=
  rfl

@[simp, grind =] lemma hasFourierMinEntropyInfluenceBound_iff {ι : Type*} [Fintype ι]
    {C : ℝ} {f : Ω[ι] → ℝ} :
    HasFourierMinEntropyInfluenceBound C f ↔ fourierMinEntropy f ≤ C * totalInf f :=
  Iff.rfl

/-- Monotonicity of `BooleanFunction.HasFourierEntropyInfluenceBound` in the constant $C$. -/
theorem HasFourierEntropyInfluenceBound.mono {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ} {f : Ω[ι] → ℝ}
    (h : HasFourierEntropyInfluenceBound C₁ f) (hC : C₁ ≤ C₂) :
    HasFourierEntropyInfluenceBound C₂ f :=
  (hasFourierEntropyInfluenceBound_iff.mp h).trans
    (mul_le_mul_of_nonneg_right hC (totalInf_nonneg f))

/-- Monotonicity of `BooleanFunction.HasFourierMinEntropyInfluenceBound` in the constant $C$. -/
theorem HasFourierMinEntropyInfluenceBound.mono {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ}
    {f : Ω[ι] → ℝ} (h : HasFourierMinEntropyInfluenceBound C₁ f) (hC : C₁ ≤ C₂) :
    HasFourierMinEntropyInfluenceBound C₂ f :=
  (hasFourierMinEntropyInfluenceBound_iff.mp h).trans
    (mul_le_mul_of_nonneg_right hC (totalInf_nonneg f))

/-- For Boolean-valued ($\pm 1$) functions, the FEI bound implies the FMEI bound with the same
constant $C$. -/
theorem HasFourierEntropyInfluenceBound.to_minEntropy {ι : Type*} [Fintype ι] {C : ℝ}
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (h : HasFourierEntropyInfluenceBound C f) :
    HasFourierMinEntropyInfluenceBound C f :=
  hasFourierMinEntropyInfluenceBound_iff.mpr
    (hf.fourierMinEntropy_le_fourierShannonEntropy.trans (hasFourierEntropyInfluenceBound_iff.mp h))

/-- **Fourier Entropy–Influence (FEI) Conjecture** (Friedgut–Kalai, 1996): there exists a
universal constant $C > 0$ such that every Boolean-valued ($\pm 1$) function on any finite Boolean
hypercube satisfies $H(\widehat{f}^2) \le C\,\mathbf{I}[f]$. -/
def FourierEntropyInfluenceConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
    HasFourierEntropyInfluenceBound C f

lemma fourierEntropyInfluenceConjecture_def :
    FourierEntropyInfluenceConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
        HasFourierEntropyInfluenceBound C f) :=
  rfl

@[simp, grind =] lemma fourierEntropyInfluenceConjecture_iff :
    FourierEntropyInfluenceConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
        HasFourierEntropyInfluenceBound C f :=
  Iff.rfl

/-- **Fourier Min-Entropy–Influence (FMEI) Conjecture**: there exists a universal constant
$C > 0$ such that every Boolean-valued ($\pm 1$) function on any finite Boolean hypercube satisfies
$H_\infty(\widehat{f}^2) \le C\,\mathbf{I}[f]$. -/
def FourierMinEntropyInfluenceConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
    HasFourierMinEntropyInfluenceBound C f

lemma fourierMinEntropyInfluenceConjecture_def :
    FourierMinEntropyInfluenceConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
        HasFourierMinEntropyInfluenceBound C f) :=
  rfl

@[simp, grind =] lemma fourierMinEntropyInfluenceConjecture_iff :
    FourierMinEntropyInfluenceConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
        HasFourierMinEntropyInfluenceBound C f :=
  Iff.rfl

/-- The FEI conjecture implies the FMEI conjecture with the same universal constant. -/
theorem FourierEntropyInfluenceConjecture.to_minEntropy
    (h : FourierEntropyInfluenceConjecture) : FourierMinEntropyInfluenceConjecture := by
  obtain ⟨C, hC, hFEI⟩ := fourierEntropyInfluenceConjecture_iff.mp h
  exact fourierMinEntropyInfluenceConjecture_iff.mpr
    ⟨C, hC, fun n f hf ↦ (hFEI n f hf).to_minEntropy hf⟩

/-- Equivalence between `BooleanFunction.FourierEntropyInfluenceConjecture` over `Fin n → Bool`
and over all finite coordinate types `ι : Type u` (`[Fintype ι]`). -/
theorem fourierEntropyInfluenceConjecture_iff_forall_fintype.{u} :
    FourierEntropyInfluenceConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] (f : Ω[ι] → ℝ),
        IsBoolValued f → HasFourierEntropyInfluenceBound C f := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, hall⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hFEI⟩ := fourierEntropyInfluenceConjecture_iff.mp h
    refine ⟨C, hC, fun {ι} _ f hf ↦ ?_⟩
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let g : Ω[Fin (Fintype.card ι)] → ℝ := fun x ↦ f (x ∘ e.symm)
    have hg : IsBoolValued g := (isBoolValued_comp_equiv e f).mpr hf
    have hbound := hasFourierEntropyInfluenceBound_iff.mp (hFEI (Fintype.card ι) g hg)
    rw [fourierShannonEntropy_comp_equiv e f, totalInf_comp_equiv e f] at hbound
    exact hasFourierEntropyInfluenceBound_iff.mpr hbound
  · refine fourierEntropyInfluenceConjecture_iff.mpr ⟨C, hC, fun n f hf ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let g : Ω[ULift.{u} (Fin n)] → ℝ := fun x ↦ f (x ∘ e.symm)
    have hg : IsBoolValued g := (isBoolValued_comp_equiv e f).mpr hf
    have hbound := hasFourierEntropyInfluenceBound_iff.mp (hall g hg)
    rw [fourierShannonEntropy_comp_equiv e f, totalInf_comp_equiv e f] at hbound
    exact hasFourierEntropyInfluenceBound_iff.mpr hbound

/-- Equivalence between `BooleanFunction.FourierMinEntropyInfluenceConjecture` over
`Fin n → Bool` and over all finite coordinate types `ι : Type u` (`[Fintype ι]`). -/
theorem fourierMinEntropyInfluenceConjecture_iff_forall_fintype.{u} :
    FourierMinEntropyInfluenceConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] (f : Ω[ι] → ℝ),
        IsBoolValued f → HasFourierMinEntropyInfluenceBound C f := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, hall⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hFMEI⟩ := fourierMinEntropyInfluenceConjecture_iff.mp h
    refine ⟨C, hC, fun {ι} _ f hf ↦ ?_⟩
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let g : Ω[Fin (Fintype.card ι)] → ℝ := fun x ↦ f (x ∘ e.symm)
    have hg : IsBoolValued g := (isBoolValued_comp_equiv e f).mpr hf
    have hbound := hasFourierMinEntropyInfluenceBound_iff.mp (hFMEI (Fintype.card ι) g hg)
    rw [fourierMinEntropy_comp_equiv e f, totalInf_comp_equiv e f] at hbound
    exact hasFourierMinEntropyInfluenceBound_iff.mpr hbound
  · refine fourierMinEntropyInfluenceConjecture_iff.mpr ⟨C, hC, fun n f hf ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let g : Ω[ULift.{u} (Fin n)] → ℝ := fun x ↦ f (x ∘ e.symm)
    have hg : IsBoolValued g := (isBoolValued_comp_equiv e f).mpr hf
    have hbound := hasFourierMinEntropyInfluenceBound_iff.mp (hall g hg)
    rw [fourierMinEntropy_comp_equiv e f, totalInf_comp_equiv e f] at hbound
    exact hasFourierMinEntropyInfluenceBound_iff.mpr hbound

end Conjectures

/-! ### Unconditional FEI Theorems for Degree-$\le 1$ Functions and $J$-Juntas -/

section UnconditionalBounds

variable {ι : Type*} [Fintype ι]

/-- Every signed constant or signed dictator has vanishing
`BooleanFunction.fourierShannonEntropy`. -/
theorem fourierShannonEntropy_eq_zero_of_isSignedDictatorOrConst {f : Ω[ι] → ℝ}
    (hf : IsSignedDictatorOrConst f) : fourierShannonEntropy f = 0 := by
  rw [isSignedDictatorOrConst_iff] at hf
  rcases hf with rfl | rfl | ⟨i, rfl | rfl⟩
  · exact fourierShannonEntropy_const 1 (Or.inl rfl)
  · exact fourierShannonEntropy_const (-1) (Or.inr rfl)
  · simpa only [funext (walshChar_singleton i)] using
      fourierShannonEntropy_walshChar ({i} : Finset ι)
  · simpa only [fourierShannonEntropy_neg, funext (walshChar_singleton i)] using
      fourierShannonEntropy_walshChar ({i} : Finset ι)

/-- Unconditional FEI bound for degree-$\le 1$ Boolean-valued functions:
$H(\widehat{f}^2) \le \mathbf{I}[f]$. -/
theorem fourierShannonEntropy_le_totalInf_of_hasFourierDegreeLE_one {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hdeg : HasFourierDegreeLE 1 f) :
    HasFourierEntropyInfluenceBound 1 f := by
  rw [hasFourierEntropyInfluenceBound_iff, one_mul,
    fourierShannonEntropy_eq_zero_of_isSignedDictatorOrConst
      (isBoolValued_and_hasFourierDegreeLE_one_iff.mp ⟨hf, hdeg⟩)]
  exact totalInf_nonneg f

private lemma sum_negMulLog_div_log_two_le_logb_card {α : Type*} (s : Finset α)
    (hs : s.Nonempty) {p : α → ℝ} (hp : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1) :
    ∑ a ∈ s, Real.negMulLog (p a) / Real.log 2 ≤ Real.logb 2 (s.card : ℝ) := by
  classical
  let q : PMF s := PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp a.val a.property, Finset.sum_coe_sort s p,
      hsum, ENNReal.ofReal_one])
  have hle := InformationTheory.pmfRenyiEntropy_le_log_card 1 q
  rw [InformationTheory.pmfRenyiEntropy_one,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (by norm_num : 2 ≤ 2) q]
    at hle
  have hcard : Fintype.card s = s.card := Fintype.card_coe s
  have h1le : (1 : ℝ) ≤ Fintype.card s := by exact_mod_cast (hcard ▸ hs.card_pos)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg h1le)).mp hle
  rw [hcard] at hreal
  have hbase : InformationTheory.pmfEntropyBase 2 q =
      ∑ a ∈ s, Real.negMulLog (p a) / Real.log 2 := by
    rw [InformationTheory.pmfEntropyBase_def, ← Finset.sum_div]
    congr 1
    have hpt : ∀ a : s, Real.negMulLog (q a).toReal = Real.negMulLog (p a.val) := fun a ↦ by
      simp [q, ENNReal.toReal_ofReal (hp a.val a.property)]
    simp_rw [hpt, Finset.sum_coe_sort s (fun a ↦ Real.negMulLog (p a))]
  simp only [Nat.cast_ofNat] at hreal
  rw [hbase, ← le_div_iff₀' log_two_pos] at hreal
  rwa [Real.logb]

/-- Dimension-free junta entropy bound: every Boolean-valued $J$-junta satisfies
$H(\widehat{f}^2) \le |J|$. -/
theorem fourierShannonEntropy_le_card_of_dependsOnlyOn {J : Finset ι} {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hJ : DependsOnlyOn J f) :
    fourierShannonEntropy f ≤ (J.card : ℝ) := by
  classical
  have hcoeff0 : ∀ S : Finset ι, ¬ S ⊆ J → fourierCoeff f S = 0 :=
    dependsOnlyOn_iff_fourierCoeff_eq_zero.mp hJ
  have hsum_J : ∑ S ∈ J.powerset, fourierCoeff f S ^ 2 = 1 := by
    rw [← sum_fourierDist_eq_one hf.cubeExpect_sq]
    simp_rw [fourierDist_def]
    refine Finset.sum_subset (Finset.subset_univ J.powerset) fun S _ hnot ↦ ?_
    rw [Finset.mem_powerset] at hnot
    simp [hcoeff0 S hnot]
  have hEnt_J : fourierShannonEntropy f =
      ∑ S ∈ J.powerset, Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 := by
    have hpt : ∀ S : Finset ι,
        -(fourierCoeff f S ^ 2 * Real.logb 2 (fourierCoeff f S ^ 2)) =
          Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 := fun S ↦ by
      rw [Real.negMulLog_def, Real.logb]; ring
    rw [fourierShannonEntropy_def, ← Finset.sum_neg_distrib]
    simp_rw [hpt]
    refine (Finset.sum_subset (Finset.subset_univ J.powerset) fun S _ hnot ↦ ?_).symm
    rw [Finset.mem_powerset] at hnot
    simp [hcoeff0 S hnot]
  have hle := sum_negMulLog_div_log_two_le_logb_card J.powerset
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset J)⟩
    (fun S _ ↦ sq_nonneg _) hsum_J
  have hcard : ((J.powerset).card : ℝ) = (2 : ℝ) ^ J.card := by
    rw [Finset.card_powerset]; push_cast; rfl
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hle
  rwa [hEnt_J]

private lemma cubeExpect_eq_sum_pi {α : Type*} [Fintype α] [DecidableEq α] (g : Ω[α] → ℝ) :
    cubeExpect g = (@Finset.univ Ω[α] Pi.instFintype).sum g / (2 : ℝ) ^ Fintype.card α := by
  rw [cubeExpect_def]
  congr 2
  ext x
  simp [@Finset.mem_univ _ Pi.instFintype]

private lemma two_div_two_pow_le_cubeVar_of_dependsOnlyOn {J : Finset ι} {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hJ : DependsOnlyOn J f) (hv : 0 < cubeVar f) :
    2 / (2 : ℝ) ^ J.card ≤ cubeVar f := by
  classical
  let e : Ω[ι] ≃ Ω[J] × Ω[{i : ι // i ∉ J}] :=
    { toFun := fun x ↦ (fun j ↦ x j.val, fun j ↦ x j.val)
      invFun := fun p i ↦ if hi : i ∈ J then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun x ↦ funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi]
      right_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp [j.property])
        (funext fun j ↦ by simp [j.property]) }
  let g : Ω[J] → ℝ := fun y ↦ f (fun i ↦ if hi : i ∈ J then y ⟨i, hi⟩ else false)
  have hg_bool : IsBoolValued g := fun y ↦ hf _
  have hfg : ∀ x : Ω[ι], f x = g (e x).1 := fun x ↦ hJ fun i hi ↦ by simp [e, hi]
  have hcard_split : Fintype.card J + Fintype.card {i : ι // i ∉ J} = Fintype.card ι := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl (fun i : ι ↦ i ∈ J))
  have hcard_J : Fintype.card J = J.card := Fintype.card_coe J
  have hE_eq : cubeExpect f = cubeExpect g := by
    rw [cubeExpect_eq_sum_pi f, cubeExpect_eq_sum_pi g,
      Fintype.sum_equiv e f (fun p : Ω[J] × Ω[{i : ι // i ∉ J}] ↦ g p.1) hfg,
      Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    rw [← hcard_split, hcard_J, pow_add]
    have hne : (2 : ℝ) ^ Fintype.card {i : ι // i ∉ J} ≠ 0 := by positivity
    field_simp [hne]
  set m : ℕ := (Finset.univ.filter (fun y : Ω[J] ↦ g y = -1)).card
  have hm_le : m ≤ Fintype.card Ω[J] := Finset.card_filter_le _ _
  have hcard_cube : Fintype.card Ω[J] = 2 ^ J.card := by
    rw [Fintype.card_fun, Fintype.card_bool, hcard_J]
  let N : ℝ := (2 : ℝ) ^ J.card
  have hN_pos : 0 < N := by positivity
  have hE_val : cubeExpect f = 1 - 2 * (m : ℝ) / N := by
    have hpt : ∀ y : Ω[J], g y = 1 - if g y = -1 then (2 : ℝ) else 0 := fun y ↦ by
      rcases isBoolValued_iff.mp hg_bool y with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [hE_eq, cubeExpect_eq_sum_pi g]
    rw [Finset.sum_congr rfl fun y _ ↦ hpt y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, hcard_cube, nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, hcard_J]
    push_cast
    field_simp [hN_pos.ne']
    ring
  have hv_val : cubeVar f = 4 * (m : ℝ) * (N - (m : ℝ)) / N ^ 2 := by
    rw [hf.cubeVar_eq, hE_val]; field_simp [hN_pos.ne']; ring
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
    rw [hm0] at hv_val; norm_num at hv_val; linarith
  have hm_neN : m ≠ 2 ^ J.card := fun hmN ↦ by
    have hmN' : (m : ℝ) = N := by dsimp [N]; exact_mod_cast hmN
    rw [hmN', sub_self, mul_zero, zero_div] at hv_val; linarith
  have hm_lt : m < 2 ^ J.card := lt_of_le_of_ne (hcard_cube ▸ hm_le) hm_neN
  have hJ_pos : 1 ≤ J.card := by
    by_contra! hJ0
    have hJc : J.card = 0 := Nat.lt_one_iff.mp hJ0
    rw [hJc, pow_zero] at hm_lt; omega
  have hN_ge2 : 2 ≤ N := by
    dsimp [N]
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < 2) hJ_pos : 2 ^ 1 ≤ 2 ^ J.card)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm_ne0
  have hm_le_sub : (m : ℝ) ≤ N - 1 := by
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (hm_lt : m + 1 ≤ 2 ^ J.card)
    push_cast at h2; linarith
  have hprod : N - 1 ≤ (m : ℝ) * (N - (m : ℝ)) := by
    have hmul : 0 ≤ ((m : ℝ) - 1) * (N - 1 - (m : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hm_ge1) (sub_nonneg.mpr hm_le_sub)
    linarith only [hmul]
  have h4 : 2 * N ≤ 4 * (m : ℝ) * (N - (m : ℝ)) := by linarith only [hprod, hN_ge2]
  change 2 / N ≤ cubeVar f
  rw [hv_val, div_le_div_iff₀ hN_pos (sq_pos_of_pos hN_pos)]
  calc
    2 * N ^ 2 = (2 * N) * N := by ring
    _ ≤ 4 * (m : ℝ) * (N - (m : ℝ)) * N := mul_le_mul_of_nonneg_right h4 hN_pos.le

/-- Unconditional FEI bound for arbitrary $J$-juntas: every Boolean-valued function $f$ depending
only on coordinates in $J$ satisfies $H(\widehat{f}^2) \le (2\,|J| + 1)\,\mathbf{I}[f]$. -/
theorem fourierShannonEntropy_le_mul_totalInf_of_dependsOnlyOn {J : Finset ι} {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hJ : DependsOnlyOn J f) :
    HasFourierEntropyInfluenceBound (2 * (J.card : ℝ) + 1) f := by
  classical
  rw [hasFourierEntropyInfluenceBound_iff]
  have hcoeff0 : ∀ S : Finset ι, ¬ S ⊆ J → fourierCoeff f S = 0 :=
    dependsOnlyOn_iff_fourierCoeff_eq_zero.mp hJ
  have hsum_full := sum_fourierDist_eq_one hf.cubeExpect_sq
  simp_rw [fourierDist_def] at hsum_full
  set v : ℝ := cubeVar f
  have hv_nn : 0 ≤ v := cubeVar_nonneg f
  have hv_le1 : v ≤ 1 := hf.cubeVar_le_one
  have hv_eq_empty : fourierCoeff f ∅ ^ 2 = 1 - v := by
    dsimp [v]; rw [fourierCoeff_empty, hf.cubeVar_eq]; ring
  have hv_eq_sum : ∑ S ∈ J.powerset.erase ∅, fourierCoeff f S ^ 2 = v := by
    have hpow : ∑ S ∈ J.powerset, fourierCoeff f S ^ 2 = 1 := by
      rw [← hsum_full]
      refine Finset.sum_subset (Finset.subset_univ J.powerset) fun S _ hnot ↦ ?_
      rw [Finset.mem_powerset] at hnot
      simp [hcoeff0 S hnot]
    have hsplit := Finset.add_sum_erase J.powerset (fun S ↦ fourierCoeff f S ^ 2)
      (Finset.mem_powerset.mpr (Finset.empty_subset J))
    rw [hpow, hv_eq_empty] at hsplit; linarith
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hcoeff_empty : fourierCoeff f ∅ ^ 2 = 1 := by linarith [hv_eq_empty, hv0]
    rw [fourierShannonEntropy_eq_zero_of_fourierCoeff_sq_eq_one hf.cubeExpect_sq hcoeff_empty]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J.card]) (totalInf_nonneg f)
  · have hJ_ne : J.Nonempty := by
      by_contra! hJe
      rw [hJe, Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty] at hv_eq_sum
      linarith
    have hpow_ne : (J.powerset.erase ∅).Nonempty :=
      ⟨J, Finset.mem_erase.mpr ⟨hJ_ne.ne_empty, Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩
    have hv_lower : 2 / (2 : ℝ) ^ J.card ≤ v :=
      two_div_two_pow_le_cubeVar_of_dependsOnlyOn hf hJ hv_pos
    have hEnt_split : fourierShannonEntropy f = Real.negMulLog (1 - v) / Real.log 2 +
        ∑ S ∈ J.powerset.erase ∅, Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 := by
      have hEnt_J : fourierShannonEntropy f =
          ∑ S ∈ J.powerset, Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 := by
        have hpt : ∀ S : Finset ι,
            -(fourierCoeff f S ^ 2 * Real.logb 2 (fourierCoeff f S ^ 2)) =
              Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 := fun S ↦ by
          rw [Real.negMulLog_def, Real.logb]; ring
        rw [fourierShannonEntropy_def, ← Finset.sum_neg_distrib]
        simp_rw [hpt]
        refine (Finset.sum_subset (Finset.subset_univ J.powerset) fun S _ hnot ↦ ?_).symm
        rw [Finset.mem_powerset] at hnot
        simp [hcoeff0 S hnot]
      rw [hEnt_J, ← Finset.add_sum_erase J.powerset
        (fun S ↦ Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2)
        (Finset.mem_powerset.mpr (Finset.empty_subset J)), hv_eq_empty]
    have hterm1 : Real.negMulLog (1 - v) / Real.log 2 ≤ v / Real.log 2 :=
      div_le_div_of_nonneg_right
        ((Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hv_le1)).trans_eq (by ring))
        log_two_pos.le
    let q : Finset ι → ℝ := fun S ↦ fourierCoeff f S ^ 2 / v
    have hq_nn : ∀ S ∈ J.powerset.erase ∅, 0 ≤ q S := fun S _ ↦ by positivity
    have hq_sum : ∑ S ∈ J.powerset.erase ∅, q S = 1 := by
      simp_rw [q, ← Finset.sum_div, hv_eq_sum, div_self hv_pos.ne']
    have hterm2_eq : ∑ S ∈ J.powerset.erase ∅, Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 =
        Real.negMulLog v / Real.log 2 +
          v * ∑ S ∈ J.powerset.erase ∅, Real.negMulLog (q S) / Real.log 2 := by
      have hpt : ∀ S : Finset ι, Real.negMulLog (fourierCoeff f S ^ 2) / Real.log 2 =
          q S * (Real.negMulLog v / Real.log 2) + v * (Real.negMulLog (q S) / Real.log 2) := by
        intro S; have hmul := Real.negMulLog_mul v (q S)
        rw [mul_div_cancel₀ _ hv_pos.ne'] at hmul; rw [hmul]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq_sum, one_mul]
    have hq_jensen :
        ∑ S ∈ J.powerset.erase ∅, Real.negMulLog (q S) / Real.log 2 ≤ (J.card : ℝ) := by
      have hj := sum_negMulLog_div_log_two_le_logb_card (J.powerset.erase ∅) hpow_ne hq_nn hq_sum
      have hcard_le : ((J.powerset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ J.card := by
        have h1 : (J.powerset.erase ∅).card ≤ J.powerset.card :=
          Finset.card_le_card (Finset.erase_subset _ _)
        rw [Finset.card_powerset] at h1; exact_mod_cast h1
      have hcard_pos : (0 : ℝ) < ((J.powerset.erase ∅).card : ℝ) :=
        Nat.cast_pos.mpr hpow_ne.card_pos
      exact hj.trans ((Real.logb_le_logb_of_le one_lt_two hcard_pos hcard_le).trans_eq
        (by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]))
    have hlogv_le : Real.negMulLog v / Real.log 2 ≤ v * ((J.card : ℝ) - 1) := by
      have hinv : v⁻¹ ≤ (2 : ℝ) ^ J.card / 2 := by
        rw [← one_div, div_le_div_iff₀ hv_pos (by norm_num)]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ J.card)).mp hv_lower
        linarith only [hmul]
      have hlog_inv : -Real.log v ≤ ((J.card : ℝ) - 1) * Real.log 2 := by
        rw [← Real.log_inv]
        have h2pow : (2 : ℝ) ^ J.card / 2 = (2 : ℝ) ^ ((J.card : ℝ) - 1) := by
          rw [← Real.rpow_natCast (2 : ℝ) J.card, Real.rpow_sub two_pos, Real.rpow_one]
        have hle := Real.log_le_log (inv_pos.mpr hv_pos) (hinv.trans_eq h2pow)
        rwa [Real.log_rpow two_pos] at hle
      rw [Real.negMulLog_def, div_le_iff₀ log_two_pos]
      calc -v * Real.log v = v * (-Real.log v) := by ring
        _ ≤ v * (((J.card : ℝ) - 1) * Real.log 2) := mul_le_mul_of_nonneg_left hlog_inv hv_nn
        _ = v * ((J.card : ℝ) - 1) * Real.log 2 := by ring
    have hv_div_le : v / Real.log 2 ≤ 2 * v := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right one_div_log_two_lt_two.le hv_nn
    have hEnt_le_v : fourierShannonEntropy f ≤ (2 * (J.card : ℝ) + 1) * v := by
      have hmul := mul_le_mul_of_nonneg_left hq_jensen hv_nn
      rw [hEnt_split, hterm2_eq]
      linarith only [hterm1, hv_div_le, hlogv_le, hmul]
    exact hEnt_le_v.trans
      (mul_le_mul_of_nonneg_left (cubeVar_le_totalInf f)
        (by linarith only [Nat.cast_nonneg (α := ℝ) J.card]))

end UnconditionalBounds

/-! ### Sharpness and Concrete Witnesses -/

section Witnesses

/-- Every Walsh character $\chi_T$ satisfies `BooleanFunction.HasFourierEntropyInfluenceBound`
for every $C \ge 0$. -/
theorem hasFourierEntropyInfluenceBound_walshChar {ι : Type*} [Fintype ι] (T : Finset ι)
    {C : ℝ} (hC : 0 ≤ C) :
    HasFourierEntropyInfluenceBound C (walshChar T) := by
  rw [hasFourierEntropyInfluenceBound_iff, fourierShannonEntropy_walshChar, totalInf_walshChar]
  exact mul_nonneg hC (Nat.cast_nonneg _)

/-- Every Walsh character $\chi_T$ satisfies `BooleanFunction.HasFourierMinEntropyInfluenceBound`
for every $C \ge 0$. -/
theorem hasFourierMinEntropyInfluenceBound_walshChar {ι : Type*} [Fintype ι] (T : Finset ι)
    {C : ℝ} (hC : 0 ≤ C) :
    HasFourierMinEntropyInfluenceBound C (walshChar T) :=
  (hasFourierEntropyInfluenceBound_walshChar T hC).to_minEntropy
    (isBoolValued_iff.mpr (walshChar_eq_one_or_neg_one T))

/-- Two-variable Boolean conjunction $\mathrm{AND}_2 : (\mathrm{Fin}\,2 \to \mathrm{Bool}) \to
\{-1, +1\}$, equal to $-1$ when both coordinates are `true` and $+1$ otherwise. -/
def andTwo (x : Ω[Fin 2]) : ℝ :=
  if x 0 && x 1 then -1 else 1

/-- Definitional unfolding of `BooleanFunction.andTwo`. -/
lemma andTwo_def (x : Ω[Fin 2]) : andTwo x = if x 0 && x 1 then -1 else 1 :=
  rfl

/-- `BooleanFunction.andTwo` takes values in $\{1, -1\}$. -/
theorem isBoolValued_andTwo : IsBoolValued andTwo := fun x ↦ by
  rw [andTwo_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma fourierCoeff_eq_sub_indicator_allTrue {n : ℕ} {f : Ω[Fin n] → ℝ}
    (hf : ∀ x : Ω[Fin n], f x = if x = (fun _ ↦ true) then -1 else 1) (S : Finset (Fin n)) :
    fourierCoeff f S = (if S.Nonempty then 0 else 1) -
      2 * walshChar S (fun _ ↦ true) / (2 : ℝ) ^ n := by
  classical
  have hsub : f = fun x ↦ 1 - (if x = (fun _ ↦ true) then (2 : ℝ) else 0) :=
    funext fun x ↦ by
      rw [hf x]
      by_cases hx : x = (fun _ ↦ true) <;> simp [hx]; norm_num
  have hind : fourierCoeff (fun x : Ω[Fin n] ↦ if x = (fun _ ↦ true) then (2 : ℝ) else 0) S =
      2 * walshChar S (fun _ ↦ true) / (2 : ℝ) ^ n := by
    rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, Fintype.card_fin]
    have hpt : ∀ x : Ω[Fin n],
        (if x = (fun _ ↦ true) then (2 : ℝ) else 0) * walshChar S x =
          if x = (fun _ ↦ true) then 2 * walshChar S (fun _ ↦ true) else 0 := fun x ↦ by
      split_ifs with h <;> simp [h]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsub, fourierCoeff_sub, fourierCoeff_const 1 S, hind]

/-- Every Walsh–Fourier coefficient of `BooleanFunction.andTwo` has square $1 / 4$. -/
theorem fourierCoeff_andTwo_sq (S : Finset (Fin 2)) :
    fourierCoeff andTwo S ^ 2 = 1 / 4 := by
  have hf : ∀ x : Ω[Fin 2], andTwo x = if x = (fun _ ↦ true) then -1 else 1 := fun x ↦ by
    rw [andTwo_def]
    by_cases hx : x = (fun _ ↦ true)
    · simp [hx]
    · have hnot : ¬ (x 0 && x 1) = true := fun h ↦ hx (by
        ext i; fin_cases i <;> simp_all)
      simp [hx, hnot]
  rw [fourierCoeff_eq_sub_indicator_allTrue hf S]
  have hwsq : walshChar S (fun _ : Fin 2 ↦ true) ^ 2 = 1 :=
    sq_eq_one_iff.mpr (walshChar_eq_one_or_neg_one S _)
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte, zero_sub, neg_sq]
    rw [div_pow, mul_pow, hwsq]
    norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.not_nonempty_empty, ↓reduceIte, walshChar_empty, mul_one]
    norm_num

/-- Exact Fourier Shannon entropy of `BooleanFunction.andTwo`:
$H(\widehat{\mathrm{AND}_2}^2) = 2$. -/
theorem fourierShannonEntropy_andTwo : fourierShannonEntropy andTwo = 2 := by
  have hlog : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [one_div, Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    ring
  rw [fourierShannonEntropy_def]
  simp_rw [fourierCoeff_andTwo_sq, hlog, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Exact Fourier min-entropy of `BooleanFunction.andTwo`:
$H_\infty(\widehat{\mathrm{AND}_2}^2) = 2$. -/
theorem fourierMinEntropy_andTwo : fourierMinEntropy andTwo = 2 := by
  rw [fourierMinEntropy_def, maxFourierWeight_def]
  simp_rw [fourierCoeff_andTwo_sq, Finset.sup'_const]
  rw [one_div, Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  ring

/-- Exact total influence of `BooleanFunction.andTwo`: $\mathbf{I}[\mathrm{AND}_2] = 1$. -/
theorem totalInf_andTwo : totalInf andTwo = 1 := by
  rw [totalInf_eq_sum_card_mul_fourierCoeff_sq]
  simp_rw [fourierCoeff_andTwo_sq, ← Finset.sum_mul]
  have hsum : ∑ S : Finset (Fin 2), (S.card : ℝ) = 4 := by
    have hpow : ∑ k ∈ Finset.range 3, (k : ℝ) * (Nat.choose 2 k : ℝ) = 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun S : Finset (Fin 2) ↦ fun _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using S.card_le_univ)))]
    have hpart : ∀ k ∈ Finset.range 3,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ S.card = k), (S.card : ℝ)) =
          (k : ℝ) * (Nat.choose 2 k : ℝ) := fun k _ ↦ by
      rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
        Finset.sum_const, Finset.univ_filter_card_eq, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hpart, hpow]
  rw [hsum]; norm_num

/-- **Sharpness of $C \ge 2$ for FEI**: no constant $C < 2$ satisfies
`BooleanFunction.HasFourierEntropyInfluenceBound C f` across all Boolean-valued functions. -/
theorem not_forall_hasFourierEntropyInfluenceBound_of_lt_two {C : ℝ} (hC : C < 2) :
    ¬ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
      HasFourierEntropyInfluenceBound C f := by
  intro hall
  have h := hasFourierEntropyInfluenceBound_iff.mp (hall 2 andTwo isBoolValued_andTwo)
  rw [fourierShannonEntropy_andTwo, totalInf_andTwo, mul_one] at h
  linarith

/-- **Sharpness of $C \ge 2$ for FMEI**: no constant $C < 2$ satisfies
`BooleanFunction.HasFourierMinEntropyInfluenceBound C f` across all Boolean-valued functions. -/
theorem not_forall_hasFourierMinEntropyInfluenceBound_of_lt_two {C : ℝ} (hC : C < 2) :
    ¬ ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsBoolValued f →
      HasFourierMinEntropyInfluenceBound C f := by
  intro hall
  have h := hasFourierMinEntropyInfluenceBound_iff.mp (hall 2 andTwo isBoolValued_andTwo)
  rw [fourierMinEntropy_andTwo, totalInf_andTwo, mul_one] at h
  linarith

/-- Three-variable Boolean conjunction $\mathrm{AND}_3 : (\mathrm{Fin}\,3 \to \mathrm{Bool}) \to
\{-1, +1\}$, equal to $-1$ when all three coordinates are `true` and $+1$ otherwise. -/
def andThree (x : Ω[Fin 3]) : ℝ :=
  if x 0 && x 1 && x 2 then -1 else 1

/-- Definitional unfolding of `BooleanFunction.andThree`. -/
lemma andThree_def (x : Ω[Fin 3]) : andThree x = if x 0 && x 1 && x 2 then -1 else 1 :=
  rfl

/-- `BooleanFunction.andThree` takes values in $\{1, -1\}$. -/
theorem isBoolValued_andThree : IsBoolValued andThree := fun x ↦ by
  rw [andThree_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Exact squared Walsh–Fourier coefficients of `BooleanFunction.andThree`: $9 / 16$ at $\emptyset$
and $1 / 16$ at every nonempty subset of $\mathrm{Fin}\,3$. -/
theorem fourierCoeff_andThree_sq (S : Finset (Fin 3)) :
    fourierCoeff andThree S ^ 2 = if S = ∅ then 9 / 16 else 1 / 16 := by
  have hf : ∀ x : Ω[Fin 3], andThree x = if x = (fun _ ↦ true) then -1 else 1 := fun x ↦ by
    rw [andThree_def]
    by_cases hx : x = (fun _ ↦ true)
    · simp [hx]
    · have hnot : ¬ (x 0 && x 1 && x 2) = true := fun h ↦ hx (by
        ext i; fin_cases i <;> simp_all)
      simp [hx, hnot]
  rw [fourierCoeff_eq_sub_indicator_allTrue hf S]
  have hwsq : walshChar S (fun _ : Fin 3 ↦ true) ^ 2 = 1 :=
    sq_eq_one_iff.mpr (walshChar_eq_one_or_neg_one S _)
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.not_nonempty_empty, ↓reduceIte, walshChar_empty, mul_one]
    norm_num
  · have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
    simp only [hne, ↓reduceIte, hS, zero_sub, neg_sq]
    rw [div_pow, mul_pow, hwsq]
    norm_num

/-- Exact Fourier min-entropy of `BooleanFunction.andThree`:
$H_\infty(\widehat{\mathrm{AND}_3}^2) = 4 - 2\log_2 3$. -/
theorem fourierMinEntropy_andThree :
    fourierMinEntropy andThree = 4 - 2 * Real.logb 2 3 := by
  rw [fourierMinEntropy_def, maxFourierWeight_def]
  have hsup : Finset.sup' (Finset.univ : Finset (Finset (Fin 3))) Finset.univ_nonempty
      (fun S ↦ fourierCoeff andThree S ^ 2) = 9 / 16 := by
    refine le_antisymm (Finset.sup'_le _ _ fun S _ ↦ ?_) ?_
    · rw [fourierCoeff_andThree_sq]; split_ifs <;> norm_num
    · have hle := Finset.le_sup' (fun S : Finset (Fin 3) ↦ fourierCoeff andThree S ^ 2)
        (Finset.mem_univ (∅ : Finset (Fin 3)))
      rw [fourierCoeff_andThree_sq] at hle
      simp only [ite_true] at hle
      exact hle
  rw [hsup, Real.logb_div (by norm_num) (by norm_num),
    show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  ring

/-- Exact Fourier Shannon entropy of `BooleanFunction.andThree`:
$H(\widehat{\mathrm{AND}_3}^2) = 4 - \frac{9}{8}\log_2 3$. -/
theorem fourierShannonEntropy_andThree :
    fourierShannonEntropy andThree = 4 - (9 / 8) * Real.logb 2 3 := by
  classical
  rw [fourierShannonEntropy_def, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ (∅ : Finset (Fin 3)))]
  have h0 : fourierCoeff andThree ∅ ^ 2 * Real.logb 2 (fourierCoeff andThree ∅ ^ 2) =
      (9 / 8) * Real.logb 2 3 - 9 / 4 := by
    rw [fourierCoeff_andThree_sq]
    simp only [ite_true]
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    ring
  have hrest : ∑ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase ∅,
      fourierCoeff andThree S ^ 2 * Real.logb 2 (fourierCoeff andThree S ^ 2) = -7 / 4 := by
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase ∅,
        fourierCoeff andThree S ^ 2 * Real.logb 2 (fourierCoeff andThree S ^ 2) = -1 / 4 :=
      fun S hS ↦ by
        rw [fourierCoeff_andThree_sq]
        simp only [(Finset.mem_erase.mp hS).1, ↓reduceIte]
        rw [one_div, Real.logb_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (∅ : Finset (Fin 3))), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [h0, hrest]
  ring

/-- Strict separation witness between Fourier min-entropy and Fourier Shannon entropy on
`Fin 3 → Bool`: $H_\infty(\widehat{\mathrm{AND}_3}^2) < H(\widehat{\mathrm{AND}_3}^2)$. -/
theorem exists_isBoolValued_fourierMinEntropy_lt_fourierShannonEntropy :
    ∃ f : Ω[Fin 3] → ℝ, IsBoolValued f ∧ fourierMinEntropy f < fourierShannonEntropy f := by
  refine ⟨andThree, isBoolValued_andThree, ?_⟩
  rw [fourierMinEntropy_andThree, fourierShannonEntropy_andThree]
  have hlog3 : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  linarith

end Witnesses

end BooleanFunction
