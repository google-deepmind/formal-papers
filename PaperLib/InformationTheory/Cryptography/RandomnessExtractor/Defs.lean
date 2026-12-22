module

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.BitVec
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Min-Entropy, Weak Sources, and Strong Seeded Randomness Extractors

Foundational definitions and basic properties for discrete randomness extraction on finite
alphabets, proved under standard Lean axioms: maximum point mass `pmfMaxProb`, base-2 min-entropy
`pmfMinEntropyBits` (in bits), `IsMinEntropySource`, the joint output-seed distribution
`extractorJointPMF`, `IsStrongSeededExtractor` with monotonicity, equivalence transport, and
distinguishing-advantage bounds, a measure-space bridge `rvPMF` / `minEntropyBits` /
`IsRVMinEntropySource` via `ProbabilityTheory.IndepFun`, and canonical equivalences for
`BitVec n` and `GaloisField 2 n`.

## Main declarations

- `PaperLib.InformationTheory.pmfMaxProb`, `PaperLib.InformationTheory.pmfMaxProb_def`,
  `PaperLib.InformationTheory.le_pmfMaxProb`, `PaperLib.InformationTheory.exists_pmfMaxProb_eq`,
  `PaperLib.InformationTheory.pmfMaxProb_pos`, `PaperLib.InformationTheory.pmfMaxProb_le_one`,
  `PaperLib.InformationTheory.inv_card_le_pmfMaxProb`,
  `PaperLib.InformationTheory.pmfMaxProb_pure`,
  `PaperLib.InformationTheory.pmfMaxProb_uniformFintype`.
- `PaperLib.InformationTheory.pmfMinEntropyBits`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_def`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_nonneg`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_le_logb_card`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_pure`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_uniformFintype`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_eq_zero_iff`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_map_le`,
  `PaperLib.InformationTheory.pmfMinEntropyBits_map_equiv`,
  `PaperLib.InformationTheory.pmfMinEntropy_eq_ofReal_log_mul_pmfMinEntropyBits`.
- `PaperLib.InformationTheory.IsMinEntropySource`,
  `PaperLib.InformationTheory.isMinEntropySource_def`,
  `PaperLib.InformationTheory.isMinEntropySource_iff`,
  `PaperLib.InformationTheory.isMinEntropySource_iff_pmfMaxProb_le`,
  `PaperLib.InformationTheory.isMinEntropySource_iff_forall_le`,
  `PaperLib.InformationTheory.IsMinEntropySource.mono`,
  `PaperLib.InformationTheory.isMinEntropySource_zero`,
  `PaperLib.InformationTheory.isMinEntropySource_uniformFintype`.
- `PaperLib.InformationTheory.extractorJointPMF`,
  `PaperLib.InformationTheory.extractorJointPMF_def`,
  `PaperLib.InformationTheory.extractorJointPMF_apply`.
- `PaperLib.InformationTheory.IsStrongSeededExtractor`,
  `PaperLib.InformationTheory.isStrongSeededExtractor_def`,
  `PaperLib.InformationTheory.isStrongSeededExtractor_iff`,
  `PaperLib.InformationTheory.IsStrongSeededExtractor.mono`,
  `PaperLib.InformationTheory.IsStrongSeededExtractor.comp_seed_equiv`,
  `PaperLib.InformationTheory.IsStrongSeededExtractor.comp_input_equiv`,
  `PaperLib.InformationTheory.IsStrongSeededExtractor.comp_output_equiv`,
  `PaperLib.InformationTheory.IsStrongSeededExtractor.distinguishing_advantage_le`.
- `PaperLib.InformationTheory.rvPMF`, `PaperLib.InformationTheory.rvPMF_def`,
  `PaperLib.InformationTheory.rvPMF_apply`, `PaperLib.InformationTheory.minEntropyBits`,
  `PaperLib.InformationTheory.minEntropyBits_def`,
  `PaperLib.InformationTheory.IsRVMinEntropySource`,
  `PaperLib.InformationTheory.isRVMinEntropySource_def`,
  `PaperLib.InformationTheory.isRVMinEntropySource_iff`,
  `PaperLib.InformationTheory.IsStrongSeededExtractor.indepFun_statisticalDistance_le`.
- `PaperLib.InformationTheory.bitVecEquivFunBool`,
  `PaperLib.InformationTheory.galoisFieldTwoEquivFunBool`,
  `PaperLib.InformationTheory.card_galoisField_two`.

## References

* Hayder Tirmazi, *Random Number Generation from Pulsars*, arXiv:2502.18430 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace PaperLib.InformationTheory

/-! ### Maximum point mass and base-2 min-entropy -/

section MaxProb

variable {U : Type*} [Fintype U] [Nonempty U]

/-- Maximum point mass $\max_{u \in U} p(u)$ of a probability mass function `p` on a finite
nonempty type `U`. -/
def pmfMaxProb (p : PMF U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u ↦ (p u).toReal

/-- Definitional unfolding of `pmfMaxProb`. -/
lemma pmfMaxProb_def (p : PMF U) :
    pmfMaxProb p = Finset.univ.sup' Finset.univ_nonempty fun u ↦ (p u).toReal := by rfl

/-- Every point mass `(p u).toReal` is at most `pmfMaxProb p`. -/
theorem le_pmfMaxProb (p : PMF U) (u : U) : (p u).toReal ≤ pmfMaxProb p :=
  Finset.le_sup' (fun x ↦ (p x).toReal) (Finset.mem_univ u)

/-- There exists an element `u : U` attaining `pmfMaxProb p = (p u).toReal`. -/
theorem exists_pmfMaxProb_eq (p : PMF U) : ∃ u : U, pmfMaxProb p = (p u).toReal := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun x ↦ (p x).toReal
  exact ⟨u, hu⟩

/-- The maximum point mass `pmfMaxProb p` is strictly positive. -/
theorem pmfMaxProb_pos (p : PMF U) : 0 < pmfMaxProb p := by
  obtain ⟨u, hu⟩ := p.support_nonempty
  exact (ENNReal.toReal_pos ((p.mem_support_iff u).mp hu) (p.apply_ne_top u)).trans_le
    (le_pmfMaxProb p u)

/-- The maximum point mass `pmfMaxProb p` is at most `1`. -/
theorem pmfMaxProb_le_one (p : PMF U) : pmfMaxProb p ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one u)

/-- By pigeonhole, `pmfMaxProb p` is at least `(Fintype.card U : ℝ)⁻¹`. -/
theorem inv_card_le_pmfMaxProb (p : PMF U) : (Fintype.card U : ℝ)⁻¹ ≤ pmfMaxProb p := by
  have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (1 : ℝ) ≤ (Fintype.card U : ℝ) * pmfMaxProb p := by
    calc
      (1 : ℝ) = ∑ u : U, (p u).toReal := p.sum_toReal_eq_one.symm
      _ ≤ ∑ _u : U, pmfMaxProb p := Finset.sum_le_sum fun u _ ↦ le_pmfMaxProb p u
      _ = (Fintype.card U : ℝ) * pmfMaxProb p := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (inv_le_iff_one_le_mul₀' hcard_pos).mpr hsum

/-- Maximum point mass of a Dirac point mass `PMF.pure a` equals `1`. -/
@[simp, grind =]
theorem pmfMaxProb_pure (a : U) : pmfMaxProb (PMF.pure a) = 1 := by
  refine le_antisymm (pmfMaxProb_le_one _) ?_
  simpa using le_pmfMaxProb (PMF.pure a) a

/-- Maximum point mass of `PMF.uniformFintype U` equals `(Fintype.card U : ℝ)⁻¹`. -/
@[simp, grind =]
theorem pmfMaxProb_uniformFintype :
    pmfMaxProb (PMF.uniformFintype U) = (Fintype.card U : ℝ)⁻¹ := by
  refine le_antisymm ?_ (inv_card_le_pmfMaxProb _)
  refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
  simp

end MaxProb

section MinEntropyBits

variable {U : Type*} [Fintype U] [Nonempty U]

/-- Base-2 min-entropy $H_\infty(p) = -\log_2(\max_{u \in U} p(u))$ (in bits) of a probability
mass function `p` on a finite nonempty type `U`. -/
def pmfMinEntropyBits (p : PMF U) : ℝ :=
  -Real.logb 2 (pmfMaxProb p)

/-- Definitional unfolding of `pmfMinEntropyBits`. -/
lemma pmfMinEntropyBits_def (p : PMF U) :
    pmfMinEntropyBits p = -Real.logb 2 (pmfMaxProb p) := by rfl

/-- Base-2 min-entropy of a probability mass function on a finite nonempty type is nonnegative. -/
theorem pmfMinEntropyBits_nonneg (p : PMF U) : 0 ≤ pmfMinEntropyBits p := by
  rw [pmfMinEntropyBits_def, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (pmfMaxProb_pos p).le (pmfMaxProb_le_one p)

/-- Base-2 min-entropy on `U` is at most `Real.logb 2 (Fintype.card U)`. -/
theorem pmfMinEntropyBits_le_logb_card (p : PMF U) :
    pmfMinEntropyBits p ≤ Real.logb 2 (Fintype.card U) := by
  have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.logb 2 (Fintype.card U : ℝ)⁻¹ ≤ Real.logb 2 (pmfMaxProb p) :=
    (Real.logb_le_logb (by norm_num) (inv_pos.mpr hcard_pos) (pmfMaxProb_pos p)).mpr
      (inv_card_le_pmfMaxProb p)
  rw [Real.logb_inv] at hlog
  rw [pmfMinEntropyBits_def]
  linarith

/-- Base-2 min-entropy of a Dirac point mass `PMF.pure a` vanishes. -/
@[simp, grind =]
theorem pmfMinEntropyBits_pure (a : U) : pmfMinEntropyBits (PMF.pure a) = 0 := by
  rw [pmfMinEntropyBits_def, pmfMaxProb_pure, Real.logb_one, neg_zero]

/-- Base-2 min-entropy of `PMF.uniformFintype U` equals `Real.logb 2 (Fintype.card U)`. -/
@[simp, grind =]
theorem pmfMinEntropyBits_uniformFintype :
    pmfMinEntropyBits (PMF.uniformFintype U) = Real.logb 2 (Fintype.card U) := by
  rw [pmfMinEntropyBits_def, pmfMaxProb_uniformFintype, Real.logb_inv, neg_neg]

/-- Bridge between natural-log min-entropy `pmfMinEntropy p` in `[0, ∞]` and `pmfMinEntropyBits p`
in bits: $H_\infty(p) = \mathrm{ENNReal.ofReal}(\log 2 \cdot H_{\infty,2}(p))$. -/
theorem pmfMinEntropy_eq_ofReal_log_mul_pmfMinEntropyBits (p : PMF U) :
    pmfMinEntropy p = ENNReal.ofReal (Real.log 2 * pmfMinEntropyBits p) := by
  have hiSup : (⨆ u : U, p u) = ENNReal.ofReal (pmfMaxProb p) := by
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · rw [← ENNReal.ofReal_toReal (p.apply_ne_top u)]
      exact ENNReal.ofReal_le_ofReal (le_pmfMaxProb p u)
    · obtain ⟨u, hu⟩ := exists_pmfMaxProb_eq p
      rw [hu, ENNReal.ofReal_toReal (p.apply_ne_top u)]
      exact le_iSup (fun x ↦ p x) u
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfMinEntropy_def, hiSup, ENNReal.log_ofReal_of_pos (pmfMaxProb_pos p),
    ← EReal.coe_neg, EReal.real_coe_toENNReal, pmfMinEntropyBits_def, ← Real.log_div_log]
  congr 1
  field_simp

/-- Base-2 min-entropy vanishes if and only if `p` is a Dirac point mass. -/
theorem pmfMinEntropyBits_eq_zero_iff (p : PMF U) :
    pmfMinEntropyBits p = 0 ↔ ∃ a : U, p = PMF.pure a := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ pmfMinEntropyBits_pure a⟩
  have hmin : pmfRenyiEntropy ∞ p = 0 := by
    rw [pmfRenyiEntropy_top, pmfMinEntropy_eq_ofReal_log_mul_pmfMinEntropyBits, h, mul_zero,
      ENNReal.ofReal_zero]
  exact (pmfRenyiEntropy_eq_zero_iff ∞ p).mp hmin

/-- Pushing forward a probability mass function along a deterministic map cannot increase
base-2 min-entropy. -/
theorem pmfMinEntropyBits_map_le {V : Type*} [Fintype V] [Nonempty V] (p : PMF U) (f : U → V) :
    pmfMinEntropyBits (p.map f) ≤ pmfMinEntropyBits p := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_pmfMaxProb_eq p
  have hle_map : pmfMaxProb p ≤ pmfMaxProb (p.map f) := by
    have hpu : p u₀ ≤ (p.map f) (f u₀) := by
      rw [PMF.map_apply]
      refine (le_tsum (fun u ↦ if f u₀ = f u then p u else 0) u₀).trans' ?_
      simp
    have hreal : (p u₀).toReal ≤ ((p.map f) (f u₀)).toReal :=
      ENNReal.toReal_mono ((p.map f).apply_ne_top (f u₀)) hpu
    exact hu₀ ▸ hreal.trans (le_pmfMaxProb (p.map f) (f u₀))
  have hlog : Real.logb 2 (pmfMaxProb p) ≤ Real.logb 2 (pmfMaxProb (p.map f)) :=
    (Real.logb_le_logb (by norm_num) (pmfMaxProb_pos p) (pmfMaxProb_pos (p.map f))).mpr hle_map
  rw [pmfMinEntropyBits_def, pmfMinEntropyBits_def]
  linarith

/-- Base-2 min-entropy is invariant under pushforward along an equivalence `e : U ≃ V`. -/
theorem pmfMinEntropyBits_map_equiv {V : Type*} [Fintype V] [Nonempty V]
    (e : U ≃ V) (p : PMF U) :
    pmfMinEntropyBits (p.map e) = pmfMinEntropyBits p := by
  refine le_antisymm (pmfMinEntropyBits_map_le p e) ?_
  have hcomp : (p.map e).map e.symm = p := by
    rw [PMF.map_comp]
    convert PMF.map_id p
    ext u
    simp
  simpa only [hcomp] using pmfMinEntropyBits_map_le (p.map e) e.symm

end MinEntropyBits

/-! ### Weak $k$-sources (`IsMinEntropySource`) -/

section MinEntropySource

variable {U : Type*} [Fintype U] [Nonempty U]

/-- A probability mass function `p` on a finite nonempty type `U` is a `k`-source if its
base-2 min-entropy is at least `k`. -/
def IsMinEntropySource (k : ℝ) (p : PMF U) : Prop :=
  k ≤ pmfMinEntropyBits p

/-- Definitional unfolding of `IsMinEntropySource`. -/
lemma isMinEntropySource_def (k : ℝ) (p : PMF U) :
    IsMinEntropySource k p = (k ≤ pmfMinEntropyBits p) := by rfl

/-- Equivalence characterization of `IsMinEntropySource`. -/
@[simp, grind =]
lemma isMinEntropySource_iff (k : ℝ) (p : PMF U) :
    IsMinEntropySource k p ↔ k ≤ pmfMinEntropyBits p := by rfl

/-- Characterization of `IsMinEntropySource k p` in terms of the maximum point mass:
`IsMinEntropySource k p ↔ pmfMaxProb p ≤ (2 : ℝ) ^ (-k)`. -/
theorem isMinEntropySource_iff_pmfMaxProb_le (k : ℝ) (p : PMF U) :
    IsMinEntropySource k p ↔ pmfMaxProb p ≤ (2 : ℝ) ^ (-k) := by
  rw [isMinEntropySource_iff, pmfMinEntropyBits_def]
  have hiff : k ≤ -Real.logb 2 (pmfMaxProb p) ↔ Real.logb 2 (pmfMaxProb p) ≤ -k :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hiff.trans (Real.logb_le_iff_le_rpow (by norm_num) (pmfMaxProb_pos p))

/-- Pointwise characterization of `IsMinEntropySource k p`: every point mass is at most
`2 ^ (-k)`. -/
theorem isMinEntropySource_iff_forall_le (k : ℝ) (p : PMF U) :
    IsMinEntropySource k p ↔ ∀ u : U, (p u).toReal ≤ (2 : ℝ) ^ (-k) := by
  rw [isMinEntropySource_iff_pmfMaxProb_le]
  refine ⟨fun h u ↦ (le_pmfMaxProb p u).trans h, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_pmfMaxProb_eq p
  exact hu ▸ h u

/-- Monotonicity of `IsMinEntropySource`: any `k₂`-source is also a `k₁`-source for `k₁ ≤ k₂`. -/
theorem IsMinEntropySource.mono {k₁ k₂ : ℝ} {p : PMF U}
    (hp : IsMinEntropySource k₂ p) (hk : k₁ ≤ k₂) :
    IsMinEntropySource k₁ p :=
  hk.trans hp

/-- Every probability mass function on a finite nonempty type is a `0`-source. -/
theorem isMinEntropySource_zero (p : PMF U) : IsMinEntropySource 0 p :=
  pmfMinEntropyBits_nonneg p

/-- The uniform distribution on `U` is a `(Real.logb 2 (Fintype.card U))`-source. -/
theorem isMinEntropySource_uniformFintype :
    IsMinEntropySource (Real.logb 2 (Fintype.card U)) (PMF.uniformFintype U) := by
  rw [isMinEntropySource_iff, pmfMinEntropyBits_uniformFintype]

end MinEntropySource

/-! ### Strong seeded randomness extractors -/

section StrongSeededExtractor

/-- Joint output-seed distribution $(E(X, Y), Y)$ on `V × S` where $X \sim p$ and $Y$ is an
independent uniform seed on `S`. -/
def extractorJointPMF {U S V : Type*} [Fintype S] [Nonempty S]
    (E : U → S → V) (p : PMF U) : PMF (V × S) :=
  (p.prod (PMF.uniformFintype S)).map fun xs ↦ (E xs.1 xs.2, xs.2)

/-- Definitional unfolding of `extractorJointPMF`. -/
lemma extractorJointPMF_def {U S V : Type*} [Fintype S] [Nonempty S]
    (E : U → S → V) (p : PMF U) :
    extractorJointPMF E p =
      (p.prod (PMF.uniformFintype S)).map fun xs ↦ (E xs.1 xs.2, xs.2) := by rfl

/-- Pointwise evaluation of `extractorJointPMF E p` at `z : V × S`. -/
@[simp, grind =]
lemma extractorJointPMF_apply {U S V : Type*} [Fintype S] [Nonempty S]
    (E : U → S → V) (p : PMF U) (z : V × S) :
    extractorJointPMF E p z =
      (p.map (fun u ↦ E u z.2)) z.1 * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  rw [extractorJointPMF_def, PMF.map_apply, _root_.tsum_prod', PMF.map_apply,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u ↦ ?_
  rw [tsum_eq_single z.2]
  · by_cases h : E u z.2 = z.1
    · have hz : (E u z.2, z.2) = z := Prod.ext h rfl
      rw [← hz]
      simp
    · have hz : z ≠ (E u z.2, z.2) := fun heq ↦ h (congrArg Prod.fst heq).symm
      simp [Ne.symm h, hz]
  · intro s hs
    have hz : z ≠ (E u s, s) := fun heq ↦ hs (congrArg Prod.snd heq).symm
    simp [hz]

/-- A function `E : U → S → V` is a strong `(k, ε)`-seeded extractor if for every `k`-source `p`
on `U`, the joint distribution `(E(X, Y), Y)` with independent uniform seed `Y` on `S` is within
statistical distance `ε` of the product uniform distribution on `V × S`. -/
def IsStrongSeededExtractor {U S V : Type*} [Fintype U] [Nonempty U] [Fintype S] [Nonempty S]
    [Fintype V] [Nonempty V] (k ε : ℝ) (E : U → S → V) : Prop :=
  ∀ p : PMF U, IsMinEntropySource k p →
    Computability.statisticalDistance (extractorJointPMF E p)
      ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤ ε

/-- Definitional unfolding of `IsStrongSeededExtractor`. -/
lemma isStrongSeededExtractor_def {U S V : Type*} [Fintype U] [Nonempty U]
    [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] (k ε : ℝ) (E : U → S → V) :
    IsStrongSeededExtractor k ε E =
      (∀ p : PMF U, IsMinEntropySource k p →
        Computability.statisticalDistance (extractorJointPMF E p)
          ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤ ε) := by rfl

/-- Equivalence characterization of `IsStrongSeededExtractor`. -/
@[grind =]
lemma isStrongSeededExtractor_iff {U S V : Type*} [Fintype U] [Nonempty U]
    [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] (k ε : ℝ) (E : U → S → V) :
    IsStrongSeededExtractor k ε E ↔
      ∀ p : PMF U, IsMinEntropySource k p →
        Computability.statisticalDistance (extractorJointPMF E p)
          ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤ ε := by rfl

/-- Monotonicity of `IsStrongSeededExtractor`: increasing the min-entropy threshold `k` and/or
relaxing the statistical distance bound `ε` preserves strong extraction. -/
theorem IsStrongSeededExtractor.mono {U S V : Type*} [Fintype U] [Nonempty U]
    [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {k₁ k₂ ε₁ ε₂ : ℝ} {E : U → S → V} (hE : IsStrongSeededExtractor k₁ ε₁ E)
    (hk : k₁ ≤ k₂) (hε : ε₁ ≤ ε₂) : IsStrongSeededExtractor k₂ ε₂ E :=
  fun p hp ↦ (hE p (hp.mono hk)).trans hε

/-- Reindexing the seed alphabet along an equivalence `e : S' ≃ S` preserves
`IsStrongSeededExtractor`. -/
theorem IsStrongSeededExtractor.comp_seed_equiv {U S S' V : Type*} [Fintype U] [Nonempty U]
    [Fintype S] [Nonempty S] [Fintype S'] [Nonempty S'] [Fintype V] [Nonempty V]
    {k ε : ℝ} {E : U → S → V} (hE : IsStrongSeededExtractor k ε E) (e : S' ≃ S) :
    IsStrongSeededExtractor k ε (fun u s' ↦ E u (e s')) := by
  intro p hp
  have hdist :
      Computability.statisticalDistance (extractorJointPMF (fun u s' ↦ E u (e s')) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S')) =
      Computability.statisticalDistance (extractorJointPMF E p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) := by
    rw [Computability.statisticalDistance_def, Computability.statisticalDistance_def]
    congr 1
    refine Fintype.sum_equiv ((Equiv.refl V).prodCongr e) _ _ fun ⟨v, s'⟩ ↦ ?_
    simp [Fintype.card_congr e]
  rw [hdist]
  exact hE p hp

/-- Precomposing the input alphabet along an equivalence `e : U' ≃ U` preserves
`IsStrongSeededExtractor`. -/
theorem IsStrongSeededExtractor.comp_input_equiv {U U' S V : Type*} [Fintype U] [Nonempty U]
    [Fintype U'] [Nonempty U'] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {k ε : ℝ} {E : U → S → V} (hE : IsStrongSeededExtractor k ε E) (e : U' ≃ U) :
    IsStrongSeededExtractor k ε (fun u' s ↦ E (e u') s) := by
  intro p' hp'
  have hp : IsMinEntropySource k (p'.map e) := by
    rw [isMinEntropySource_iff, pmfMinEntropyBits_map_equiv]
    exact hp'
  have hjoint : extractorJointPMF (fun u' s ↦ E (e u') s) p' =
      extractorJointPMF E (p'.map e) := by
    ext ⟨v, s⟩
    simp [PMF.map_comp, Function.comp_def]
  rw [hjoint]
  exact hE (p'.map e) hp

/-- Postcomposing the output alphabet along an equivalence `e : V ≃ V'` preserves
`IsStrongSeededExtractor`. -/
theorem IsStrongSeededExtractor.comp_output_equiv {U S V V' : Type*} [Fintype U] [Nonempty U]
    [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] [Fintype V'] [Nonempty V']
    {k ε : ℝ} {E : U → S → V} (hE : IsStrongSeededExtractor k ε E) (e : V ≃ V') :
    IsStrongSeededExtractor k ε (fun u s ↦ e (E u s)) := by
  intro p hp
  have hmap : ∀ s : S, ∀ v : V,
      (p.map fun u ↦ e (E u s)) (e v) = (p.map fun u ↦ E u s) v := by
    intro s v
    have hcomp : p.map (fun u ↦ e (E u s)) = (p.map fun u ↦ E u s).map e := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_eq_single v]
    · simp
    · intro v' hv'
      simp [e.apply_eq_iff_eq, Ne.symm hv']
  have hdist :
      Computability.statisticalDistance (extractorJointPMF (fun u s ↦ e (E u s)) p)
        ((PMF.uniformFintype V').prod (PMF.uniformFintype S)) =
      Computability.statisticalDistance (extractorJointPMF E p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) := by
    rw [Computability.statisticalDistance_def, Computability.statisticalDistance_def]
    congr 1
    refine (Fintype.sum_equiv (e.prodCongr (Equiv.refl S)) _ _ fun ⟨v, s⟩ ↦ ?_).symm
    simp [hmap s v, Fintype.card_congr e]
  rw [hdist]
  exact hE p hp

/-- Distinguishing-advantage bound for a strong `(k, ε)`-seeded extractor against any randomized
distinguisher `D : V × S → PMF β`. -/
theorem IsStrongSeededExtractor.distinguishing_advantage_le {U S V β : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {k ε : ℝ} {E : U → S → V} (hE : IsStrongSeededExtractor k ε E) {p : PMF U}
    (hp : IsMinEntropySource k p) (D : V × S → PMF β) (b : β) :
    |((extractorJointPMF E p).bind D b).toReal -
      (((PMF.uniformFintype V).prod (PMF.uniformFintype S)).bind D b).toReal| ≤ ε :=
  (Computability.distinguishing_advantage_le_statisticalDistance _ _ D b).trans (hE p hp)

end StrongSeededExtractor

/-! ### Measure-space random variable bridge -/

section RandomVariableBridge

/-- Probability mass function of an a.e. measurable random variable `X : Ω → U` into a finite
measurable singleton space `U` under a probability measure `P` on `Ω`. -/
def rvPMF {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (_hX : AEMeasurable X P) : PMF U :=
  (P.map X).toPMF

/-- Definitional unfolding of `rvPMF`. -/
lemma rvPMF_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    rvPMF P X hX = (P.map X).toPMF := by rfl

/-- Pointwise mass of `rvPMF P X hX` at `u : U` equals `P (X ⁻¹' {u})`. -/
@[simp, grind =]
lemma rvPMF_apply {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) (u : U) :
    rvPMF P X hX u = P (X ⁻¹' {u}) := by
  rw [rvPMF_def, Measure.toPMF_apply,
    Measure.map_apply_of_aemeasurable hX (measurableSet_singleton u)]

private lemma toMeasure_rvPMF {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    (rvPMF P X hX).toMeasure = P.map X :=
  (P.map X).toPMF_toMeasure

private lemma toMeasure_prod_pmf {U S : Type*} [Countable U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF U) (q : PMF S) :
    p.toMeasure.prod q.toMeasure = (p.prod q).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨u, s⟩ ↦ ?_
  conv_lhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (u, s)),
    PMF.prod_apply]

/-- Base-2 min-entropy $H_\infty(X)$ (in bits) of an a.e. measurable random variable
`X : Ω → U` into a finite nonempty measurable singleton space `U` under `P`. -/
def minEntropyBits {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → U) (hX : AEMeasurable X P) : ℝ :=
  pmfMinEntropyBits (rvPMF P X hX)

/-- Definitional unfolding of `minEntropyBits`. -/
lemma minEntropyBits_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → U) (hX : AEMeasurable X P) :
    minEntropyBits P X hX = pmfMinEntropyBits (rvPMF P X hX) := by rfl

/-- An a.e. measurable random variable `X : Ω → U` under `P` is a `k`-source if its
base-2 min-entropy is at least `k`. -/
def IsRVMinEntropySource {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (k : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → U) (hX : AEMeasurable X P) : Prop :=
  IsMinEntropySource k (rvPMF P X hX)

/-- Definitional unfolding of `IsRVMinEntropySource`. -/
lemma isRVMinEntropySource_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (k : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → U) (hX : AEMeasurable X P) :
    IsRVMinEntropySource k P X hX = IsMinEntropySource k (rvPMF P X hX) := by rfl

/-- Equivalence characterization of `IsRVMinEntropySource`. -/
@[simp, grind =]
lemma isRVMinEntropySource_iff {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (k : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → U) (hX : AEMeasurable X P) :
    IsRVMinEntropySource k P X hX ↔ k ≤ minEntropyBits P X hX := by rfl

/-- Random-variable bridge for strong seeded extractors: if `E : U → S → V` is a strong
`(k, ε)`-seeded extractor and `X : Ω → U`, `Y : Ω → S` are independent random variables under `P`
such that `X` is a `k`-source and `Y` is uniformly distributed on `S`, then the joint law of
`(E (X ω) (Y ω), Y ω)` is within statistical distance `ε` of the product uniform distribution
on `V × S`. -/
theorem IsStrongSeededExtractor.indepFun_statisticalDistance_le
    {Ω U S V : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ε : ℝ} {E : U → S → V} (hE : IsStrongSeededExtractor k ε E)
    {X : Ω → U} {Y : Ω → S} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : ProbabilityTheory.IndepFun X Y P)
    (hXk : IsRVMinEntropySource k P X hX)
    (hYunif : rvPMF P Y hY = PMF.uniformFintype S) :
    Computability.statisticalDistance
      (rvPMF P (fun ω ↦ (E (X ω) (Y ω), Y ω))
        ((measurable_of_finite (fun xs : U × S ↦ (E xs.1 xs.2, xs.2))).comp_aemeasurable
          (hX.prodMk hY)))
      ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤ ε := by
  let f : U × S → V × S := fun xs ↦ (E xs.1 xs.2, xs.2)
  have hf : Measurable f := measurable_of_finite f
  have hlaw :
      rvPMF P (fun ω ↦ (E (X ω) (Y ω), Y ω))
        ((measurable_of_finite (fun xs : U × S ↦ (E xs.1 xs.2, xs.2))).comp_aemeasurable
          (hX.prodMk hY)) =
      extractorJointPMF E (rvPMF P X hX) := by
    refine PMF.toMeasure_inj.mp ?_
    rw [toMeasure_rvPMF]
    calc
      P.map (fun ω ↦ (E (X ω) (Y ω), Y ω))
          = (P.map (fun ω ↦ (X ω, Y ω))).map f :=
            (AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hX.prodMk hY)).symm
      _ = ((P.map X).prod (P.map Y)).map f := by
          rw [hXY.map_prod_eq_prod_map_map hX hY]
      _ = ((rvPMF P X hX).toMeasure.prod (PMF.uniformFintype S).toMeasure).map f := by
          rw [← toMeasure_rvPMF P X hX, ← toMeasure_rvPMF P Y hY, hYunif]
      _ = ((rvPMF P X hX).prod (PMF.uniformFintype S)).toMeasure.map f := by
          rw [toMeasure_prod_pmf]
      _ = (((rvPMF P X hX).prod (PMF.uniformFintype S)).map f).toMeasure :=
          PMF.toMeasure_map f ((rvPMF P X hX).prod (PMF.uniformFintype S)) hf
      _ = (extractorJointPMF E (rvPMF P X hX)).toMeasure := by
          rw [← extractorJointPMF_def]
  rw [hlaw]
  exact hE (rvPMF P X hX) hXk

end RandomVariableBridge

/-! ### Bit-vector and binary Galois-field equivalences -/

section BitVecAndGaloisField

/-- Canonical equivalence between `BitVec n` and Boolean functions `Fin n → Bool`. -/
def bitVecEquivFunBool (n : ℕ) : BitVec n ≃ (Fin n → Bool) where
  toFun x i := x[i.val]
  invFun f := (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
  left_inv x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_cast]
    rw [← BitVec.getLsbD_eq_getElem (by simpa using hi), BitVec.getLsbD_ofBoolListLE]
    simp [hi]
  right_inv f := by
    ext i
    simp only [BitVec.getElem_cast]
    rw [← BitVec.getLsbD_eq_getElem (by simp), BitVec.getLsbD_ofBoolListLE]
    simp

/-- Pointwise evaluation of `bitVecEquivFunBool`. -/
@[simp, grind =]
lemma bitVecEquivFunBool_apply (n : ℕ) (x : BitVec n) (i : Fin n) :
    bitVecEquivFunBool n x i = x[i.val] := by rfl

private def zmodTwoEquivBoolDefs : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> rfl

/-- Canonical equivalence between the binary Galois field `GaloisField 2 n` (`n ≠ 0`) and
$n$-bit Boolean strings `Fin n → Bool` via `Module.finBasis (ZMod 2) (GaloisField 2 n)`. -/
def galoisFieldTwoEquivFunBool (n : ℕ) (hn : n ≠ 0) : GaloisField 2 n ≃ (Fin n → Bool) :=
  ((Module.finBasis (ZMod 2) (GaloisField 2 n)).repr.toEquiv.trans Finsupp.equivFunOnFinite).trans
    ((Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr (GaloisField.finrank 2 hn))).trans
      (Equiv.piCongrRight fun _ ↦ zmodTwoEquivBoolDefs))

/-- Cardinality of the binary Galois field $\mathrm{GF}(2^n)$ for $n \ne 0$:
$|\mathrm{GF}(2^n)| = 2^n$. -/
theorem card_galoisField_two (n : ℕ) (hn : n ≠ 0) [Fintype (GaloisField 2 n)] :
    Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn]

end BitVecAndGaloisField

end PaperLib.InformationTheory

end
