module

public import PaperLib.Statistics.InferentialModel.Possibility
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sub-Additive Capacities, Credal Contour Specificity, and Extension-Principle Marginalization

This module develops Choquet capacity conjugacy, credal probability--possibility compatibility,
Dubois--Prade specificity of the unit linear contour, and Zadeh's extension-principle
marginalization for possibilistic inferential models, building on
`PaperLib.Statistics.InferentialModel.Possibility`:

1. **Normalized sub-additive capacities and conjugate lower capacities**:
   `ProbabilityTheory.IsNormalizedSubadditiveCapacity` and its dual lower conjugate
   `ProbabilityTheory.conjugateCapacity`, proving unit-interval bounds, conjugate ordering
   $\underline{\gamma}(B) \le \gamma(B)$, the additivity characterization of equality, preimage
   pullback preservation, outer probability-measure capacities, normalized sub-additivity of
   possibility measures induced by `ProbabilityTheory.IsPossibilityContour`, threshold equivalence
   `ProbabilityTheory.possibilityMeasure_le_iff`, and the simultaneous post-data uniform validity
   event identity `ProbabilityTheory.setOf_exists_mem_and_possibilityMeasure_le`.
2. **Credal probability--possibility compatibility and optimality of the unit linear contour**:
   `ProbabilityTheory.IsCompatibleContour`, the clamped unit linear contour
   `ProbabilityTheory.unitLinearContour` on $\mathbb{R}$, its closed-form possibility evaluation
   $1 - \inf K$ on nonempty subsets of $[0, 1]$, compatibility with Lebesgue measure restricted to
   $[0, 1]$, pointwise antitone specificity, expected area $\int_{[0, 1]} \pi_{\mathrm{lin}} = 1/2$,
   the Fubini expected-area lower bound $1/2$ over all nonnegative integrable Borel contours
   compatible on $[0, 1]$, and non-compatibility of the squared unit linear contour.
3. **Extension-principle marginalization**: Zadeh's extension-principle marginal contour
   `ProbabilityTheory.marginalContour` along an arbitrary feature map $\varphi : \Theta \to \Phi$,
   exact preimage commutation for both `ProbabilityTheory.possibilityMeasure` and its conjugate
   lower capacity, preservation of `ProbabilityTheory.IsPossibilityContour` without attainment
   assumptions, identity recovery, and functorial composition.

## Main declarations

- `ProbabilityTheory.IsNormalizedSubadditiveCapacity`, `ProbabilityTheory.conjugateCapacity`,
  `ProbabilityTheory.IsPossibilityContour.isNormalizedSubadditiveCapacity_possibilityMeasure`,
  `ProbabilityTheory.possibilityMeasure_le_iff`,
  `ProbabilityTheory.setOf_exists_mem_and_possibilityMeasure_le`.
- `ProbabilityTheory.IsCompatibleContour`, `ProbabilityTheory.unitLinearContour`,
  `ProbabilityTheory.possibilityMeasure_unitLinearContour_eq_one_sub_sInf`,
  `ProbabilityTheory.isCompatibleContour_unitLinearContour`,
  `ProbabilityTheory.one_sub_le_of_antitoneOn_of_compatible`,
  `ProbabilityTheory.setIntegral_unitLinearContour_Icc`,
  `ProbabilityTheory.one_half_le_setIntegral_of_compatible`,
  `ProbabilityTheory.IsPossibilityContour.one_half_le_setIntegral_Icc`,
  `ProbabilityTheory.not_isCompatibleContour_sq_unitLinearContour`.
- `ProbabilityTheory.marginalContour`, `ProbabilityTheory.possibilityMeasure_marginalContour`,
  `ProbabilityTheory.conjugateCapacity_possibilityMeasure_marginalContour`,
  `ProbabilityTheory.IsPossibilityContour.marginalContour`,
  `ProbabilityTheory.marginalContour_comp`.

## References

* Leonardo Cella, Ryan Martin, *Direct and approximately valid probabilistic inference on a
  class of statistical functionals*, arXiv:2112.10232 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

section CapacitiesAndPossibility

open Filter MeasureTheory Set
open scoped ENNReal

/-- A set function $\gamma : \mathcal{P}(\Omega) \to \mathbb{R}$ is a normalized sub-additive
capacity if $\gamma(\emptyset) = 0$, $\gamma(\Omega) = 1$, $\gamma$ is monotone with respect to
inclusion, and $\gamma(A \cup B) \le \gamma(A) + \gamma(B)$ for all disjoint $A, B \subseteq
\Omega$. -/
def IsNormalizedSubadditiveCapacity {Ω : Type*} (γ : Set Ω → ℝ) : Prop :=
  γ ∅ = 0 ∧ γ Set.univ = 1 ∧ Monotone γ ∧ ∀ ⦃A B : Set Ω⦄, Disjoint A B → γ (A ∪ B) ≤ γ A + γ B

lemma isNormalizedSubadditiveCapacity_def {Ω : Type*} (γ : Set Ω → ℝ) :
    IsNormalizedSubadditiveCapacity γ =
      (γ ∅ = 0 ∧ γ Set.univ = 1 ∧ Monotone γ ∧
        ∀ ⦃A B : Set Ω⦄, Disjoint A B → γ (A ∪ B) ≤ γ A + γ B) := by rfl

@[simp, grind =] lemma isNormalizedSubadditiveCapacity_iff {Ω : Type*} {γ : Set Ω → ℝ} :
    IsNormalizedSubadditiveCapacity γ ↔
      γ ∅ = 0 ∧ γ Set.univ = 1 ∧ Monotone γ ∧
        ∀ ⦃A B : Set Ω⦄, Disjoint A B → γ (A ∪ B) ≤ γ A + γ B := by rfl

/-- A normalized sub-additive capacity vanishes on the empty set. -/
lemma IsNormalizedSubadditiveCapacity.map_empty {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) : γ ∅ = 0 := by
  exact hγ.1

/-- A normalized sub-additive capacity evaluates to $1$ on `Set.univ`. -/
lemma IsNormalizedSubadditiveCapacity.map_univ {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) : γ Set.univ = 1 := by
  exact hγ.2.1

/-- Inclusion monotonicity of a normalized sub-additive capacity. -/
lemma IsNormalizedSubadditiveCapacity.mono {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) : Monotone γ := by
  exact hγ.2.2.1

/-- Disjoint binary sub-additivity of a normalized sub-additive capacity. -/
lemma IsNormalizedSubadditiveCapacity.subadditive_disjoint {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) {A B : Set Ω} (hAB : Disjoint A B) :
    γ (A ∪ B) ≤ γ A + γ B := by
  exact hγ.2.2.2 hAB

/-- The conjugate (dual lower) capacity $\underline{\gamma}(B) = 1 - \gamma(B^c)$ associated with a
set function $\gamma : \mathcal{P}(\Omega) \to \mathbb{R}$. -/
noncomputable def conjugateCapacity {Ω : Type*} (γ : Set Ω → ℝ) (B : Set Ω) : ℝ :=
  1 - γ Bᶜ

lemma conjugateCapacity_def {Ω : Type*} (γ : Set Ω → ℝ) :
    conjugateCapacity γ = fun B ↦ 1 - γ Bᶜ := by rfl

@[simp, grind =] lemma conjugateCapacity_apply {Ω : Type*} (γ : Set Ω → ℝ) (B : Set Ω) :
    conjugateCapacity γ B = 1 - γ Bᶜ := by rfl

/-- Evaluation of `ProbabilityTheory.conjugateCapacity` on a complement $B^c$. -/
lemma conjugateCapacity_compl {Ω : Type*} (γ : Set Ω → ℝ) (B : Set Ω) :
    conjugateCapacity γ Bᶜ = 1 - γ B := by simp

/-- Every normalized sub-additive capacity is nonnegative on all subsets. -/
theorem IsNormalizedSubadditiveCapacity.nonneg {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) (B : Set Ω) : 0 ≤ γ B := by
  exact hγ.map_empty ▸ hγ.mono (empty_subset B)

/-- Every normalized sub-additive capacity is bounded above by $1$ on all subsets. -/
theorem IsNormalizedSubadditiveCapacity.le_one {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) (B : Set Ω) : γ B ≤ 1 := by
  exact hγ.map_univ ▸ hγ.mono (subset_univ B)

/-- Nonnegativity of the conjugate lower capacity of a normalized sub-additive capacity. -/
theorem IsNormalizedSubadditiveCapacity.conjugateCapacity_nonneg {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) (B : Set Ω) : 0 ≤ conjugateCapacity γ B := by
  rw [conjugateCapacity_apply]
  exact sub_nonneg.mpr (hγ.le_one Bᶜ)

/-- For any normalized sub-additive capacity $\gamma$, its conjugate lower capacity never exceeds
$\gamma$: $\underline{\gamma}(B) \le \gamma(B)$. -/
theorem IsNormalizedSubadditiveCapacity.conjugateCapacity_le {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) (B : Set Ω) : conjugateCapacity γ B ≤ γ B := by
  have h1 : 1 ≤ γ B + γ Bᶜ := by
    simpa [union_compl_self, hγ.map_univ] using
      hγ.subadditive_disjoint (disjoint_compl_right (a := B))
  rw [conjugateCapacity_apply]
  linarith

/-- The conjugate lower capacity of a normalized sub-additive capacity never exceeds $1$. -/
theorem IsNormalizedSubadditiveCapacity.conjugateCapacity_le_one {Ω : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) (B : Set Ω) : conjugateCapacity γ B ≤ 1 :=
  (hγ.conjugateCapacity_le B).trans (hγ.le_one B)

/-- The conjugate capacity equals $\gamma(B)$ if and only if $\gamma(B) + \gamma(B^c) = 1$. -/
theorem conjugateCapacity_eq_self_iff {Ω : Type*} (γ : Set Ω → ℝ) (B : Set Ω) :
    conjugateCapacity γ B = γ B ↔ γ B + γ Bᶜ = 1 := by
  rw [conjugateCapacity_apply]
  constructor <;> intro h <;> linarith

/-- Pulling back a normalized sub-additive capacity along any map $\theta : \Omega \to \Theta$
yields a normalized sub-additive capacity on $\Theta$. -/
theorem IsNormalizedSubadditiveCapacity.comp_preimage {Ω Θ : Type*} {γ : Set Ω → ℝ}
    (hγ : IsNormalizedSubadditiveCapacity γ) (θ : Ω → Θ) :
    IsNormalizedSubadditiveCapacity (fun A : Set Θ ↦ γ (θ ⁻¹' A)) := by
  exact ⟨hγ.map_empty, hγ.map_univ, fun _ _ hAB ↦ hγ.mono (preimage_mono hAB),
    fun _ _ hAB ↦ hγ.subadditive_disjoint (hAB.preimage θ)⟩

/-- Taking the conjugate capacity commutes with preimage pullback along $\theta : \Omega \to
\Theta$. -/
lemma conjugateCapacity_comp_preimage {Ω Θ : Type*} (γ : Set Ω → ℝ) (θ : Ω → Θ) (A : Set Θ) :
    conjugateCapacity (fun B : Set Θ ↦ γ (θ ⁻¹' B)) A = conjugateCapacity γ (θ ⁻¹' A) := by rfl

/-- Every probability measure $P$ induces a normalized sub-additive outer capacity $B \mapsto
P^{\mathrm{r}}(B)$ on all subsets of $\Omega$. -/
theorem isNormalizedSubadditiveCapacity_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsNormalizedSubadditiveCapacity P.real := by
  exact ⟨measureReal_empty, probReal_univ, fun _ _ hAB ↦ measureReal_mono hAB,
    fun _ _ _ ↦ measureReal_union_le _ _⟩

/-- For a probability measure $P$, the conjugate capacity of $P^{\mathrm{r}}$ agrees with
$P^{\mathrm{r}}$ on every measurable set $B$. -/
theorem conjugateCapacity_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : Set Ω} (hB : MeasurableSet B) :
    conjugateCapacity P.real B = P.real B := by
  rw [conjugateCapacity_apply, probReal_compl_eq_one_sub hB, sub_sub_cancel]

/-- Threshold characterization $\Pi(K) \le c \iff \forall u \in K, \pi(u) \le c$ for $c \ge 0$ when
$\pi$ is bounded above on $U$. -/
theorem possibilityMeasure_le_iff {U : Type*} {π : U → ℝ} (hbdd : BddAbove (Set.range π))
    {K : Set U} {c : ℝ} (hc : 0 ≤ c) :
    possibilityMeasure π K ≤ c ↔ ∀ u ∈ K, π u ≤ c := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [hc]
  · rw [possibilityMeasure_def,
      csSup_le_iff (bddAbove_image_of_bddAbove_range hbdd K) (hne.image π), forall_mem_image]

/-- The possibility measure induced by any possibility contour is a normalized sub-additive
capacity. -/
theorem IsPossibilityContour.isNormalizedSubadditiveCapacity_possibilityMeasure {U : Type*}
    {π : U → ℝ} (hπ : IsPossibilityContour π) :
    IsNormalizedSubadditiveCapacity (possibilityMeasure π) := by
  exact ⟨possibilityMeasure_empty π, possibilityMeasure_univ hπ,
    fun _ B hAB ↦ possibilityMeasure_mono hπ.nonneg hAB
      (bddAbove_image_of_bddAbove_range hπ.bddAbove B),
    fun A B _ ↦ possibilityMeasure_union_le hπ.nonneg
      (bddAbove_image_of_bddAbove_range hπ.bddAbove (A ∪ B))⟩

/-- For a possibility contour $\pi$, its conjugate necessity capacity never exceeds its possibility
measure: $1 - \Pi(K^c) \le \Pi(K)$. -/
theorem IsPossibilityContour.conjugateCapacity_possibilityMeasure_le {U : Type*} {π : U → ℝ}
    (hπ : IsPossibilityContour π) (K : Set U) :
    conjugateCapacity (possibilityMeasure π) K ≤ possibilityMeasure π K :=
  hπ.isNormalizedSubadditiveCapacity_possibilityMeasure.conjugateCapacity_le K

/-- Uniform validity event identity: when $\vartheta \mapsto \pi_x(\vartheta)$ is bounded above for
each $x$, the sample event where *some* true assertion $A \ni \theta_0$ is assigned possibility at
most $\alpha$ coincides identically with the singleton contour event $\{x \mid \pi_x(\theta_0) \le
\alpha\}$. -/
theorem setOf_exists_mem_and_possibilityMeasure_le {X Θ : Type*} {π : X → Θ → ℝ}
    (hbdd : ∀ x, BddAbove (Set.range (π x))) (θ₀ : Θ) (α : ℝ) :
    {x : X | ∃ A : Set Θ, θ₀ ∈ A ∧ possibilityMeasure (π x) A ≤ α} =
      {x : X | π x θ₀ ≤ α} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨{θ₀}, mem_singleton θ₀, by simpa using hx⟩⟩
  rintro ⟨A, hθ₀, hA⟩
  exact (apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range (hbdd x) A) hθ₀).trans hA

end CapacitiesAndPossibility

section CredalConsistencyAndExtension

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- A contour $\pi : U \to \mathbb{R}$ is compatible (credally consistent) with a measure $Q$ on
$U$ if $Q^{\mathrm{r}}(K) \le \Pi(K)$ for every measurable set $K \subseteq U$. -/
def IsCompatibleContour {U : Type*} [MeasurableSpace U] (Q : Measure U) (π : U → ℝ) : Prop :=
  ∀ ⦃K : Set U⦄, MeasurableSet K → Q.real K ≤ possibilityMeasure π K

lemma isCompatibleContour_def {U : Type*} [MeasurableSpace U] (Q : Measure U) (π : U → ℝ) :
    IsCompatibleContour Q π =
      (∀ ⦃K : Set U⦄, MeasurableSet K → Q.real K ≤ possibilityMeasure π K) := by rfl

@[simp, grind =] lemma isCompatibleContour_iff {U : Type*} [MeasurableSpace U] {Q : Measure U}
    {π : U → ℝ} :
    IsCompatibleContour Q π ↔
      ∀ ⦃K : Set U⦄, MeasurableSet K → Q.real K ≤ possibilityMeasure π K := by rfl

/-- The clamped unit linear contour $\pi_{\mathrm{lin}}(u) = \max\{0, \min\{1, 1 - u\}\}$ on
$\mathbb{R}$. -/
noncomputable def unitLinearContour (u : ℝ) : ℝ :=
  max 0 (min 1 (1 - u))

lemma unitLinearContour_def (u : ℝ) :
    unitLinearContour u = max 0 (min 1 (1 - u)) := by rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.unitLinearContour`. -/
lemma unitLinearContour_nonneg (u : ℝ) : 0 ≤ unitLinearContour u := by
  rw [unitLinearContour_def]
  exact le_max_left _ _

/-- Pointwise unit upper bound of `ProbabilityTheory.unitLinearContour`. -/
lemma unitLinearContour_le_one (u : ℝ) : unitLinearContour u ≤ 1 := by
  rw [unitLinearContour_def]
  exact max_le zero_le_one (min_le_left _ _)

/-- Evaluation of `ProbabilityTheory.unitLinearContour` at $0$. -/
@[simp, grind =] lemma unitLinearContour_zero : unitLinearContour 0 = 1 := by
  simp [unitLinearContour_def]

/-- Evaluation of `ProbabilityTheory.unitLinearContour` at $1$. -/
@[simp, grind =] lemma unitLinearContour_one : unitLinearContour 1 = 0 := by
  simp [unitLinearContour_def]

/-- On $[0, 1]$, `unitLinearContour u` simplifies to $1 - u$. -/
lemma unitLinearContour_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    unitLinearContour u = 1 - u := by
  rw [unitLinearContour_def, min_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.2])]

/-- Continuity of `ProbabilityTheory.unitLinearContour`. -/
theorem continuous_unitLinearContour : Continuous unitLinearContour := by
  unfold unitLinearContour
  exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

/-- Borel measurability of `ProbabilityTheory.unitLinearContour`. -/
theorem measurable_unitLinearContour : Measurable unitLinearContour :=
  continuous_unitLinearContour.measurable

/-- `ProbabilityTheory.unitLinearContour` is a possibility contour on $\mathbb{R}$. -/
theorem isPossibilityContour_unitLinearContour : IsPossibilityContour unitLinearContour :=
  isPossibilityContour_of_exists_eq_one
    (fun u ↦ ⟨unitLinearContour_nonneg u, unitLinearContour_le_one u⟩)
    ⟨0, unitLinearContour_zero⟩

/-- Closed-form evaluation $\Pi_{u \mapsto 1 - u}(K) = 1 - \inf K$ for any nonempty subset
$K \subseteq [0, 1]$. -/
theorem possibilityMeasure_one_sub_eq_one_sub_sInf {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1)
    (hne : K.Nonempty) :
    possibilityMeasure (fun u : ℝ ↦ 1 - u) K = 1 - sInf K := by
  have hbddBelow : BddBelow K := ⟨0, fun u hu ↦ (hK hu).1⟩
  have hbddImg : BddAbove ((fun u : ℝ ↦ 1 - u) '' K) :=
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; linarith [(hK hu).1]⟩
  rw [possibilityMeasure_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [csInf_le hbddBelow hu]
  · rw [sub_le_comm]
    refine le_csInf hne fun u hu ↦ sub_le_comm.mp ?_
    exact le_csSup hbddImg ⟨u, hu, rfl⟩

/-- Closed-form evaluation $\Pi_{\pi_{\mathrm{lin}}}(K) = 1 - \inf K$ for any nonempty subset
$K \subseteq [0, 1]$. -/
theorem possibilityMeasure_unitLinearContour_eq_one_sub_sInf {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1)
    (hne : K.Nonempty) :
    possibilityMeasure unitLinearContour K = 1 - sInf K := by
  have heq : unitLinearContour '' K = (fun u : ℝ ↦ 1 - u) '' K :=
    image_congr fun u hu ↦ unitLinearContour_of_mem_Icc (hK hu)
  rw [possibilityMeasure_def, heq, ← possibilityMeasure_def,
    possibilityMeasure_one_sub_eq_one_sub_sInf hK hne]

/-- The clamped unit linear contour is credally compatible with Lebesgue measure restricted to
$[0, 1]$. -/
theorem isCompatibleContour_unitLinearContour :
    IsCompatibleContour (volume.restrict (Set.Icc (0 : ℝ) 1)) unitLinearContour := by
  rw [isCompatibleContour_iff]
  intro E hE
  rw [measureReal_restrict_apply hE]
  set K : Set ℝ := E ∩ Set.Icc (0 : ℝ) 1
  rcases K.eq_empty_or_nonempty with hK_empty | hne
  · rw [hK_empty, measureReal_empty]
    exact possibilityMeasure_nonneg unitLinearContour_nonneg E
  · have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 := inter_subset_right
    have hbddBelow : BddBelow K := ⟨0, fun u hu ↦ (hK_sub hu).1⟩
    have ⟨u₀, hu₀⟩ := hne
    have ha1 : sInf K ≤ 1 := (csInf_le hbddBelow hu₀).trans (hK_sub hu₀).2
    have hK_Icc : K ⊆ Set.Icc (sInf K) 1 := fun u hu ↦ ⟨csInf_le hbddBelow hu, (hK_sub hu).2⟩
    calc
      volume.real K ≤ volume.real (Set.Icc (sInf K) 1) :=
        measureReal_mono hK_Icc (by simp [Real.volume_Icc])
      _ = 1 - sInf K := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]
      _ = possibilityMeasure unitLinearContour K :=
        (possibilityMeasure_unitLinearContour_eq_one_sub_sInf hK_sub hne).symm
      _ ≤ possibilityMeasure unitLinearContour E :=
        possibilityMeasure_mono unitLinearContour_nonneg inter_subset_left
          (bddAbove_image_of_bddAbove_range isPossibilityContour_unitLinearContour.bddAbove E)

/-- Pointwise antitone specificity: any function $\pi : \mathbb{R} \to \mathbb{R}$ that is antitone
on $[0, 1]$ and dominates restricted Lebesgue measure on measurable subsets of $[0, 1]$ satisfies
$1 - u \le \pi(u)$ for every $u \in [0, 1]$. -/
theorem one_sub_le_of_antitoneOn_of_compatible {π : ℝ → ℝ}
    (hanti : AntitoneOn π (Set.Icc (0 : ℝ) 1))
    (hcomp : ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ Set.Icc (0 : ℝ) 1 →
      (volume.restrict (Set.Icc (0 : ℝ) 1)).real K ≤ possibilityMeasure π K) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 - u ≤ π u := by
  intro u hu
  have hK_sub : Set.Icc u 1 ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc_left hu.1
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc u 1) = 1 - u := by
    rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr hK_sub, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
  have hK_ne : (Set.Icc u 1).Nonempty := nonempty_Icc.mpr hu.2
  have hposs : possibilityMeasure π (Set.Icc u 1) ≤ π u := by
    rw [possibilityMeasure_def]
    refine csSup_le (hK_ne.image π) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hanti hu (hK_sub hv) hv.1
  exact (hvol ▸ hcomp measurableSet_Icc hK_sub).trans hposs

/-- Expected area of the clamped unit linear contour on $[0, 1]$ equals $1/2$. -/
theorem setIntegral_unitLinearContour_Icc :
    ∫ u in Set.Icc (0 : ℝ) 1, unitLinearContour u = 1 / 2 := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun u hu ↦ unitLinearContour_of_mem_Icc hu),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x * x / 2) (1 - u) u := by
    intro u _
    have hsq := ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).div_const 2
    exact ((hasDerivAt_id' u).sub hsq).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 - u) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Expected-area optimality over $[0, 1]$: every Borel-measurable function $\pi : \mathbb{R} \to
\mathbb{R}$ that is nonnegative and Lebesgue-integrable on $[0, 1]$ and satisfies
$Q_{[0, 1]}^{\mathrm{r}}(K) \le \Pi_\pi(K)$ on all measurable subsets $K \subseteq [0, 1]$ has
integral $\int_{[0, 1]} \pi(u)\, du \ge 1/2$. -/
theorem one_half_le_setIntegral_of_compatible {π : ℝ → ℝ}
    (hmeas : Measurable π)
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ π u)
    (hint : IntegrableOn π (Set.Icc (0 : ℝ) 1) volume)
    (hcomp : ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ Set.Icc (0 : ℝ) 1 →
      (volume.restrict (Set.Icc (0 : ℝ) 1)).real K ≤ possibilityMeasure π K) :
    (1 / 2 : ℝ) ≤ ∫ u in Set.Icc (0 : ℝ) 1, π u := by
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < π p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd (hmeas.comp measurable_fst)
  set f : ℝ × ℝ → ℝ := S.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hS_meas
  have hf_int : Integrable f (μ.prod μ) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S <;> simp [f, hp]
  have hupper : ∫ p, f p ∂(μ.prod μ) ≤ ∫ u, π u ∂μ := by
    rw [integral_prod f hf_int]
    refine integral_mono_ae hf_int.integral_prod_left hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hslice : (fun t : ℝ ↦ f (u, t)) = (Set.Iio (π u)).indicator 1 := rfl
    rw [hslice, integral_indicator_one measurableSet_Iio,
      measureReal_restrict_apply measurableSet_Iio]
    calc
      volume.real (Set.Iio (π u) ∩ Set.Icc (0 : ℝ) 1) ≤ volume.real (Set.Icc 0 (π u)) :=
        measureReal_mono (fun t ht ↦ ⟨ht.2.1, ht.1.le⟩) (by simp [Real.volume_Icc])
      _ = π u := by
        rw [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (h0 u hu)]
  have hlower : (1 / 2 : ℝ) ≤ ∫ p, f p ∂(μ.prod μ) := by
    rw [← setIntegral_unitLinearContour_Icc, integral_prod_symm f hf_int]
    have hlin_int : Integrable unitLinearContour μ :=
      Integrable.of_bound continuous_unitLinearContour.measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (unitLinearContour_nonneg t)]
          exact unitLinearContour_le_one t)
    refine integral_mono_ae hlin_int hf_int.integral_prod_right ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hslice : (fun u : ℝ ↦ f (u, t)) = {u : ℝ | t < π u}.indicator 1 := rfl
    have hsub_meas : MeasurableSet {u : ℝ | π u ≤ t} := hmeas measurableSet_Iic
    have hcompl : {u : ℝ | t < π u} = {u : ℝ | π u ≤ t}ᶜ := by ext u; simp [not_le]
    rw [unitLinearContour_of_mem_Icc ht, hslice, hcompl, integral_indicator_one hsub_meas.compl,
      probReal_compl_eq_one_sub hsub_meas]
    set L : Set ℝ := {u : ℝ | π u ≤ t} ∩ Set.Icc (0 : ℝ) 1
    have hL_eq : μ.real {u : ℝ | π u ≤ t} = μ.real L := by
      simp [μ, L, measureReal_restrict_apply hsub_meas,
        measureReal_restrict_apply (hsub_meas.inter measurableSet_Icc)]
    have hL_le : μ.real L ≤ t := by
      refine (hcomp (hsub_meas.inter measurableSet_Icc) inter_subset_right).trans ?_
      rw [possibilityMeasure_def]
      exact Real.sSup_le (by rintro _ ⟨u, hu, rfl⟩; exact hu.1) ht.1
    linarith
  exact hlower.trans hupper

/-- Any Borel-measurable possibility contour $\pi : \mathbb{R} \to \mathbb{R}$ compatible with
Lebesgue measure restricted to $[0, 1]$ satisfies $\int_{[0, 1]} \pi(u)\, du \ge 1/2$. -/
theorem IsPossibilityContour.one_half_le_setIntegral_Icc {π : ℝ → ℝ}
    (hπ : IsPossibilityContour π) (hmeas : Measurable π)
    (hcomp : IsCompatibleContour (volume.restrict (Set.Icc (0 : ℝ) 1)) π) :
    (1 / 2 : ℝ) ≤ ∫ u in Set.Icc (0 : ℝ) 1, π u := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hint : IntegrableOn π (Set.Icc (0 : ℝ) 1) volume :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (hπ.nonneg u)]
      exact hπ.le_one u)
  exact one_half_le_setIntegral_of_compatible hmeas (fun u _ ↦ hπ.nonneg u) hint
    fun _ hK _ ↦ isCompatibleContour_iff.mp hcomp hK

/-- The squared unit linear contour $u \mapsto (\pi_{\mathrm{lin}}(u))^2$ is a possibility contour
on $\mathbb{R}$. -/
theorem isPossibilityContour_sq_unitLinearContour :
    IsPossibilityContour (fun u : ℝ ↦ (unitLinearContour u) ^ 2) :=
  isPossibilityContour_of_exists_eq_one
    (fun u ↦ ⟨sq_nonneg _, pow_le_one₀ (unitLinearContour_nonneg u) (unitLinearContour_le_one u)⟩)
    ⟨0, by simp⟩

/-- Sharpness witness on $\mathbb{R}$: the squared unit linear contour $u \mapsto
(\pi_{\mathrm{lin}}(u))^2$ is a possibility contour on $\mathbb{R}$ that is *not* credally
compatible with Lebesgue measure restricted to $[0, 1]$, since on $[1/2, 1]$ Lebesgue measure equals
$1/2$ while possibility is at most $1/4$. -/
theorem not_isCompatibleContour_sq_unitLinearContour :
    ¬ IsCompatibleContour (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun u : ℝ ↦ (unitLinearContour u) ^ 2) := by
  intro hcomp
  set K : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) 1)).real K = 1 / 2 := by
    rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr hK_sub, Measure.real,
      Real.volume_Icc]
    norm_num
  have hposs : possibilityMeasure (fun u : ℝ ↦ (unitLinearContour u) ^ 2) K ≤ 1 / 4 := by
    refine (possibilityMeasure_le_iff isPossibilityContour_sq_unitLinearContour.bddAbove
      (by norm_num)).mpr fun u hu ↦ ?_
    rw [unitLinearContour_of_mem_Icc (hK_sub hu)]
    nlinarith [hu.1, hu.2]
  have hle := isCompatibleContour_iff.mp hcomp measurableSet_Icc (K := K)
  linarith

/-- Zadeh's extension-principle marginal contour $\pi^\varphi(\psi) =
\Pi_\pi(\varphi^{-1}(\{\psi\}))$ along a feature map $\varphi : \Theta \to \Phi$. -/
noncomputable def marginalContour {Θ Φ : Type*} (π : Θ → ℝ) (φ : Θ → Φ) (ψ : Φ) : ℝ :=
  possibilityMeasure π (φ ⁻¹' {ψ})

lemma marginalContour_def {Θ Φ : Type*} (π : Θ → ℝ) (φ : Θ → Φ) :
    marginalContour π φ = fun ψ ↦ possibilityMeasure π (φ ⁻¹' {ψ}) := by rfl

@[simp, grind =] lemma marginalContour_apply {Θ Φ : Type*} (π : Θ → ℝ) (φ : Θ → Φ) (ψ : Φ) :
    marginalContour π φ ψ = possibilityMeasure π (φ ⁻¹' {ψ}) := by rfl

/-- Marginalizing any contour along the identity map recovers the original contour. -/
@[simp, grind =] theorem marginalContour_id {Θ : Type*} (π : Θ → ℝ) :
    marginalContour π id = π :=
  funext fun ϑ ↦ by rw [marginalContour_apply, preimage_id, possibilityMeasure_singleton]

/-- Nonnegativity of the extension-principle marginal contour when $\pi$ is nonnegative. -/
theorem marginalContour_nonneg {Θ Φ : Type*} {π : Θ → ℝ} (h0 : ∀ ϑ, 0 ≤ π ϑ)
    (φ : Θ → Φ) (ψ : Φ) : 0 ≤ marginalContour π φ ψ := by
  rw [marginalContour_apply]
  exact possibilityMeasure_nonneg h0 (φ ⁻¹' {ψ})

/-- Boundedness above of the extension-principle marginal contour when $\pi$ is bounded above. -/
theorem bddAbove_range_marginalContour {Θ Φ : Type*} {π : Θ → ℝ}
    (hbdd : BddAbove (Set.range π)) (φ : Θ → Φ) :
    BddAbove (Set.range (marginalContour π φ)) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  rw [marginalContour_apply]
  exact (possibilityMeasure_le_iff ⟨M, hM⟩ (le_max_left 0 M)).mpr
    fun ϑ _ ↦ (hM ⟨ϑ, rfl⟩).trans (le_max_right 0 M)

/-- Pointwise dominance $\pi(\vartheta) \le \pi^\varphi(\varphi(\vartheta))$ under
extension-principle marginalization when $\pi$ is bounded above. -/
theorem le_marginalContour_apply {Θ Φ : Type*} {π : Θ → ℝ}
    (hbdd : BddAbove (Set.range π)) (φ : Θ → Φ) (ϑ : Θ) :
    π ϑ ≤ marginalContour π φ (φ ϑ) := by
  rw [marginalContour_apply]
  exact apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hbdd _) rfl

/-- Extension-principle commutation for possibility measures: $\Pi_{\pi^\varphi}(C) =
\Pi_\pi(\varphi^{-1}(C))$ whenever $\pi$ is nonnegative and bounded above. -/
@[simp, grind =] theorem possibilityMeasure_marginalContour {Θ Φ : Type*} {π : Θ → ℝ}
    (h0 : ∀ ϑ, 0 ≤ π ϑ) (hbdd : BddAbove (Set.range π)) (φ : Θ → Φ) (C : Set Φ) :
    possibilityMeasure (marginalContour π φ) C = possibilityMeasure π (φ ⁻¹' C) := by
  have hbdd' : BddAbove (Set.range (marginalContour π φ)) :=
    bddAbove_range_marginalContour hbdd φ
  refine le_antisymm ?_ ?_
  · refine (possibilityMeasure_le_iff hbdd' (possibilityMeasure_nonneg h0 (φ ⁻¹' C))).mpr ?_
    intro ψ hψ
    exact possibilityMeasure_mono h0 (preimage_mono (singleton_subset_iff.mpr hψ))
      (bddAbove_image_of_bddAbove_range hbdd _)
  · refine (possibilityMeasure_le_iff hbdd
      (possibilityMeasure_nonneg (marginalContour_nonneg h0 φ) C)).mpr ?_
    intro ϑ hϑ
    exact (le_marginalContour_apply hbdd φ ϑ).trans
      (apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hbdd' C) hϑ)

/-- Extension-principle commutation for conjugate lower necessity capacities:
$\underline{\Pi}_{\pi^\varphi}(C) = \underline{\Pi}_\pi(\varphi^{-1}(C))$ whenever $\pi$ is
nonnegative and bounded above. -/
theorem conjugateCapacity_possibilityMeasure_marginalContour {Θ Φ : Type*}
    {π : Θ → ℝ} (h0 : ∀ ϑ, 0 ≤ π ϑ) (hbdd : BddAbove (Set.range π)) (φ : Θ → Φ) (C : Set Φ) :
    conjugateCapacity (possibilityMeasure (marginalContour π φ)) C =
      conjugateCapacity (possibilityMeasure π) (φ ⁻¹' C) := by
  rw [conjugateCapacity_apply, conjugateCapacity_apply,
    possibilityMeasure_marginalContour h0 hbdd φ Cᶜ, preimage_compl]

/-- Extension-principle marginalization preserves possibility contours along any map
$\varphi : \Theta \to \Phi$. -/
theorem IsPossibilityContour.marginalContour {Θ Φ : Type*} {π : Θ → ℝ}
    (hπ : IsPossibilityContour π) (φ : Θ → Φ) :
    IsPossibilityContour (ProbabilityTheory.marginalContour π φ) := by
  refine ⟨fun ψ ↦ ⟨marginalContour_nonneg hπ.nonneg φ ψ, ?_⟩, ?_⟩
  · rw [marginalContour_apply]
    exact possibilityMeasure_le_one hπ.le_one _
  · rw [← image_univ, ← possibilityMeasure_def,
      possibilityMeasure_marginalContour hπ.nonneg hπ.bddAbove φ Set.univ, preimage_univ,
      possibilityMeasure_univ hπ]

/-- Functorial composition $(\pi^\varphi)^\psi = \pi^{\psi \circ \varphi}$ of extension-principle
marginal contours when $\pi$ is nonnegative and bounded above. -/
theorem marginalContour_comp {Θ Φ Ψ : Type*} {π : Θ → ℝ}
    (h0 : ∀ ϑ, 0 ≤ π ϑ) (hbdd : BddAbove (Set.range π)) (φ : Θ → Φ) (ψ : Φ → Ψ) :
    marginalContour (marginalContour π φ) ψ = marginalContour π (ψ ∘ φ) :=
  funext fun χ ↦ by
    rw [marginalContour_apply, marginalContour_apply,
      possibilityMeasure_marginalContour h0 hbdd φ (ψ ⁻¹' {χ}), preimage_comp]

end CredalConsistencyAndExtension

end ProbabilityTheory
