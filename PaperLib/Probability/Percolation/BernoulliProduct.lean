module

public import Mathlib.Probability.Distributions.SetBernoulli

import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bernoulli Product Measures, Coordinate Modifications, and the Zero–One Law

This module develops the measure-theoretic and order-theoretic foundations of independent Bernoulli
percolation on Boolean configuration spaces $\iota \to \mathrm{Bool}$ over arbitrary, countable, and
finite index types:

1. **Configuration updates, spin-flip involution, and Bernoulli product measures**:
   single-coordinate updates `ProbabilityTheory.setCoord`, global spin flips
   `ProbabilityTheory.flipConfig`, inhomogeneous product measures
   `ProbabilityTheory.bernoulliProdMeasure`, and homogeneous product measures
   `ProbabilityTheory.bernoulliHomMeasure`.
2. **Marginals, independence, set-Bernoulli correspondence, finite product laws, and zero–one law**:
   coordinate marginals, mutual and disjoint-block independence, the measure-preserving coordinate
   splitting equivalence `ProbabilityTheory.splitSetMeasurableEquiv`, reindexing and spin-flip
   equivariance, the measurable isomorphism `ProbabilityTheory.trueSetMeasurableEquiv` identifying
   `ProbabilityTheory.bernoulliHomMeasure` with `ProbabilityTheory.setBernoulli`, finite singleton
   and event sum formulas, and the zero–one law for `setCoord`-invariant measurable events.

## Main declarations

- `ProbabilityTheory.setCoord`, `ProbabilityTheory.flipConfig`: single-coordinate configuration
  updates and global spin-flip involution on `ι → Bool`.
- `ProbabilityTheory.bernoulliProdMeasure`, `ProbabilityTheory.bernoulliHomMeasure`: inhomogeneous
  and homogeneous Bernoulli product probability measures on `ι → Bool`.
- `ProbabilityTheory.splitSetMeasurableEquiv`,
  `ProbabilityTheory.measurePreserving_splitSetMeasurableEquiv`: canonical measurable splitting
  isomorphism `(ι → Bool) ≃ᵐ (S → Bool) × ((Sᶜ : Set ι) → Bool)` and measure preservation.
- `ProbabilityTheory.trueSetMeasurableEquiv`,
  `ProbabilityTheory.map_trueSetMeasurableEquiv_bernoulliHomMeasure`,
  `ProbabilityTheory.map_trueSet_bernoulliHomMeasure_eq_setBernoulli`: open-set measurable
  isomorphism `(ι → Bool) ≃ᵐ Set ι` and pushforward identification with `setBer(Set.univ, p)`.
- `ProbabilityTheory.bernoulliProdMeasure_eq_zero_or_one_of_setCoord_invariant`,
  `ProbabilityTheory.bernoulliProdMeasure_real_eq_zero_or_one_of_setCoord_invariant`:
  finite-modification zero–one law on arbitrary index sets.

## References

* Hesam Nikpey, Jungyeol Kim, Xingran Chen, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group
  Testing With Correlation Under Edge-Faulty Graphs*, arXiv:2202.02467 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Configuration updates, spin-flip involution, and Bernoulli product measures -/

section ConfigAndProductMeasure

/-- Single-coordinate update of $\omega : \iota \to \mathrm{Bool}$, setting coordinate $i$ to
$b$. -/
noncomputable def setCoord {ι : Type*} (ω : ι → Bool) (i : ι) (b : Bool) : ι → Bool := by
  classical
  exact Function.update ω i b

/-- Definitional expansion of `setCoord` as classical single-coordinate `Function.update`. -/
theorem setCoord_def {ι : Type*} (ω : ι → Bool) (i : ι) (b : Bool) :
    setCoord ω i b = @Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) ω i b := rfl

/-- Updating coordinate $i$ of $\omega$ to $b$ evaluates to $b$ at index $i$. -/
@[simp, grind =]
theorem setCoord_same {ι : Type*} (ω : ι → Bool) (i : ι) (b : Bool) :
    setCoord ω i b i = b := by
  classical simp [setCoord_def]

/-- Updating coordinate $i$ leaves coordinate $j \ne i$ unchanged. -/
@[grind =]
theorem setCoord_of_ne {ι : Type*} (ω : ι → Bool) {i j : ι} (b : Bool) (h : j ≠ i) :
    setCoord ω i b j = ω j := by
  classical exact Function.update_of_ne h b ω

/-- Repeated updates at the same coordinate $i$ keep only the outer value $b'$. -/
@[simp, grind =]
theorem setCoord_idem {ι : Type*} (ω : ι → Bool) (i : ι) (b b' : Bool) :
    setCoord (setCoord ω i b) i b' = setCoord ω i b' := by
  classical simp [setCoord_def]

/-- Updating coordinate $i$ to its existing value $\omega(i)$ leaves $\omega$ unchanged. -/
@[simp, grind =]
theorem setCoord_self {ι : Type*} (ω : ι → Bool) (i : ι) :
    setCoord ω i (ω i) = ω := by
  classical simp [setCoord_def]

/-- Single-coordinate updates at distinct indices commute. -/
theorem setCoord_comm {ι : Type*} (ω : ι → Bool) {i j : ι} (hij : i ≠ j) (b b' : Bool) :
    setCoord (setCoord ω i b) j b' = setCoord (setCoord ω j b') i b := by
  classical exact Function.update_comm hij b b' ω

/-- Closing coordinate $i$ produces a configuration pointwise dominated by $\omega$. -/
theorem setCoord_false_le {ι : Type*} (ω : ι → Bool) (i : ι) : setCoord ω i false ≤ ω := by
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · rw [setCoord_of_ne ω false hji]

/-- Opening coordinate $i$ produces a configuration pointwise dominating $\omega$. -/
theorem le_setCoord_true {ι : Type*} (ω : ι → Bool) (i : ι) : ω ≤ setCoord ω i true := by
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · rw [setCoord_of_ne ω true hji]

/-- Coordinate update is monotone in the base configuration. -/
theorem setCoord_mono_left {ι : Type*} {ω ω' : ι → Bool} (h : ω ≤ ω') (i : ι) (b : Bool) :
    setCoord ω i b ≤ setCoord ω' i b := by
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · rw [setCoord_of_ne ω b hji, setCoord_of_ne ω' b hji]; exact h j

/-- Coordinate update is monotone in the inserted Boolean value. -/
theorem setCoord_mono_right {ι : Type*} (ω : ι → Bool) (i : ι) {b b' : Bool} (h : b ≤ b') :
    setCoord ω i b ≤ setCoord ω i b' := by
  intro j
  by_cases hji : j = i
  · subst hji; simpa using h
  · rw [setCoord_of_ne ω b hji, setCoord_of_ne ω b' hji]

/-- Updating a single coordinate is measurable on $\iota \to \mathrm{Bool}$. -/
theorem measurable_setCoord {ι : Type*} (i : ι) (b : Bool) :
    Measurable (fun ω : ι → Bool ↦ setCoord ω i b) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [setCoord_same] using measurable_const
  · simpa only [setCoord_of_ne _ b hji] using measurable_pi_apply j

/-- Global spin-flip involution sending $\omega : \iota \to \mathrm{Bool}$ to
$i \mapsto \neg \omega_i$. -/
def flipConfig {ι : Type*} (ω : ι → Bool) : ι → Bool := fun i ↦ !ω i

/-- Definitional expansion of `flipConfig`. -/
theorem flipConfig_def {ι : Type*} (ω : ι → Bool) : flipConfig ω = fun i ↦ !ω i := rfl

/-- Pointwise evaluation of the spin-flip involution `flipConfig ω` at index $i$. -/
@[simp, grind =]
theorem flipConfig_apply {ι : Type*} (ω : ι → Bool) (i : ι) : flipConfig ω i = !ω i := rfl

/-- Applying `flipConfig` twice recovers the original configuration $\omega$. -/
@[simp, grind =]
theorem flipConfig_flipConfig {ι : Type*} (ω : ι → Bool) : flipConfig (flipConfig ω) = ω := by
  ext i; simp

/-- Global spin-flip reverses the pointwise product order on $\iota \to \mathrm{Bool}$. -/
theorem flipConfig_antitone {ι : Type*} : Antitone (flipConfig (ι := ι)) := by
  intro ω ω' h i
  have hi := h i
  cases h1 : ω i <;> cases h2 : ω' i <;> simp_all

/-- Preimage of an event $A \subseteq (\iota \to \mathrm{Bool})$ under `flipConfig` is a lower set
iff $A$ is an upper set. -/
@[simp, grind =]
theorem isLowerSet_preimage_flipConfig {ι : Type*} {A : Set (ι → Bool)} :
    IsLowerSet (flipConfig ⁻¹' A) ↔ IsUpperSet A := by
  refine ⟨fun hA ω ω' hle hω ↦ ?_, fun hA ω ω' hle hω ↦ hA (flipConfig_antitone hle) hω⟩
  have hmem := hA (flipConfig_antitone hle) (by simpa using hω)
  simpa using hmem

/-- Preimage of an event $A \subseteq (\iota \to \mathrm{Bool})$ under `flipConfig` is an upper set
iff $A$ is a lower set. -/
@[simp, grind =]
theorem isUpperSet_preimage_flipConfig {ι : Type*} {A : Set (ι → Bool)} :
    IsUpperSet (flipConfig ⁻¹' A) ↔ IsLowerSet A := by
  refine ⟨fun hA ω ω' hle hω ↦ ?_, fun hA ω ω' hle hω ↦ hA (flipConfig_antitone hle) hω⟩
  have hmem := hA (flipConfig_antitone hle) (by simpa using hω)
  simpa using hmem

/-- Global spin-flip is measurable with respect to the product $\sigma$-algebra. -/
theorem measurable_flipConfig {ι : Type*} : Measurable (flipConfig (ι := ι)) :=
  Measurable.of_eval fun i ↦ (measurable_of_countable Bool.not).comp (measurable_pi_apply i)

/-- Inhomogeneous Bernoulli product probability measure $\bigotimes_{i \in \iota} \mathrm{Ber}(p_i)$
on $\iota \to \mathrm{Bool}$ with parameter profile $p : \iota \to [0, 1]$. -/
noncomputable def bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.infinitePi (fun i ↦ bernoulliMeasure true false (p i))

/-- Definitional expansion of `bernoulliProdMeasure`. -/
theorem bernoulliProdMeasure_def {ι : Type*} (p : ι → unitInterval) :
    bernoulliProdMeasure p = Measure.infinitePi (fun i ↦ bernoulliMeasure true false (p i)) := rfl

/-- Every inhomogeneous Bernoulli product measure is a probability measure. -/
instance instIsProbabilityMeasureBernoulliProdMeasure {ι : Type*} (p : ι → unitInterval) :
    IsProbabilityMeasure (bernoulliProdMeasure p) := by
  rw [bernoulliProdMeasure_def]; infer_instance

/-- Homogeneous Bernoulli product probability measure $\mathbb{P}_p = \bigotimes_{i \in \iota}
\mathrm{Ber}(p)$ on $\iota \to \mathrm{Bool}$ with constant density $p \in [0, 1]$. -/
noncomputable def bernoulliHomMeasure (ι : Type*) (p : unitInterval) : Measure (ι → Bool) :=
  bernoulliProdMeasure (fun _ ↦ p)

/-- Definitional expansion of `bernoulliHomMeasure`. -/
theorem bernoulliHomMeasure_def (ι : Type*) (p : unitInterval) :
    bernoulliHomMeasure ι p = bernoulliProdMeasure (fun _ ↦ p) := rfl

/-- Every homogeneous Bernoulli product measure is a probability measure. -/
instance instIsProbabilityMeasureBernoulliHomMeasure (ι : Type*) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliHomMeasure ι p) := by
  rw [bernoulliHomMeasure_def]; infer_instance

end ConfigAndProductMeasure

/-! ### Marginals, independence, set-Bernoulli bridge, finite product laws, and zero–one law -/

section MarginalsAndZeroOne

/-- Coordinate $i$ under `bernoulliProdMeasure p` has law `Ber(true, false, p i)`. -/
@[simp]
theorem map_eval_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval) (i : ι) :
    (bernoulliProdMeasure p).map (fun ω ↦ ω i) = bernoulliMeasure true false (p i) := by
  rw [bernoulliProdMeasure_def]
  exact Measure.infinitePi_map_eval _ i

/-- `ℝ≥0∞`-valued marginal probability that coordinate $i$ is open (`true`) under
`bernoulliProdMeasure p`. -/
@[simp]
theorem bernoulliProdMeasure_eval_true {ι : Type*} (p : ι → unitInterval) (i : ι) :
    bernoulliProdMeasure p {ω | ω i = true} = (toNNReal (p i) : ℝ≥0∞) := by
  have hpre : {ω : ι → Bool | ω i = true} = (fun ω ↦ ω i) ⁻¹' ({true} : Set Bool) := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true),
    map_eval_bernoulliProdMeasure]
  exact bernoulliMeasure_apply_of_mem_of_notMem (p i) (measurableSet_singleton true) rfl (by simp)

/-- Real-valued marginal probability that coordinate $i$ is open (`true`) under
`bernoulliProdMeasure p`. -/
@[simp]
theorem bernoulliProdMeasure_real_eval_true {ι : Type*} (p : ι → unitInterval) (i : ι) :
    (bernoulliProdMeasure p).real {ω | ω i = true} = (p i : ℝ) := by
  simp [measureReal_def]

/-- `ℝ≥0∞`-valued marginal probability that coordinate $i$ is closed (`false`) under
`bernoulliProdMeasure p`. -/
@[simp]
theorem bernoulliProdMeasure_eval_false {ι : Type*} (p : ι → unitInterval) (i : ι) :
    bernoulliProdMeasure p {ω | ω i = false} = (toNNReal (σ (p i)) : ℝ≥0∞) := by
  have hpre : {ω : ι → Bool | ω i = false} = (fun ω ↦ ω i) ⁻¹' ({false} : Set Bool) := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton false),
    map_eval_bernoulliProdMeasure]
  exact bernoulliMeasure_apply_of_notMem_of_mem (p i) (measurableSet_singleton false) (by simp) rfl

/-- Real-valued marginal probability that coordinate $i$ is closed (`false`) under
`bernoulliProdMeasure p`. -/
@[simp]
theorem bernoulliProdMeasure_real_eval_false {ι : Type*} (p : ι → unitInterval) (i : ι) :
    (bernoulliProdMeasure p).real {ω | ω i = false} = 1 - (p i : ℝ) := by
  simp [measureReal_def]

/-- All coordinate evaluations are mutually independent under `bernoulliProdMeasure p`. -/
theorem iIndepFun_eval_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval) :
    iIndepFun (fun i (ω : ι → Bool) ↦ ω i) (bernoulliProdMeasure p) := by
  rw [bernoulliProdMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Coordinate restrictions to disjoint index subsets are independent under
`bernoulliProdMeasure p`. -/
theorem indepFun_domRestrict_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval)
    {S T : Set ι} (hST : Disjoint S T) :
    IndepFun (fun ω : ι → Bool ↦ S.domRestrict ω) (fun ω : ι → Bool ↦ T.domRestrict ω)
      (bernoulliProdMeasure p) := by
  rw [bernoulliProdMeasure_def]
  exact TauCeti.Probability.indepFun_domRestrict_infinitePi _ hST

/-- The sub-$\sigma$-algebras pulled back along restrictions to disjoint index subsets
$S, T \subseteq \iota$ are independent under `bernoulliProdMeasure p`. -/
theorem indep_comap_domRestrict_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval)
    {S T : Set ι} (hST : Disjoint S T) :
    Indep (MeasurableSpace.comap (fun ω : ι → Bool ↦ S.domRestrict ω) MeasurableSpace.pi)
      (MeasurableSpace.comap (fun ω : ι → Bool ↦ T.domRestrict ω) MeasurableSpace.pi)
      (bernoulliProdMeasure p) :=
  indepFun_domRestrict_bernoulliProdMeasure p hST

/-- Restricting coordinates to a subset $S \subseteq \iota$ pushes `bernoulliProdMeasure p` forward
to `bernoulliProdMeasure (fun i : S ↦ p i)`. -/
@[simp]
theorem map_domRestrict_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval) (S : Set ι) :
    (bernoulliProdMeasure p).map S.domRestrict = bernoulliProdMeasure (fun i : S ↦ p i) := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  exact Measure.infinitePi_map_restrict' _

/-- Splitting coordinates along disjoint subsets $S, T \subseteq \iota$ pushes
`bernoulliProdMeasure p` forward to the product of the restricted Bernoulli product measures. -/
theorem map_pair_domRestrict_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval)
    {S T : Set ι} (hST : Disjoint S T) :
    (bernoulliProdMeasure p).map (fun ω ↦ (S.domRestrict ω, T.domRestrict ω)) =
      (bernoulliProdMeasure (fun i : S ↦ p i)).prod
        (bernoulliProdMeasure (fun i : T ↦ p i)) := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  exact TauCeti.Probability.infinitePi_map_pair_domRestrict _ hST

/-- Splices configurations on $S \subseteq \iota$ and its complement $S^c$ into a global
configuration on $\iota$. -/
noncomputable def joinSetConfig {ι : Type*} (S : Set ι)
    (z : (S → Bool) × ((Sᶜ : Set ι) → Bool)) (i : ι) : Bool := by
  classical
  exact if hi : i ∈ S then z.1 ⟨i, hi⟩ else z.2 ⟨i, hi⟩

/-- Definitional expansion of `joinSetConfig`. -/
theorem joinSetConfig_def {ι : Type*} (S : Set ι)
    (z : (S → Bool) × ((Sᶜ : Set ι) → Bool)) (i : ι) :
    joinSetConfig S z i =
      @dite Bool (i ∈ S) (Classical.propDecidable _) (fun hi ↦ z.1 ⟨i, hi⟩)
        (fun hi ↦ z.2 ⟨i, hi⟩) := rfl

/-- Evaluating `joinSetConfig S z` at an index $i \in S$ recovers $z.1\,\langle i, hi \rangle$. -/
@[simp, grind =]
theorem joinSetConfig_of_mem {ι : Type*} (S : Set ι)
    (z : (S → Bool) × ((Sᶜ : Set ι) → Bool)) {i : ι} (hi : i ∈ S) :
    joinSetConfig S z i = z.1 ⟨i, hi⟩ := by
  classical simp [joinSetConfig, hi]

/-- Evaluating `joinSetConfig S z` at an index $i \notin S$ recovers
$z.2\,\langle i, hi \rangle$. -/
@[simp, grind =]
theorem joinSetConfig_of_notMem {ι : Type*} (S : Set ι)
    (z : (S → Bool) × ((Sᶜ : Set ι) → Bool)) {i : ι} (hi : i ∉ S) :
    joinSetConfig S z i = z.2 ⟨i, hi⟩ := by
  classical simp [joinSetConfig, hi]

/-- Canonical measurable isomorphism splitting configurations on $\iota$ into restrictions to
$S \subseteq \iota$ and its complement $S^c$. -/
noncomputable def splitSetMeasurableEquiv {ι : Type*} (S : Set ι) :
    (ι → Bool) ≃ᵐ (S → Bool) × ((Sᶜ : Set ι) → Bool) where
  toFun ω := (S.domRestrict ω, (Sᶜ : Set ι).domRestrict ω)
  invFun := joinSetConfig S
  left_inv ω := by
    ext i
    by_cases hi : i ∈ S
    · simp [joinSetConfig_of_mem S _ hi]
    · simp [joinSetConfig_of_notMem S _ hi]
  right_inv z := by
    rcases z with ⟨z₁, z₂⟩
    ext ⟨i, hi⟩
    · exact joinSetConfig_of_mem S (z₁, z₂) hi
    · exact joinSetConfig_of_notMem S (z₁, z₂) hi
  measurable_toFun :=
    (Measurable.of_eval fun i : S ↦ measurable_pi_apply (i : ι)).prodMk
      (Measurable.of_eval fun i : (Sᶜ : Set ι) ↦ measurable_pi_apply (i : ι))
  measurable_invFun := by
    change Measurable (joinSetConfig S)
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ S
    · have heq : (fun c ↦ joinSetConfig S c i) = fun c ↦ c.1 ⟨i, hi⟩ := by
        ext c; exact joinSetConfig_of_mem S c hi
      rw [heq]; exact (measurable_pi_apply (⟨i, hi⟩ : S)).comp measurable_fst
    · have heq : (fun c ↦ joinSetConfig S c i) = fun c ↦ c.2 ⟨i, hi⟩ := by
        ext c; exact joinSetConfig_of_notMem S c hi
      rw [heq]; exact (measurable_pi_apply (⟨i, hi⟩ : (Sᶜ : Set ι))).comp measurable_snd

/-- Definitional expansion of `splitSetMeasurableEquiv` on configurations. -/
@[simp, grind =]
theorem splitSetMeasurableEquiv_apply {ι : Type*} (S : Set ι) (ω : ι → Bool) :
    splitSetMeasurableEquiv S ω = (S.domRestrict ω, (Sᶜ : Set ι).domRestrict ω) := rfl

/-- Evaluating `(splitSetMeasurableEquiv S).symm z` at $i \in S$ yields $z.1\,\langle i, hi
\rangle$. -/
@[simp, grind =]
theorem splitSetMeasurableEquiv_symm_apply_of_mem {ι : Type*} (S : Set ι)
    (z : (S → Bool) × ((Sᶜ : Set ι) → Bool)) {i : ι} (hi : i ∈ S) :
    (splitSetMeasurableEquiv S).symm z i = z.1 ⟨i, hi⟩ :=
  joinSetConfig_of_mem S z hi

/-- Evaluating `(splitSetMeasurableEquiv S).symm z` at $i \notin S$ yields $z.2\,\langle i, hi
\rangle$. -/
@[simp, grind =]
theorem splitSetMeasurableEquiv_symm_apply_of_notMem {ι : Type*} (S : Set ι)
    (z : (S → Bool) × ((Sᶜ : Set ι) → Bool)) {i : ι} (hi : i ∉ S) :
    (splitSetMeasurableEquiv S).symm z i = z.2 ⟨i, hi⟩ :=
  joinSetConfig_of_notMem S z hi

/-- The canonical coordinate splitting isomorphism `splitSetMeasurableEquiv S` is measure-preserving
from `bernoulliProdMeasure p` onto the product of the restricted Bernoulli product measures on
$S$ and $S^c$. -/
theorem measurePreserving_splitSetMeasurableEquiv {ι : Type*} (p : ι → unitInterval) (S : Set ι) :
    MeasurePreserving (splitSetMeasurableEquiv S) (bernoulliProdMeasure p)
      ((bernoulliProdMeasure (fun i : S ↦ p i)).prod
        (bernoulliProdMeasure (fun i : (Sᶜ : Set ι) ↦ p i))) :=
  ⟨(splitSetMeasurableEquiv S).measurable,
    map_pair_domRestrict_bernoulliProdMeasure p disjoint_compl_right⟩

/-- Reindexing coordinates along `e : α ≃ ι` transports `bernoulliProdMeasure (p ∘ e)` to
`bernoulliProdMeasure p`. -/
theorem map_piCongrLeft_bernoulliProdMeasure {α ι : Type*} (p : ι → unitInterval) (e : α ≃ ι) :
    (bernoulliProdMeasure (fun a ↦ p (e a))).map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e) =
      bernoulliProdMeasure p := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  exact Measure.infinitePi_map_piCongrLeft (fun i ↦ bernoulliMeasure true false (p i)) e

/-- At parameter profile $0$, `bernoulliProdMeasure 0` is the Dirac mass at the all-`false`
configuration. -/
@[simp]
theorem bernoulliProdMeasure_zero {ι : Type*} :
    bernoulliProdMeasure (0 : ι → unitInterval) = Measure.dirac (fun _ ↦ false) := by
  simp [bernoulliProdMeasure_def]

/-- At parameter profile $1$, `bernoulliProdMeasure 1` is the Dirac mass at the all-`true`
configuration. -/
@[simp]
theorem bernoulliProdMeasure_one {ι : Type*} :
    bernoulliProdMeasure (1 : ι → unitInterval) = Measure.dirac (fun _ ↦ true) := by
  simp [bernoulliProdMeasure_def]

/-- At density $0$, `bernoulliHomMeasure ι 0` is the Dirac mass at the all-`false`
configuration. -/
@[simp]
theorem bernoulliHomMeasure_zero (ι : Type*) :
    bernoulliHomMeasure ι 0 = Measure.dirac (fun _ ↦ false) := by
  rw [bernoulliHomMeasure_def]; exact bernoulliProdMeasure_zero

/-- At density $1$, `bernoulliHomMeasure ι 1` is the Dirac mass at the all-`true`
configuration. -/
@[simp]
theorem bernoulliHomMeasure_one (ι : Type*) :
    bernoulliHomMeasure ι 1 = Measure.dirac (fun _ ↦ true) := by
  rw [bernoulliHomMeasure_def]; exact bernoulliProdMeasure_one

/-- Spin-flip duality: pushing `bernoulliProdMeasure p` forward by `flipConfig` yields the
Bernoulli product measure with complementary parameters $1 - p_i$. -/
theorem map_flipConfig_bernoulliProdMeasure {ι : Type*} (p : ι → unitInterval) :
    (bernoulliProdMeasure p).map flipConfig =
      bernoulliProdMeasure (fun i ↦ unitInterval.symm (p i)) := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  refine (Measure.infinitePi_map_pi _ (f := fun _ : ι ↦ Bool.not)
    (fun _ ↦ measurable_of_countable _)).trans ?_
  congr 1 with i
  rw [map_bernoulliMeasure' true false (measurable_of_countable _) (p i)]
  simp [bernoulliMeasure_def, add_comm]

/-- Spin-flip duality for homogeneous Bernoulli product measures. -/
theorem map_flipConfig_bernoulliHomMeasure (ι : Type*) (p : unitInterval) :
    (bernoulliHomMeasure ι p).map flipConfig = bernoulliHomMeasure ι (unitInterval.symm p) := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
  exact map_flipConfig_bernoulliProdMeasure (fun _ ↦ p)

/-- Measurable isomorphism $\Psi_\iota : (\iota \to \mathrm{Bool}) \simeq_{\mathrm{m}}
\mathcal{P}(\iota)$ sending each configuration $\omega$ to its set $\{i \in \iota \mid \omega_i\}$
of open coordinates. -/
noncomputable def trueSetMeasurableEquiv (ι : Type*) : (ι → Bool) ≃ᵐ Set ι :=
  (MeasurableEquiv.piCongrRight fun _ : ι ↦
    ({ toFun := fun b : Bool ↦ b = true
       invFun := fun q : Prop ↦ @decide q (Classical.propDecidable q)
       left_inv := fun b ↦ by cases b <;> simp
       right_inv := fun q ↦ by by_cases hq : q <;> simp [hq]
       measurable_toFun := measurable_of_countable _
       measurable_invFun := measurable_of_countable _ } : Bool ≃ᵐ Prop)).trans
    MeasurableEquiv.setOfPred

/-- Definitional evaluation of `trueSetMeasurableEquiv`. -/
@[simp, grind =]
theorem trueSetMeasurableEquiv_apply (ι : Type*) (ω : ι → Bool) :
    trueSetMeasurableEquiv ι ω = {i : ι | ω i = true} := rfl

/-- Coordinate $i$ of `(trueSetMeasurableEquiv ι).symm U` is `true` iff $i \in U$. -/
@[simp, grind =]
theorem trueSetMeasurableEquiv_symm_apply_eq_true (ι : Type*) (U : Set ι) (i : ι) :
    (trueSetMeasurableEquiv ι).symm U i = true ↔ i ∈ U := by
  by_cases hi : i ∈ U <;> simp [trueSetMeasurableEquiv, MeasurableEquiv.piCongrRight, hi]

/-- Pushing `bernoulliHomMeasure ι p` forward along $\omega \mapsto \{i \in \iota \mid \omega_i\}$
yields Mathlib's `setBer(Set.univ, p)`. -/
theorem map_trueSet_bernoulliHomMeasure_eq_setBernoulli (ι : Type*) (p : unitInterval) :
    (bernoulliHomMeasure ι p).map (fun ω ↦ {i : ι | ω i = true}) = setBer(Set.univ, p) := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, setBernoulli_eq_map]
  have hcomp : (fun ω : ι → Bool ↦ {i : ι | ω i = true}) =
      (fun q : ι → Prop ↦ {i : ι | q i}) ∘ (fun ω : ι → Bool ↦ fun i : ι ↦ ω i = true) := rfl
  have hm1 : Measurable (fun q : ι → Prop ↦ {i : ι | q i}) := MeasurableEquiv.setOfPred.measurable
  have hm2 : Measurable (fun ω : ι → Bool ↦ fun i : ι ↦ ω i = true) :=
    Measurable.of_eval fun i ↦ (measurable_of_countable (· = true)).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map hm1 hm2,
    Measure.infinitePi_map_pi _ (fun _ : ι ↦ measurable_of_countable (· = true))]
  congr 2 with i
  rw [map_bernoulliMeasure' true false (measurable_of_countable _) p]
  simp

/-- Pushing `bernoulliHomMeasure ι p` forward along the measurable isomorphism
`trueSetMeasurableEquiv ι` yields `setBer(Set.univ, p)`. -/
@[simp]
theorem map_trueSetMeasurableEquiv_bernoulliHomMeasure (ι : Type*) (p : unitInterval) :
    (bernoulliHomMeasure ι p).map (trueSetMeasurableEquiv ι) = setBer(Set.univ, p) :=
  map_trueSet_bernoulliHomMeasure_eq_setBernoulli ι p

/-- Over any finite index set $\iota$, the product $\sigma$-algebra on $\iota \to \mathrm{Bool}$ is
the discrete (power-set) $\sigma$-algebra $\top$. -/
theorem measurableSpace_pi_bool_eq_top {ι : Type*} [Finite ι] :
    (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)

/-- Over a finite index set, `bernoulliProdMeasure p` coincides with `Measure.pi`. -/
theorem bernoulliProdMeasure_eq_pi {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    bernoulliProdMeasure p = Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) := by
  rw [bernoulliProdMeasure_def]; exact Measure.infinitePi_eq_pi _

/-- Over a finite index set, the `ℝ≥0∞` singleton mass of $\omega$ factors across coordinates. -/
@[simp]
theorem bernoulliProdMeasure_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (ω : ι → Bool) :
    bernoulliProdMeasure p {ω} =
      ∏ i, if ω i then (toNNReal (p i) : ℝ≥0∞) else (toNNReal (σ (p i)) : ℝ≥0∞) := by
  rw [bernoulliProdMeasure_def, Measure.infinitePi_singleton_of_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ω i <;> simp

/-- Over a finite index set, the real probability of a configuration $\omega$ factors as
$\prod_{i \in \iota} p_i^{\mathbf{1}_{\omega_i}} (1 - p_i)^{\mathbf{1}_{\neg \omega_i}}$. -/
@[simp]
theorem bernoulliProdMeasure_real_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (ω : ι → Bool) :
    (bernoulliProdMeasure p).real {ω} =
      ∏ i, if ω i then (p i : ℝ) else 1 - (p i : ℝ) := by
  rw [measureReal_def, bernoulliProdMeasure_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ω i <;> simp

/-- Over a finite index set, the real probability of $\omega$ equals
$\prod_{i \in \iota} p_i^{\omega(i)} (1 - p_i)^{1 - \omega(i)}$ under $0^0 = 1$. -/
theorem bernoulliProdMeasure_real_singleton_pow {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (ω : ι → Bool) :
    (bernoulliProdMeasure p).real {ω} =
      ∏ i, (p i : ℝ) ^ (ω i).toNat * (1 - (p i : ℝ)) ^ (1 - (ω i).toNat) := by
  rw [bernoulliProdMeasure_real_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ω i <;> simp

/-- Finite-volume probability expansion of any event $A \subseteq (\iota \to \mathrm{Bool})$. -/
theorem bernoulliProdMeasure_real_apply {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (A : Set (ι → Bool)) :
    (bernoulliProdMeasure p).real A =
      ∑' ω : ι → Bool, A.indicator (fun ω ↦ ∏ i, if ω i then (p i : ℝ) else 1 - (p i : ℝ)) ω := by
  classical
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  rw [tsum_fintype]
  have hU : A = ⋃ ω ∈ A.toFinset, ({ω} : Set (ι → Bool)) := by ext ω; simp
  nth_rw 1 [hU]
  rw [measureReal_biUnion_finset
    (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun ω _ ↦ measurableSet_singleton ω)]
  simp_rw [bernoulliProdMeasure_real_singleton]
  rw [← Finset.sum_indicator_subset _ A.toFinset.subset_univ]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Finite-volume `Finset` probability formula
$\mathbb{P}_p(A) = \sum_{\omega \in A} \prod_{i \in \iota} p_i^{\omega(i)}
(1 - p_i)^{1 - \omega(i)}$. -/
theorem bernoulliProdMeasure_real_apply_finset {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (A : Finset (ι → Bool)) :
    (bernoulliProdMeasure p).real (A : Set (ι → Bool)) =
      ∑ ω ∈ A, ∏ i, (p i : ℝ) ^ (ω i).toNat * (1 - (p i : ℝ)) ^ (1 - (ω i).toNat) := by
  have hU : (A : Set (ι → Bool)) = ⋃ ω ∈ A, ({ω} : Set (ι → Bool)) := by ext ω; simp
  rw [hU, measureReal_biUnion_finset
    (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun ω _ ↦ measurableSet_singleton ω)]
  exact Finset.sum_congr rfl fun ω _ ↦ bernoulliProdMeasure_real_singleton_pow p ω

/-- Finite-volume expectation formula under `bernoulliProdMeasure p`. -/
theorem integral_bernoulliProdMeasure_fintype {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (f : (ι → Bool) → ℝ) :
    ∫ ω, f ω ∂bernoulliProdMeasure p =
      ∑' ω : ι → Bool, (∏ i, if ω i then (p i : ℝ) else 1 - (p i : ℝ)) * f ω := by
  rw [integral_countable Integrable.of_finite]
  congr 1 with ω
  rw [smul_eq_mul, bernoulliProdMeasure_real_singleton]

/-- **Finite-modification zero–one law** (`ℝ≥0∞`-valued): over an arbitrary index set $\iota$, any
measurable event $A \subseteq (\iota \to \mathrm{Bool})$ invariant under single-coordinate updates
`setCoord` has probability $0$ or $1$ under `bernoulliProdMeasure p`. -/
theorem bernoulliProdMeasure_eq_zero_or_one_of_setCoord_invariant {ι : Type*}
    (p : ι → unitInterval) {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ ω i b, setCoord ω i b ∈ A ↔ ω ∈ A) :
    bernoulliProdMeasure p A = 0 ∨ bernoulliProdMeasure p A = 1 := by
  classical
  let projCompl : Finset ι → (ι → Bool) → (ι → Bool) :=
    fun S ω i ↦ if i ∈ S then false else ω i
  have hproj_mem : ∀ (S : Finset ι) (ω : ι → Bool), projCompl S ω ∈ A ↔ ω ∈ A := by
    intro S
    induction S using Finset.induction with
    | empty => intro ω; simp [projCompl]
    | insert a s ha ih =>
      intro ω
      have hstep : projCompl (insert a s) ω = setCoord (projCompl s ω) a false := by
        ext j
        by_cases hja : j = a
        · subst hja; simp [projCompl]
        · rw [setCoord_of_ne _ false hja]; simp [projCompl, hja]
      rw [hstep, hinv, ih]
  let Z : ι → (ι → Bool) → Bool := fun i ω ↦ ω i
  have hA_compl : ∀ S : Finset ι,
      MeasurableSet[TauCeti.Probability.blockSigma Z (S : Set ι)ᶜ] A := by
    intro S
    have hpre : A = projCompl S ⁻¹' A := by ext ω; exact (hproj_mem S ω).symm
    have hmeas : Measurable[TauCeti.Probability.blockSigma Z (S : Set ι)ᶜ] (projCompl S) := by
      refine @Measurable.of_eval (ι → Bool) _ _
        (TauCeti.Probability.blockSigma Z (S : Set ι)ᶜ) _ (projCompl S) fun i ↦ ?_
      by_cases hi : i ∈ S
      · have hconst : (fun ω : ι → Bool ↦ projCompl S ω i) = fun _ ↦ false := by
          ext ω; simp [projCompl, hi]
        rw [hconst]; exact measurable_const
      · have hid : (fun ω : ι → Bool ↦ projCompl S ω i) = Z i := by
          ext ω; simp [projCompl, hi, Z]
        rw [hid]; exact TauCeti.Probability.measurable_blockSigma_of_mem hi
    rw [hpre]; exact hmeas hA
  have hmA_le : MeasurableSpace.generateFrom {A} ≤ MeasurableSpace.pi :=
    MeasurableSpace.generateFrom_singleton_le hA
  have hind_finset : ∀ S : Finset ι,
      Indep (TauCeti.Probability.blockSigma Z (S : Set ι)) (MeasurableSpace.generateFrom {A})
        (bernoulliProdMeasure p) := fun S ↦
    indep_of_indep_of_le_right
      (TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_eval_bernoulliProdMeasure p)
        (fun i ↦ measurable_pi_apply i) disjoint_compl_right (S := (S : Set ι)))
      (MeasurableSpace.generateFrom_singleton_le (hA_compl S))
  have hdir : Directed (· ≤ ·) (fun S : Finset ι ↦ TauCeti.Probability.blockSigma Z (S : Set ι)) :=
    fun S₁ S₂ ↦ ⟨S₁ ∪ S₂, TauCeti.Probability.blockSigma_mono (by simp),
      TauCeti.Probability.blockSigma_mono (by simp)⟩
  have hind_sup := indep_iSup_of_directed_le hind_finset
    (fun S ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) hmA_le hdir
  have hsup_eq : (⨆ S : Finset ι, TauCeti.Probability.blockSigma Z (S : Set ι)) =
      MeasurableSpace.pi := by
    refine le_antisymm
      (iSup_le fun S ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i)
      (iSup_le fun i ↦ ?_)
    have hi_mem : i ∈ (({i} : Finset ι) : Set ι) := by simp
    exact ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) hi_mem).comap_le).trans
      (le_iSup (fun S : Finset ι ↦ TauCeti.Probability.blockSigma Z (S : Set ι)) {i})
  rw [hsup_eq] at hind_sup
  exact measure_eq_zero_or_one_of_indep_self (indep_of_indep_of_le_left hind_sup hmA_le)
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton A))

/-- **Finite-modification zero–one law** (`ℝ`-valued): over an arbitrary index set $\iota$, any
measurable `setCoord`-invariant event $A \subseteq (\iota \to \mathrm{Bool})$ has real probability
$0$ or $1$ under `bernoulliProdMeasure p`. -/
theorem bernoulliProdMeasure_real_eq_zero_or_one_of_setCoord_invariant {ι : Type*}
    (p : ι → unitInterval) {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ ω i b, setCoord ω i b ∈ A ↔ ω ∈ A) :
    (bernoulliProdMeasure p).real A = 0 ∨ (bernoulliProdMeasure p).real A = 1 := by
  rcases bernoulliProdMeasure_eq_zero_or_one_of_setCoord_invariant p hA hinv with h | h <;>
    simp [measureReal_def, h]

/-- Non-vacuity witness on `ℕ → Bool`: the nontrivial tail event of eventually-true sequences is
proper, nonempty, measurable, and `setCoord`-invariant. -/
theorem exists_nontrivial_setCoord_invariant_event :
    ∃ A : Set (ℕ → Bool), A.Nonempty ∧ Aᶜ.Nonempty ∧ MeasurableSet A ∧
      ∀ ω i b, setCoord ω i b ∈ A ↔ ω ∈ A := by
  let A : Set (ℕ → Bool) := ⋃ N : ℕ, ⋂ n ≥ N, {ω | ω n = true}
  refine ⟨A, ⟨fun _ ↦ true, Set.mem_iUnion.mpr ⟨0, Set.mem_iInter₂.mpr fun _ _ ↦ rfl⟩⟩,
    ⟨fun _ ↦ false, fun h ↦ ?_⟩, ?_, fun ω i b ↦ ?_⟩
  · rcases Set.mem_iUnion.mp h with ⟨N, hN⟩
    exact Bool.false_ne_true (Set.mem_iInter₂.mp hN N le_rfl)
  · exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply n)
  · simp only [A, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨max N (i + 1), fun n hn ↦ ?_⟩,
      fun ⟨N, hN⟩ ↦ ⟨max N (i + 1), fun n hn ↦ ?_⟩⟩
    · have hni : n ≠ i := (lt_of_lt_of_le (Nat.lt_succ_self i) (le_of_max_le_right hn)).ne'
      rw [← setCoord_of_ne ω b hni]
      exact hN n (le_of_max_le_left hn)
    · have hni : n ≠ i := (lt_of_lt_of_le (Nat.lt_succ_self i) (le_of_max_le_right hn)).ne'
      rw [setCoord_of_ne ω b hni]
      exact hN n (le_of_max_le_left hn)

/-- Negative sharpness witness on `Fin 2 → Bool`: a coordinate cylinder event is measurable but not
`setCoord`-invariant and takes intermediate probability $1/2 \notin \{0, 1\}$ at $p = 1/2$. -/
theorem exists_nontrivial_non_setCoord_invariant_event :
    ∃ (p : Fin 2 → unitInterval) (A : Set (Fin 2 → Bool)),
      MeasurableSet A ∧ ¬(∀ ω i b, setCoord ω i b ∈ A ↔ ω ∈ A) ∧
      (bernoulliProdMeasure p).real A ≠ 0 ∧ (bernoulliProdMeasure p).real A ≠ 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun _ ↦ half, {ω | ω 0 = true},
    (measurableSet_singleton true).preimage (measurable_pi_apply 0), fun hinv ↦ ?_, ?_, ?_⟩
  · have h := (hinv (fun _ ↦ true) 0 false).mpr rfl
    simp at h
  · rw [bernoulliProdMeasure_real_eval_true]; simp [half]
  · rw [bernoulliProdMeasure_real_eval_true]; norm_num [half]

end MarginalsAndZeroOne

end ProbabilityTheory
