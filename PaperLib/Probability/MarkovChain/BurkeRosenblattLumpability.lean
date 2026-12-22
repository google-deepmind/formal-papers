module

public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Probability.MarkovChain.AggregatedMarkov

/-!
# Burke–Rosenblatt Lumpability for Aggregated Markov Chains

This module develops Burke and Rosenblatt's (1958) one-step lumpability criterion for aggregated
Markov chains $Y_n = f(Z_n)$ on countable discrete target spaces, covering:

* `ProbabilityTheory.IsBurkeRosenblattLumpable`: one-step fiber invariance of
  $(P z).\mathrm{map}\ f$.
* Conditional-probability equivalence chains
  $\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))
  = \mathbb{P}(Y_{n+1} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$
  both for homogeneous Markov chains (`burke_rosenblatt_cond_eq_chain`) and time-inhomogeneous
  chains / time-indexed reachable-support lumpability (`burke_rosenblatt_inhomog_cond_eq_chain`).
* `ProbabilityTheory.sectionMap`, `ProbabilityTheory.lumpedKernel`: canonical homogeneous lumped
  transition kernel on countable discrete target spaces and Markovianity of $Y_n = f(Z_n)$
  (`burke_rosenblatt_aggregated_markov`, `isMarkovChain_aggregated_of_burke_rosenblatt`,
  `isMarkovChain_aggregated_of_cond_eq`).
* `ProbabilityTheory.stepLumpedKernel`, `inhomogMarkovLaw_aggregatedPath_of_reachable`,
  `markovChainLaw_aggregatedPath_inhomog_of_reachable`,
  `condExp_indicator_succ_aggregated_of_reachable`: time-inhomogeneous Markov path-law and
  conditional-expectation theorem under reachable-state one-step lumpability.
* `ProbabilityTheory.inhomogLumpableInit`, `inhomogLumpableKernel`, `inhomogLumpableProj`:
  3-state witness showing that the aggregated chain of a homogeneous Markov chain satisfying the
  reachable-state Burke–Rosenblatt condition can be genuinely time-inhomogeneous Markov.

## References

* Fangyuan Lin, *Applications of the Theory of Aggregated Markov Processes in Stochastic
  Learning Theory*, arXiv:2311.01476 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

section DefinitionAndCondEq

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- The one-step lumpability criterion of Burke and Rosenblatt (1958): for any $z, z' \in S_Z$ in
the same fiber of $f$ ($f(z) = f(z')$), $(P\ z).\mathrm{map}\ f = (P\ z').\mathrm{map}\ f$. -/
def IsBurkeRosenblattLumpable (P : Kernel S_Z S_Z) (f : S_Z → S_Y) : Prop :=
  ∀ z z' : S_Z, f z = f z' → (P z).map f = (P z').map f

/-- Explicit formula for `IsBurkeRosenblattLumpable`. -/
theorem isBurkeRosenblattLumpable_def (P : Kernel S_Z S_Z) (f : S_Z → S_Y) :
    IsBurkeRosenblattLumpable P f =
      (∀ z z' : S_Z, f z = f z' → (P z).map f = (P z').map f) := by rfl

/-- Unfolding equivalence for `IsBurkeRosenblattLumpable`. -/
@[simp]
theorem isBurkeRosenblattLumpable_iff (P : Kernel S_Z S_Z) (f : S_Z → S_Y) :
    IsBurkeRosenblattLumpable P f ↔
      ∀ z z' : S_Z, f z = f z' → (P z).map f = (P z').map f :=
  Iff.rfl

/-- For measurable $f : S_Z \to S_Y$, Burke–Rosenblatt lumpability is equivalent to
$P(z, f^{-1}(B)) = P(z', f^{-1}(B))$ for all $z, z'$ with $f(z) = f(z')$ and measurable $B$. -/
theorem isBurkeRosenblattLumpable_iff_forall_measurableSet {P : Kernel S_Z S_Z} {f : S_Z → S_Y}
    (hf : Measurable f) :
    IsBurkeRosenblattLumpable P f ↔
      ∀ z z' : S_Z, f z = f z' → ∀ B : Set S_Y, MeasurableSet B →
        P z (f ⁻¹' B) = P z' (f ⁻¹' B) := by
  refine ⟨fun h z z' hzz' B hB ↦ ?_, fun h z z' hzz' ↦ ?_⟩
  · have hmap := congrArg (fun μ : Measure S_Y ↦ μ B) (h z z' hzz')
    simpa only [Measure.map_apply hf hB] using hmap
  · ext B hB; simpa only [Measure.map_apply hf hB] using h z z' hzz' B hB

/-- On a countable discrete target space $S_Y$, Burke–Rosenblatt lumpability is equivalent to
$P(z, f^{-1}(\{y\})) = P(z', f^{-1}(\{y\}))$ for all singletons $\{y\}$. -/
theorem isBurkeRosenblattLumpable_iff_singleton [Countable S_Y] [MeasurableSingletonClass S_Y]
    {P : Kernel S_Z S_Z} {f : S_Z → S_Y} (hf : Measurable f) :
    IsBurkeRosenblattLumpable P f ↔
      ∀ z z' : S_Z, f z = f z' → ∀ y : S_Y, P z (f ⁻¹' {y}) = P z' (f ⁻¹' {y}) := by
  refine ⟨fun h z z' hzz' y ↦ ?_, fun h z z' hzz' ↦ ?_⟩
  · exact (isBurkeRosenblattLumpable_iff_forall_measurableSet hf).1 h z z' hzz' {y}
      (measurableSet_singleton y)
  · refine Measure.ext_of_singleton fun y ↦ ?_
    simpa only [Measure.map_apply hf (measurableSet_singleton y)] using h z z' hzz' y

omit [MeasurableSpace S_Z] [MeasurableSpace S_Y] in
/-- The event $\{Y_n = f(z)\}$ coincides with $\{Z_n \in f^{-1}(\{f(z)\})\}$. -/
theorem setOf_comp_eq_preimage_singleton (f : S_Z → S_Y) (n : ℕ) (z : S_Z) :
    {ω : ℕ → S_Z | f (ω n) = f z} = {ω : ℕ → S_Z | ω n ∈ f ⁻¹' {f z}} := rfl

omit [MeasurableSpace S_Y] in
/-- Conditioning `markovChainLaw ν P` on $\{Y_n = f(z)\}$ equals conditioning on
$\{Z_n \in f^{-1}(\{f(z)\})\}$. -/
theorem cond_aggregated_eq_cond_preimage_fiber (ν : Measure S_Z) (P : Kernel S_Z S_Z)
    [IsMarkovKernel P] (f : S_Z → S_Y) (n : ℕ) (z : S_Z) :
    (markovChainLaw ν P)[| {ω | f (ω n) = f z}] =
      (markovChainLaw ν P)[| {ω | ω n ∈ f ⁻¹' {f z}}] := rfl

private theorem measurableSet_piLE_fiber [MeasurableSingletonClass S_Y] {f : S_Z → S_Y}
    (hf : Measurable f) (n : ℕ) (z : S_Z) :
    MeasurableSet[Filtration.piLE n] {ω : ℕ → S_Z | f (ω n) = f z} :=
  (measurableSet_singleton (f z)).preimage (hf.comp (Filtration.adapted_piLE n))

private theorem measurableSet_fiber [MeasurableSingletonClass S_Y] {f : S_Z → S_Y}
    (hf : Measurable f) (n : ℕ) (z : S_Z) :
    MeasurableSet {ω : ℕ → S_Z | f (ω n) = f z} :=
  Filtration.le Filtration.piLE n _ (measurableSet_piLE_fiber hf n z)

private theorem measurableSet_piLE_singleton [MeasurableSingletonClass S_Z] (n : ℕ) (z : S_Z) :
    MeasurableSet[Filtration.piLE n] {ω : ℕ → S_Z | ω n = z} :=
  (measurableSet_singleton z).preimage (Filtration.adapted_piLE n)

private theorem measurableSet_eval_singleton [MeasurableSingletonClass S_Z] (n : ℕ) (z : S_Z) :
    MeasurableSet {ω : ℕ → S_Z | ω n = z} :=
  Filtration.le Filtration.piLE n _ (measurableSet_piLE_singleton n z)

/-- Under Burke–Rosenblatt lumpability, the joint probability of $\{Y_n = f(z)\}$ and
$\{Y_{n+1} \in B\}$ factors as $\mathbb{P}(Y_n = f(z)) \cdot P(z, f^{-1}(B))$. -/
theorem markovChainLaw_inter_fiber_preimage_succ [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [SFinite ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f)
    (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B) :
    markovChainLaw ν P ({ω | f (ω n) = f z} ∩ {ω | f (ω (n + 1)) ∈ B}) =
      markovChainLaw ν P {ω | f (ω n) = f z} * P z (f ⁻¹' B) := by
  have hinter : {ω : ℕ → S_Z | f (ω (n + 1)) ∈ B} =
      (fun ω : ℕ → S_Z ↦ ω (n + 1)) ⁻¹' (f ⁻¹' B) := rfl
  rw [hinter, Measure.markovChainLaw_inter_preimage_eval_add ν P n 1
    (measurableSet_piLE_fiber hf n z) (hf hB), pow_one]
  have hcongr : ∀ ω ∈ {ω : ℕ → S_Z | f (ω n) = f z}, P (ω n) (f ⁻¹' B) = P z (f ⁻¹' B) :=
    fun ω hω ↦ (isBurkeRosenblattLumpable_iff_forall_measurableSet hf).1 hP (ω n) z hω B hB
  rw [setLIntegral_congr_fun (measurableSet_fiber hf n z) hcongr, setLIntegral_const, mul_comm]

/-- For any Markov chain with measurable singletons on $S_Z$, the joint probability of
$\{Z_n = z\}$ and $\{Y_{n+1} \in B\}$ factors as $\mathbb{P}(Z_n = z) \cdot P(z, f^{-1}(B))$. -/
theorem markovChainLaw_inter_singleton_preimage_succ [MeasurableSingletonClass S_Z]
    (ν : Measure S_Z) [SFinite ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B) :
    markovChainLaw ν P ({ω | ω n = z} ∩ {ω | f (ω (n + 1)) ∈ B}) =
      markovChainLaw ν P {ω | ω n = z} * P z (f ⁻¹' B) := by
  have hinter : {ω : ℕ → S_Z | f (ω (n + 1)) ∈ B} =
      (fun ω : ℕ → S_Z ↦ ω (n + 1)) ⁻¹' (f ⁻¹' B) := rfl
  rw [hinter, Measure.markovChainLaw_inter_preimage_eval_add ν P n 1
    (measurableSet_piLE_singleton n z) (hf hB), pow_one]
  have hcongr : ∀ ω ∈ {ω : ℕ → S_Z | ω n = z}, P (ω n) (f ⁻¹' B) = P z (f ⁻¹' B) := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω; rw [hω]
  rw [setLIntegral_congr_fun (measurableSet_eval_singleton n z) hcongr,
    setLIntegral_const, mul_comm]

/-- Under Burke–Rosenblatt lumpability, whenever $\mathbb{P}(Y_n = f(z)) \neq 0$, the conditional
probability $\mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))$ equals $P(z, f^{-1}(B))$. -/
theorem cond_fiber_aggregated_succ_eq [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f)
    (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | f (ω n) = f z} ≠ 0) :
    ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} = P z (f ⁻¹' B) := by
  rw [ProbabilityTheory.cond_apply (measurableSet_fiber hf n z),
    markovChainLaw_inter_fiber_preimage_succ ν P hf hP n z hB,
    ENNReal.inv_mul_cancel_left hz (measure_ne_top _ _)]

/-- Under Burke–Rosenblatt lumpability, whenever $\mathbb{P}(Z_n \in f^{-1}(\{f(z)\})) \neq 0$, the
conditional probability $\mathbb{P}(Y_{n+1} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$ equals
$P(z, f^{-1}(B))$. -/
theorem cond_preimage_fiber_aggregated_succ_eq [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f)
    (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | ω n ∈ f ⁻¹' {f z}} ≠ 0) :
    ((markovChainLaw ν P)[| {ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + 1)) ∈ B} =
      P z (f ⁻¹' B) :=
  cond_fiber_aggregated_succ_eq ν P hf hP n z hB hz

/-- Whenever $\mathbb{P}(Z_n = z) \neq 0$, $\mathbb{P}(Y_{n+1} \in B \mid Z_n = z)$ equals
$P(z, f^{-1}(B))$. -/
theorem cond_singleton_aggregated_succ_eq [MeasurableSingletonClass S_Z]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | ω n = z} ≠ 0) :
    ((markovChainLaw ν P)[| {ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} = P z (f ⁻¹' B) := by
  rw [ProbabilityTheory.cond_apply (measurableSet_eval_singleton n z),
    markovChainLaw_inter_singleton_preimage_succ ν P hf n z hB,
    ENNReal.inv_mul_cancel_left hz (measure_ne_top _ _)]

/-- Under Burke–Rosenblatt lumpability, for any state $z \in S_Z$ with $\mathbb{P}(Z_n = z) \neq 0$
and any measurable event $B \subseteq S_Y$,
$\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))
  = \mathbb{P}(Y_{n+1} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$. -/
theorem burke_rosenblatt_cond_eq_chain [MeasurableSingletonClass S_Z] [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f)
    (n : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | ω n = z} ≠ 0) :
    ((markovChainLaw ν P)[| {ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} ∧
      ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + 1)) ∈ B} := by
  have hsub : {ω : ℕ → S_Z | ω n = z} ⊆ {ω : ℕ → S_Z | f (ω n) = f z} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]
  have hfz : markovChainLaw ν P {ω | f (ω n) = f z} ≠ 0 :=
    fun h0 ↦ hz (measure_mono_null hsub h0)
  refine ⟨?_, rfl⟩
  rw [cond_singleton_aggregated_succ_eq ν P hf n z hB hz,
    cond_fiber_aggregated_succ_eq ν P hf hP n z hB hfz]

/-- Converse to `burke_rosenblatt_cond_eq_chain`: if at some time $n \in \mathbb{N}$ every state
$z \in S_Z$ has $\mathbb{P}(Z_n = z) \neq 0$ and
$\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))$ for all
$z \in S_Z$ and measurable $B \subseteq S_Y$, then `IsBurkeRosenblattLumpable P f` holds. -/
theorem isBurkeRosenblattLumpable_of_cond_eq [MeasurableSingletonClass S_Z]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ)
    (hpos : ∀ z : S_Z, markovChainLaw ν P {ω | ω n = z} ≠ 0)
    (hcond : ∀ (z : S_Z) (B : Set S_Y), MeasurableSet B →
      ((markovChainLaw ν P)[| {ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B}) :
    IsBurkeRosenblattLumpable P f := by
  refine (isBurkeRosenblattLumpable_iff_forall_measurableSet hf).2 fun z z' hzz' B hB ↦ ?_
  rw [← cond_singleton_aggregated_succ_eq ν P hf n z hB (hpos z),
    ← cond_singleton_aggregated_succ_eq ν P hf n z' hB (hpos z'),
    hcond z B hB, hcond z' B hB, hzz']

end DefinitionAndCondEq

section HomogeneousTheorem

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- A choice function selecting a representative state in the fiber $f^{-1}(\{y\})$ whenever
nonempty, and an arbitrary default element of $S_Z$ otherwise. -/
def sectionMap [Nonempty S_Z] (f : S_Z → S_Y) (y : S_Y) : S_Z := by
  classical
  exact if h : ∃ z, f z = y then Classical.choose h else Classical.arbitrary S_Z

/-- Any function out of a countable measurable space with measurable singletons is measurable; in
particular `sectionMap f : S_Y → S_Z` is measurable. -/
theorem measurable_sectionMap [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (f : S_Z → S_Y) : Measurable (sectionMap f) :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

omit [MeasurableSpace S_Z] [MeasurableSpace S_Y] in
/-- On the range of $f$, `sectionMap f` is a right inverse to $f$: $f(\sigma(f(z))) = f(z)$. -/
theorem apply_sectionMap_apply [Nonempty S_Z] (f : S_Z → S_Y) (z : S_Z) :
    f (sectionMap f (f z)) = f z := by
  classical
  unfold sectionMap
  split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h ⟨z, rfl⟩)

/-- The canonical lumped transition kernel on a countable discrete target space $S_Y$ induced by
a transition kernel $P$ on $S_Z$ and an aggregating function $f : S_Z \to S_Y$. -/
def lumpedKernel [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (P : Kernel S_Z S_Z) (f : S_Z → S_Y) (_hf : Measurable f) : Kernel S_Y S_Y :=
  (P.comap (sectionMap f) (measurable_sectionMap f)).map f

/-- Explicit formula for `lumpedKernel`. -/
theorem lumpedKernel_def [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (P : Kernel S_Z S_Z) (f : S_Z → S_Y) (hf : Measurable f) :
    lumpedKernel P f hf = (P.comap (sectionMap f) (measurable_sectionMap f)).map f := by rfl

instance instIsMarkovKernelLumpedKernel [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) :
    IsMarkovKernel (lumpedKernel P f hf) :=
  Kernel.IsMarkovKernel.map _ hf

/-- Evaluating `lumpedKernel P f hf` at $y \in S_Y$ gives the pushforward of $P(\sigma(y), \cdot)$
along $f$. -/
@[simp]
theorem lumpedKernel_apply [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (P : Kernel S_Z S_Z) {f : S_Z → S_Y} (hf : Measurable f) (y : S_Y) :
    lumpedKernel P f hf y = (P (sectionMap f y)).map f := by
  rw [lumpedKernel, Kernel.map_apply _ hf, Kernel.comap_apply]

/-- If $P$ is Burke–Rosenblatt lumpable with respect to $f : S_Z \to S_Y$, then $f$ intertwines $P$
and `lumpedKernel P f hf`. -/
theorem map_eq_lumpedKernel_of_isBurkeRosenblattLumpable [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] {P : Kernel S_Z S_Z} {f : S_Z → S_Y}
    (hf : Measurable f) (hP : IsBurkeRosenblattLumpable P f) (z : S_Z) :
    (P z).map f = lumpedKernel P f hf (f z) := by
  rw [lumpedKernel_apply P hf]
  exact hP z (sectionMap f (f z)) (apply_sectionMap_apply f z).symm

/-- **Burke and Rosenblatt's lumpability theorem (path-law form).** If $P$ is Burke–Rosenblatt
lumpable with respect to a measurable map $f : S_Z \to S_Y$ into a countable space $S_Y$ with
measurable singletons, then $Y_n = f(Z_n)$ has path law
`markovChainLaw (ν.map f) (lumpedKernel P f hf)`. -/
theorem burke_rosenblatt_aggregated_markov [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    (hP : IsBurkeRosenblattLumpable P f) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (lumpedKernel P f hf) := by
  have happ : aggregatedPath f = fun ω n ↦ f (ω n) := funext (aggregatedPath_def f)
  rw [aggregatedChainLaw_def, happ]
  exact Measure.markovChainLaw_map_comp ν P (lumpedKernel P f hf) hf
    (map_eq_lumpedKernel_of_isBurkeRosenblattLumpable hf hP)

/-- **Burke and Rosenblatt's lumpability theorem (filtered process form).** Under
`IsBurkeRosenblattLumpable P f`, $Y_n(\omega) = f(\omega(n))$ is a Markov chain with transition
kernel `lumpedKernel P f hf` relative to `aggregatedFiltration f hf`. -/
theorem isMarkovChain_aggregated_of_burke_rosenblatt [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    (hP : IsBurkeRosenblattLumpable P f) :
    IsMarkovChain (aggregatedFiltration f hf) (fun n (ω : ℕ → S_Z) ↦ f (ω n))
      (lumpedKernel P f hf) (markovChainLaw ν P) :=
  isMarkovChain_aggregatedFiltration_of_map_eq ν P (lumpedKernel P f hf) hf
    (map_eq_lumpedKernel_of_isBurkeRosenblattLumpable hf hP)

/-- Under `IsBurkeRosenblattLumpable P f`, $Y_n(\omega) = f(\omega(n))$ is also a Markov chain with
transition kernel `lumpedKernel P f hf` relative to `Filtration.piLE`. -/
theorem isMarkovChain_piLE_of_burke_rosenblatt [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    (hP : IsBurkeRosenblattLumpable P f) :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → S_Z) ↦ f (ω n))
      (lumpedKernel P f hf) (markovChainLaw ν P) :=
  isMarkovChain_piLE_of_map_eq ν P (lumpedKernel P f hf) hf
    (map_eq_lumpedKernel_of_isBurkeRosenblattLumpable hf hP)

/-- **Burke and Rosenblatt's theorem from the conditional-probability hypothesis (path-law form).**
If at some time $n \in \mathbb{N}$ every state $z \in S_Z$ has $\mathbb{P}(Z_n = z) \neq 0$ and
$\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))$ for all
$z$ and measurable $B$, then $Y_k = f(Z_k)$ has path law
`markovChainLaw (ν.map f) (lumpedKernel P f hf)`. -/
theorem burke_rosenblatt_aggregated_markov_of_cond_eq [Nonempty S_Z] [MeasurableSingletonClass S_Z]
    [Countable S_Y] [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ)
    (hpos : ∀ z : S_Z, markovChainLaw ν P {ω | ω n = z} ≠ 0)
    (hcond : ∀ (z : S_Z) (B : Set S_Y), MeasurableSet B →
      ((markovChainLaw ν P)[| {ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B}) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (lumpedKernel P f hf) :=
  burke_rosenblatt_aggregated_markov ν P hf
    (isBurkeRosenblattLumpable_of_cond_eq ν P hf n hpos hcond)

/-- **Burke and Rosenblatt's theorem from the conditional-probability hypothesis (filtered process
form).** If at some time $n \in \mathbb{N}$ every state $z \in S_Z$ has $\mathbb{P}(Z_n = z) \neq 0$
and $\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))$ for all
$z$ and measurable $B$, then $Y_k(\omega) = f(\omega(k))$ is a Markov chain relative to
`aggregatedFiltration f hf`. -/
theorem isMarkovChain_aggregated_of_cond_eq [Nonempty S_Z] [MeasurableSingletonClass S_Z]
    [Countable S_Y] [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ)
    (hpos : ∀ z : S_Z, markovChainLaw ν P {ω | ω n = z} ≠ 0)
    (hcond : ∀ (z : S_Z) (B : Set S_Y), MeasurableSet B →
      ((markovChainLaw ν P)[| {ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B}) :
    IsMarkovChain (aggregatedFiltration f hf) (fun k (ω : ℕ → S_Z) ↦ f (ω k))
      (lumpedKernel P f hf) (markovChainLaw ν P) :=
  isMarkovChain_aggregated_of_burke_rosenblatt ν P hf
    (isBurkeRosenblattLumpable_of_cond_eq ν P hf n hpos hcond)

end HomogeneousTheorem

section TimeInhomogeneousTheorem

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- Reachable-state fiber section at time $n$: selects a state $z \in S_Z$ satisfying $f(z) = y$
and $\mu\{\omega \mid \omega_n = z\} \neq 0$ whenever one exists, and an arbitrary default
element otherwise. -/
def reachableSectionMap [Nonempty S_Z] (μ : Measure (ℕ → S_Z)) (n : ℕ) (f : S_Z → S_Y)
    (y : S_Y) : S_Z := by
  classical
  exact if h : ∃ z, f z = y ∧ μ {ω : ℕ → S_Z | ω n = z} ≠ 0 then
    Classical.choose h
  else
    Classical.arbitrary S_Z

/-- Any map out of a countable discrete space $S_Y$ is measurable; in particular
`reachableSectionMap μ n f` is measurable. -/
theorem measurable_reachableSectionMap [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (μ : Measure (ℕ → S_Z)) (n : ℕ) (f : S_Z → S_Y) :
    Measurable (reachableSectionMap μ n f) :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

/-- Time-indexed lumped transition kernel at step $n$ associated with a path measure $\mu$ and step
kernel sequence $\eta : \mathbb{N} \to \mathrm{Kernel}\ S_Z\ S_Z$. -/
def stepLumpedKernel [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (μ : Measure (ℕ → S_Z)) (η : ℕ → Kernel S_Z S_Z) (n : ℕ) (f : S_Z → S_Y)
    (_hf : Measurable f) : Kernel S_Y S_Y :=
  ((η n).comap (reachableSectionMap μ n f) (measurable_reachableSectionMap μ n f)).map f

instance instIsMarkovKernelStepLumpedKernel [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] (μ : Measure (ℕ → S_Z)) (η : ℕ → Kernel S_Z S_Z) (n : ℕ)
    [IsMarkovKernel (η n)] {f : S_Z → S_Y} (hf : Measurable f) :
    IsMarkovKernel (stepLumpedKernel μ η n f hf) :=
  Kernel.IsMarkovKernel.map _ hf

/-- Evaluating `stepLumpedKernel μ η n f hf` at $y \in S_Y$ pushes $\eta_n(\sigma_n(y), \cdot)$
forward along $f$. -/
@[simp]
theorem stepLumpedKernel_apply [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (μ : Measure (ℕ → S_Z)) (η : ℕ → Kernel S_Z S_Z) (n : ℕ) {f : S_Z → S_Y}
    (hf : Measurable f) (y : S_Y) :
    stepLumpedKernel μ η n f hf y = (η n (reachableSectionMap μ n f y)).map f := by
  rw [stepLumpedKernel, Kernel.map_apply _ hf, Kernel.comap_apply]

private theorem ae_reachable_coord [Countable S_Z] (μ : Measure (ℕ → S_Z)) (n : ℕ) :
    ∀ᵐ ω ∂μ, μ {ω' : ℕ → S_Z | ω' n = ω n} ≠ 0 := by
  let nullStates : Set S_Z := {z : S_Z | μ {ω' : ℕ → S_Z | ω' n = z} = 0}
  have hsub : {ω : ℕ → S_Z | ¬ μ {ω' : ℕ → S_Z | ω' n = ω n} ≠ 0} ⊆
      ⋃ z ∈ nullStates, {ω' : ℕ → S_Z | ω' n = z} := by
    intro ω hω
    refine Set.mem_iUnion₂.2 ⟨ω n, ?_, rfl⟩
    simpa [nullStates] using hω
  have hnull : μ (⋃ z ∈ nullStates, {ω' : ℕ → S_Z | ω' n = z}) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable nullStates)).2 fun z hz ↦ hz
  rw [ae_iff]
  exact measure_mono_null hsub hnull

private theorem stepLumpedKernel_ae_eq [Countable S_Z] [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] {μ : Measure (ℕ → S_Z)} {η : ℕ → Kernel S_Z S_Z}
    {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ)
    (hlump : ∀ z z' : S_Z, μ {ω | ω n = z} ≠ 0 → μ {ω | ω n = z'} ≠ 0 →
      f z = f z' → (η n z).map f = (η n z').map f) :
    ∀ᵐ ω ∂μ, (η n (ω n)).map f = stepLumpedKernel μ η n f hf (f (ω n)) := by
  filter_upwards [ae_reachable_coord μ n] with ω hreach
  classical
  rw [stepLumpedKernel_apply]
  have hex : ∃ z, f z = f (ω n) ∧ μ {ω' : ℕ → S_Z | ω' n = z} ≠ 0 := ⟨ω n, rfl, hreach⟩
  have hspec := Classical.choose_spec hex
  have hsec : reachableSectionMap μ n f (f (ω n)) = Classical.choose hex := by
    unfold reachableSectionMap; exact dite_eq_left hex
  rw [hsec]
  exact hlump (ω n) (Classical.choose hex) hreach hspec.2 hspec.1.symm

/-- **Inhomogeneous conditional-probability chain.** If a time-inhomogeneous Markov chain with law
`inhomogMarkovLaw ν η` satisfies one-step lumpability on reachable states at time $n$, then for
every reachable $z$ at time $n$ and measurable $B$,
$\mathbb{P}(Y_{n+1} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+1} \in B \mid Y_n = f(z))
  = \mathbb{P}(Y_{n+1} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$. -/
theorem burke_rosenblatt_inhomog_cond_eq_chain [Countable S_Z] [MeasurableSingletonClass S_Z]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (η : ℕ → Kernel S_Z S_Z) [∀ n, IsMarkovKernel (η n)] {f : S_Z → S_Y} (hf : Measurable f)
    (n : ℕ)
    (hlump : ∀ z z' : S_Z,
      inhomogMarkovLaw ν η {ω | ω n = z} ≠ 0 →
      inhomogMarkovLaw ν η {ω | ω n = z'} ≠ 0 →
      f z = f z' → (η n z).map f = (η n z').map f)
    (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : inhomogMarkovLaw ν η {ω | ω n = z} ≠ 0) :
    ((inhomogMarkovLaw ν η)[| {ω | ω n = z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((inhomogMarkovLaw ν η)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} ∧
      ((inhomogMarkovLaw ν η)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + 1)) ∈ B} =
        ((inhomogMarkovLaw ν η)[| {ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + 1)) ∈ B} := by
  let μ := inhomogMarkovLaw ν η
  have hsub : {ω : ℕ → S_Z | ω n = z} ⊆ {ω : ℕ → S_Z | f (ω n) = f z} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]
  have hfz : μ {ω | f (ω n) = f z} ≠ 0 := fun h0 ↦ hz (measure_mono_null hsub h0)
  have hpre : {ω : ℕ → S_Z | f (ω (n + 1)) ∈ B} =
      (fun ω : ℕ → S_Z ↦ ω (n + 1)) ⁻¹' (f ⁻¹' B) := rfl
  have hsing : μ ({ω | ω n = z} ∩ {ω | f (ω (n + 1)) ∈ B}) = μ {ω | ω n = z} * η n z (f ⁻¹' B) := by
    rw [hpre, inhomogMarkovLaw_inter_preimage_eval_succ ν η n (measurableSet_piLE_singleton n z)
      (hf hB)]
    have hcongr : ∀ ω ∈ {ω : ℕ → S_Z | ω n = z}, η n (ω n) (f ⁻¹' B) = η n z (f ⁻¹' B) := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω; rw [hω]
    rw [setLIntegral_congr_fun (measurableSet_eval_singleton n z) hcongr,
      setLIntegral_const, mul_comm]
  have hfib : μ ({ω | f (ω n) = f z} ∩ {ω | f (ω (n + 1)) ∈ B}) =
      μ {ω | f (ω n) = f z} * η n z (f ⁻¹' B) := by
    rw [hpre, inhomogMarkovLaw_inter_preimage_eval_succ ν η n (measurableSet_piLE_fiber hf n z)
      (hf hB)]
    have hae : ∀ᵐ ω ∂μ, ω ∈ {ω : ℕ → S_Z | f (ω n) = f z} →
        η n (ω n) (f ⁻¹' B) = η n z (f ⁻¹' B) := by
      filter_upwards [ae_reachable_coord μ n] with ω hreach hmem
      have hmap := congrArg (fun m : Measure S_Y ↦ m B) (hlump (ω n) z hreach hz hmem)
      simpa only [Measure.map_apply hf hB] using hmap
    rw [lintegral_congr_ae ((ae_restrict_iff' (measurableSet_fiber hf n z)).2 hae),
      setLIntegral_const, mul_comm]
  refine ⟨?_, rfl⟩
  rw [ProbabilityTheory.cond_apply (measurableSet_eval_singleton n z),
    ProbabilityTheory.cond_apply (measurableSet_fiber hf n z),
    hsing, hfib, ENNReal.inv_mul_cancel_left hz (measure_ne_top _ _),
    ENNReal.inv_mul_cancel_left hfz (measure_ne_top _ _)]

/-- **Time-inhomogeneous Burke–Rosenblatt lumpability theorem (path-law form).** If a chain with
law `μ = inhomogMarkovLaw ν η` satisfies one-step lumpability on reachable states at every time
$n \in \mathbb{N}$, then the aggregated process $Y_n = f(Z_n)$ has exact time-inhomogeneous
Markov path law `inhomogMarkovLaw (ν.map f) (fun n ↦ stepLumpedKernel μ η n f hf)`. -/
theorem inhomogMarkovLaw_aggregatedPath_of_reachable [Countable S_Z] [Nonempty S_Z]
    [Countable S_Y] [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (η : ℕ → Kernel S_Z S_Z) [∀ n, IsMarkovKernel (η n)]
    {f : S_Z → S_Y} (hf : Measurable f)
    (hlump : ∀ n (z z' : S_Z),
      inhomogMarkovLaw ν η {ω | ω n = z} ≠ 0 →
      inhomogMarkovLaw ν η {ω | ω n = z'} ≠ 0 →
      f z = f z' → (η n z).map f = (η n z').map f) :
    (inhomogMarkovLaw ν η).map (aggregatedPath f) =
      inhomogMarkovLaw (ν.map f) (fun n ↦ stepLumpedKernel (inhomogMarkovLaw ν η) η n f hf) := by
  let μ := inhomogMarkovLaw ν η
  let κ := fun n ↦ stepLumpedKernel μ η n f hf
  have hX : ∀ n, Measurable fun ω : ℕ → S_Z ↦ f (ω n) := fun n ↦ hf.comp (measurable_pi_apply n)
  have hlaw : HasLaw (fun ω n ↦ f (ω n)) (inhomogMarkovLaw (ν.map f) κ) μ := by
    refine (hasLaw_inhomogMarkovLaw_iff (ν.map f) κ (Ω := ℕ → S_Z) (μ := μ)
      (X := fun n ω ↦ f (ω n)) fun n ↦ (hX n).aemeasurable).2 ⟨?_, fun n ↦ ?_⟩
    · rw [← inhomogMarkovLaw_map_eval_zero ν η, Measure.map_map hf (measurable_pi_apply 0)]; rfl
    refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    have hpre : Measurable fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val) :=
      measurable_pi_iff.2 fun i ↦ hX i
    have hB : MeasurableSet[Filtration.piLE n]
        ((fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val)) ⁻¹' A) := by
      rw [Filtration.piLE_eq_comap_prefix]
      exact ⟨(fun (w : Fin (n + 1) → S_Z) i ↦ f (w i)) ⁻¹' A,
        hA.preimage (measurable_pi_iff.2 fun i ↦ hf.comp (measurable_pi_apply i)), rfl⟩
    rw [prefixLaw_compProd_apply_prod (κ n) hX n hA hC,
      Measure.map_apply (hpre.prodMk (hX _)) (hA.prod hC)]
    change μ ((fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val)) ⁻¹' A ∩
        (fun ω : ℕ → S_Z ↦ ω (n + 1)) ⁻¹' (f ⁻¹' C)) =
      ∫⁻ ω in (fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val)) ⁻¹' A,
        κ n (f (ω n)) C ∂μ
    rw [inhomogMarkovLaw_inter_preimage_eval_succ ν η n hB (hf hC)]
    refine lintegral_congr_ae ((ae_restrict_iff' (Filtration.le Filtration.piLE n _ hB)).2 ?_)
    filter_upwards [stepLumpedKernel_ae_eq hf n (hlump n)] with ω hω _
    rw [← Measure.map_apply hf hC, hω]
  have happ : aggregatedPath f = fun ω n ↦ f (ω n) := funext (aggregatedPath_def f)
  rw [happ]
  dsimp only [μ, κ] at hlaw
  exact hlaw.map_eq

/-- **Reachable-state specialization for homogeneous Markov chains.** Even when $(Z_n)$ is a
homogeneous Markov chain with kernel $P$, if one-step lumpability holds along the time-$n$
reachable support at every $n \in \mathbb{N}$, then $Y_n = f(Z_n)$ is a (possibly
time-inhomogeneous) Markov chain with path law
`inhomogMarkovLaw (ν.map f) (fun n ↦ stepLumpedKernel (markovChainLaw ν P) (fun _ ↦ P) n f hf)`. -/
theorem markovChainLaw_aggregatedPath_inhomog_of_reachable [Countable S_Z]
    [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f)
    (hlump : ∀ n (z z' : S_Z),
      markovChainLaw ν P {ω | ω n = z} ≠ 0 →
      markovChainLaw ν P {ω | ω n = z'} ≠ 0 →
      f z = f z' → (P z).map f = (P z').map f) :
    aggregatedChainLaw ν P f =
      inhomogMarkovLaw (ν.map f)
        (fun n ↦ stepLumpedKernel (markovChainLaw ν P) (fun _ ↦ P) n f hf) := by
  have hconst : markovChainLaw ν P = inhomogMarkovLaw ν (fun _ ↦ P) :=
    (inhomogMarkovLaw_const ν P).symm
  rw [aggregatedChainLaw_def, hconst]
  exact inhomogMarkovLaw_aggregatedPath_of_reachable ν (fun _ ↦ P) hf fun n z z' hz hz' ↦
    hlump n z z' (by simpa [← hconst] using hz) (by simpa [← hconst] using hz')

/-- **Conditional-expectation Markov property under reachable-state lumpability.** Under the
hypotheses of `inhomogMarkovLaw_aggregatedPath_of_reachable`, the conditional probability of
$\{Y_{n+1} \in B\}$ given the aggregated history $\sigma(Y_0, \dots, Y_n)$ equals
$(\mathrm{stepLumpedKernel}\ n)(Y_n, B)$ almost surely. -/
theorem condExp_indicator_succ_aggregated_of_reachable [Countable S_Z]
    [Nonempty S_Z] [Countable S_Y] [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (η : ℕ → Kernel S_Z S_Z) [∀ n, IsMarkovKernel (η n)]
    {f : S_Z → S_Y} (hf : Measurable f)
    (hlump : ∀ n (z z' : S_Z),
      inhomogMarkovLaw ν η {ω | ω n = z} ≠ 0 →
      inhomogMarkovLaw ν η {ω | ω n = z'} ≠ 0 →
      f z = f z' → (η n z).map f = (η n z').map f)
    (n : ℕ) {B : Set S_Y} (hB : MeasurableSet B) :
    (inhomogMarkovLaw ν η)[((fun ω : ℕ → S_Z ↦ f (ω (n + 1))) ⁻¹' B).indicator 1 |
        aggregatedFiltration f hf n] =ᵐ[inhomogMarkovLaw ν η]
      fun ω ↦ (stepLumpedKernel (inhomogMarkovLaw ν η) η n f hf (f (ω n))).real B := by
  let μ := inhomogMarkovLaw ν η
  let κ := fun m ↦ stepLumpedKernel μ η m f hf
  have hX : ∀ m, Measurable fun ω : ℕ → S_Z ↦ f (ω m) := fun m ↦ hf.comp (measurable_pi_apply m)
  have hlaw : HasLaw (fun ω m ↦ f (ω m)) (inhomogMarkovLaw (ν.map f) κ) μ := by
    refine ⟨AEMeasurable.of_eval fun m ↦ (hX m).aemeasurable, ?_⟩
    have happ : (fun ω m ↦ f (ω m)) = aggregatedPath f := (funext (aggregatedPath_def f)).symm
    rw [happ]
    exact inhomogMarkovLaw_aggregatedPath_of_reachable ν η hf hlump
  simpa only [aggregatedFiltration_apply] using
    PaperLib.ProbabilityTheory.HasLaw.condExp_indicator_succ_inhomogMarkov hlaw hX n hB

end TimeInhomogeneousTheorem

section InhomogLumpableWitness

/-- Initial distribution $\delta_0$ on `Fin 3` for the 3-state reachable-lumpable non-homogeneous
witness. -/
def inhomogLumpableInit : Measure (Fin 3) := Measure.dirac 0

instance instIsProbabilityMeasureInhomogLumpableInit :
    IsProbabilityMeasure inhomogLumpableInit := by
  rw [inhomogLumpableInit]; infer_instance

/-- Homogeneous transition kernel on `Fin 3`: $0 \mapsto \delta_1$,
$1 \mapsto \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, and $2 \mapsto \delta_2$. -/
def inhomogLumpableKernel : Kernel (Fin 3) (Fin 3) where
  toFun z := match z with
    | 0 => Measure.dirac 1
    | 1 => (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    | 2 => Measure.dirac 2
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelInhomogLumpableKernel : IsMarkovKernel inhomogLumpableKernel := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  fin_cases z <;> simp [inhomogLumpableKernel, ENNReal.inv_two_add_inv_two]

/-- Aggregating map `Fin 3 → Bool` identifying $0$ and $1$ (`false`) and mapping
$2 \mapsto \mathrm{true}$. -/
def inhomogLumpableProj (z : Fin 3) : Bool :=
  match z with
  | 0 => false
  | 1 => false
  | 2 => true

/-- `inhomogLumpableKernel` is not globally Burke–Rosenblatt lumpable with respect to
`inhomogLumpableProj`, because $0$ and $1$ lie in the same fiber while
$(P\ 0).\mathrm{map}\ f \neq (P\ 1).\mathrm{map}\ f$. -/
theorem inhomogLumpable_not_isBurkeRosenblattLumpable :
    ¬ IsBurkeRosenblattLumpable inhomogLumpableKernel inhomogLumpableProj := by
  intro h
  have h01 := congrArg (fun m : Measure Bool ↦ m {true}) (h 0 1 rfl)
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)] at h01
  have hpre : inhomogLumpableProj ⁻¹' {true} = ({2} : Set (Fin 3)) := by
    ext z; fin_cases z <;> simp [inhomogLumpableProj]
  rw [hpre] at h01
  suffices (0 : ℝ≥0∞) = 1 / 2 by
    exact absurd (congrArg ENNReal.toReal this) (by norm_num)
  simpa [inhomogLumpableKernel] using h01

private theorem inhomogLumpable_zero_not_reachable {n : ℕ} (hn : n ≠ 0) :
    markovChainLaw inhomogLumpableInit inhomogLumpableKernel
      {ω : ℕ → Fin 3 | ω n = 0} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hinter : {ω : ℕ → Fin 3 | ω (m + 1) = 0} =
      Set.univ ∩ (fun ω : ℕ → Fin 3 ↦ ω (m + 1)) ⁻¹' {0} := by
    ext ω; simp
  rw [hinter, Measure.markovChainLaw_inter_preimage_eval_add _ _ m 1
    MeasurableSet.univ (measurableSet_singleton 0), pow_one]
  have hfun : (fun ω : ℕ → Fin 3 ↦ inhomogLumpableKernel (ω m) {0}) = fun _ ↦ 0 := by
    ext ω
    generalize ω m = k
    fin_cases k <;> simp [inhomogLumpableKernel]
  rw [hfun]
  simp

private theorem inhomogLumpable_one_not_reachable_zero :
    markovChainLaw inhomogLumpableInit inhomogLumpableKernel
      {ω : ℕ → Fin 3 | ω 0 = 1} = 0 := by
  have hpre : {ω : ℕ → Fin 3 | ω 0 = 1} = (fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {1} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 1),
    markovChainLaw_map_eval_zero, inhomogLumpableInit]
  simp

private theorem inhomogLumpable_two_not_reachable_zero :
    markovChainLaw inhomogLumpableInit inhomogLumpableKernel
      {ω : ℕ → Fin 3 | ω 0 = 2} = 0 := by
  have hpre : {ω : ℕ → Fin 3 | ω 0 = 2} = (fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {2} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 2),
    markovChainLaw_map_eval_zero, inhomogLumpableInit]
  simp

/-- At every time $n \in \mathbb{N}$, `inhomogLumpableKernel` satisfies one-step lumpability on all
pairs of states reachable at time $n$ from `inhomogLumpableInit`. -/
theorem inhomogLumpable_reachable_lumpable :
    ∀ n (z z' : Fin 3),
      markovChainLaw inhomogLumpableInit inhomogLumpableKernel {ω | ω n = z} ≠ 0 →
      markovChainLaw inhomogLumpableInit inhomogLumpableKernel {ω | ω n = z'} ≠ 0 →
      inhomogLumpableProj z = inhomogLumpableProj z' →
      (inhomogLumpableKernel z).map inhomogLumpableProj =
        (inhomogLumpableKernel z').map inhomogLumpableProj := by
  intro n z z' hz hz' hzz'
  rcases eq_or_ne n 0 with rfl | hn
  · have hzeq : z = 0 := by
      fin_cases z
      · rfl
      · exact False.elim (hz inhomogLumpable_one_not_reachable_zero)
      · exact False.elim (hz inhomogLumpable_two_not_reachable_zero)
    have hz'eq : z' = 0 := by
      fin_cases z'
      · rfl
      · exact False.elim (hz' inhomogLumpable_one_not_reachable_zero)
      · exact False.elim (hz' inhomogLumpable_two_not_reachable_zero)
    rw [hzeq, hz'eq]
  · have hzz'eq : z = z' := by
      fin_cases z <;> fin_cases z'
      · exact False.elim (hz (inhomogLumpable_zero_not_reachable hn))
      · exact False.elim (hz (inhomogLumpable_zero_not_reachable hn))
      · exact False.elim (hz (inhomogLumpable_zero_not_reachable hn))
      · exact False.elim (hz' (inhomogLumpable_zero_not_reachable hn))
      · rfl
      · simp [inhomogLumpableProj] at hzz'
      · exact False.elim (hz' (inhomogLumpable_zero_not_reachable hn))
      · simp [inhomogLumpableProj] at hzz'
      · rfl
    rw [hzz'eq]

/-- Under `inhomogLumpableInit` and `inhomogLumpableKernel`, the aggregated chain
`inhomogLumpableProj(Z_n)` has the exact time-inhomogeneous Markov path law induced by
`stepLumpedKernel`. -/
theorem inhomogLumpable_aggregatedChainLaw_eq_inhomogMarkovLaw :
    aggregatedChainLaw inhomogLumpableInit inhomogLumpableKernel inhomogLumpableProj =
      inhomogMarkovLaw (inhomogLumpableInit.map inhomogLumpableProj)
        (fun n ↦
          stepLumpedKernel (markovChainLaw inhomogLumpableInit inhomogLumpableKernel)
            (fun _ ↦ inhomogLumpableKernel) n inhomogLumpableProj Measurable.of_discrete) :=
  markovChainLaw_aggregatedPath_inhomog_of_reachable inhomogLumpableInit inhomogLumpableKernel
    Measurable.of_discrete inhomogLumpable_reachable_lumpable

/-- The aggregated chain `aggregatedChainLaw inhomogLumpableInit inhomogLumpableKernel
inhomogLumpableProj` is not equal to any homogeneous Markov path law
`markovChainLaw (inhomogLumpableInit.map inhomogLumpableProj) Q` on `Bool`. -/
theorem inhomogLumpable_aggregatedChainLaw_ne_markovChainLaw :
    ∀ (Q : Kernel Bool Bool) [IsMarkovKernel Q],
      aggregatedChainLaw inhomogLumpableInit inhomogLumpableKernel inhomogLumpableProj ≠
        markovChainLaw (inhomogLumpableInit.map inhomogLumpableProj) Q := by
  intro Q _ heq
  let μ := markovChainLaw inhomogLumpableInit inhomogLumpableKernel
  let wFFT : Fin 3 → Bool := ![false, false, true]
  let uFFT : Fin 3 → Fin 3 := ![0, 1, 2]
  have hnot_eq : ∀ {a b : Fin 3}, a ≠ b → Measure.dirac a {b} = 0 := fun h ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (mt Set.mem_singleton_iff.1 h)]
  have hpre_eq :
      ((aggregatedChainLaw inhomogLumpableInit inhomogLumpableKernel inhomogLumpableProj).map
          fun y (i : Fin 3) ↦ y i.val) {wFFT} =
        (μ.map fun z (i : Fin 3) ↦ z i.val)
          ((fun (u : Fin 3 → Fin 3) (i : Fin 3) ↦ inhomogLumpableProj (u i)) ⁻¹' {wFFT}) := by
    have hc : (fun (y : ℕ → Bool) (i : Fin 3) ↦ y i.val) ∘ aggregatedPath inhomogLumpableProj =
        (fun (u : Fin 3 → Fin 3) (i : Fin 3) ↦ inhomogLumpableProj (u i)) ∘
          fun (z : ℕ → Fin 3) (i : Fin 3) ↦ z i.val := by
      ext z i; simp
    rw [aggregatedChainLaw_def, Measure.map_map (by fun_prop)
      (measurable_aggregatedPath Measurable.of_discrete), hc,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton wFFT)]
  have hmFFT : 1 / 2 ≤ ((markovChainLaw (inhomogLumpableInit.map inhomogLumpableProj) Q).map
      fun y (i : Fin 3) ↦ y i.val) {wFFT} := by
    rw [← heq, hpre_eq]
    refine le_trans (le_of_eq ?_) (measure_mono (Set.singleton_subset_iff.2
      (by ext i; fin_cases i <;> rfl :
        (fun i : Fin 3 ↦ inhomogLumpableProj (uFFT i)) = wFFT)))
    dsimp only [μ]
    rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
    simp [inhomogLumpableInit, inhomogLumpableKernel, uFFT,
      hnot_eq (by decide : (1 : Fin 3) ≠ 2)]
  rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_two] at hmFFT
  have hνF : (inhomogLumpableInit.map inhomogLumpableProj) {false} = 1 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton false)]
    have hpre : inhomogLumpableProj ⁻¹' {false} = {0, 1} := by
      ext z; fin_cases z <;> simp [inhomogLumpableProj]
    rw [hpre, inhomogLumpableInit]; simp
  change 1 / 2 ≤ (inhomogLumpableInit.map inhomogLumpableProj) {false} *
      (Q false {false} * Q false {true}) at hmFFT
  rw [hνF, one_mul] at hmFFT
  have hsum : Q false {false} + Q false {true} = 1 := by
    have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
    rw [← measure_union hdisj (measurableSet_singleton true)]
    have hunion : ({false} : Set Bool) ∪ {true} = Set.univ := by
      ext b; cases b <;> simp
    rw [hunion, measure_univ]
  have hreal : (1 / 2 : ℝ) ≤ (Q false {false}).toReal * (Q false {true}).toReal := by
    have hm_real := ENNReal.toReal_mono (by finiteness) hmFFT
    rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at hm_real
    exact hm_real
  have hsum_real : (Q false {false}).toReal + (Q false {true}).toReal = 1 := by
    have hs := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hs
    exact hs
  nlinarith [sq_nonneg ((Q false {false}).toReal - (Q false {true}).toReal)]

end InhomogLumpableWitness

end ProbabilityTheory

end
