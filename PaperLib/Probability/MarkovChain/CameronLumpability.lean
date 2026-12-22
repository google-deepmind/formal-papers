module

public import PaperLib.Probability.MarkovChain.BurkeRosenblattLumpability

/-!
# Cameron Lumpability for Aggregated Markov Processes

This module formalizes Cameron's (1973) $n$-step lumpability theorem for aggregated Markov chains
$Y_n = f(Z_n)$ on arbitrary (possibly uncountable continuous) measurable state spaces, covering:

* `ProbabilityTheory.IsCameronLumpable`: $n$-step transition probability invariance on fibers of
  $f$, namely $((P^n)\ z).\mathrm{map}\ f = ((P^n)\ z').\mathrm{map}\ f$ for all $n \in \mathbb{N}$
  whenever $f(z) = f(z')$.
* `ProbabilityTheory.IsCameronLumpable.isBurkeRosenblattLumpable`,
  `IsCameronLumpable.markovChainLaw_inter_fiber_preimage_add`,
  `IsCameronLumpable.cond_eq_chain`, `IsCameronLumpable.cond_history_eq_fiber`: multi-step
  conditional-probability Markov equalities on arbitrary measurable spaces with measurable
  singletons (with no countability hypothesis).
* `ProbabilityTheory.pow_map_eq_of_map_eq`, `isCameronLumpable_of_intertwine`,
  `IsBurkeRosenblattLumpable.isCameronLumpable`,
  `isCameronLumpable_iff_isBurkeRosenblattLumpable_of_discrete`: power intertwining and
  equivalence with Burke–Rosenblatt lumpability in the presence of a measurable section or
  countable discrete target.
* `ProbabilityTheory.sectionLumpedKernel`, `cameron_aggregated_markov_of_section`,
  `isMarkovChain_aggregated_of_cameron_of_section`, `isMarkovChain_piLE_of_cameron_of_section`,
  `condExp_add_aggregated_eq_condExp_present_of_cameron_of_section`,
  `condExp_indicator_add_aggregated_eq_condExp_present_of_cameron_of_section`: general-space
  Cameron Markov theorem and conditional-expectation tower identity via any measurable fiber
  section $s : S_Y \to S_Z$.
* `ProbabilityTheory.fstLumpedKernel`, `cameron_aggregated_markov_fst`,
  `isMarkovChain_aggregated_of_cameron_fst`, `isMarkovChain_piLE_of_cameron_fst`,
  `condExp_add_aggregated_eq_condExp_present_of_cameron_fst`: coordinate-projection specialization
  for product state spaces $S_Y \times S_R \to S_Y$.
* `ProbabilityTheory.unitLeb`, `continuousPairKernel`, `continuousPairInit`: non-atomic continuous
  witness on $\mathbb{R} \times \mathbb{R}$ (supported on $(0, 1]^2$) demonstrating non-vacuity of
  Cameron lumpability without countability.

## References

* Fangyuan Lin, *Applications of the Theory of Aggregated Markov Processes in Stochastic
  Learning Theory*, arXiv:2311.01476 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

section CameronDefinition

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- Cameron's (1973) $n$-step lumpability criterion: whenever $f(z) = f(z')$, the $n$-step
transition distributions pushed forward along $f$ coincide for every $n \in \mathbb{N}$:
$((P^n)\ z).\mathrm{map}\ f = ((P^n)\ z').\mathrm{map}\ f$. -/
def IsCameronLumpable (P : Kernel S_Z S_Z) (f : S_Z → S_Y) : Prop :=
  ∀ n : ℕ, ∀ z z' : S_Z, f z = f z' → ((P ^ n) z).map f = ((P ^ n) z').map f

/-- Explicit formula for `IsCameronLumpable`. -/
theorem isCameronLumpable_def (P : Kernel S_Z S_Z) (f : S_Z → S_Y) :
    IsCameronLumpable P f =
      (∀ n : ℕ, ∀ z z' : S_Z, f z = f z' → ((P ^ n) z).map f = ((P ^ n) z').map f) := by
  rfl

/-- Unfolding equivalence for `IsCameronLumpable`. -/
theorem isCameronLumpable_iff (P : Kernel S_Z S_Z) (f : S_Z → S_Y) :
    IsCameronLumpable P f ↔
      ∀ n : ℕ, ∀ z z' : S_Z, f z = f z' → ((P ^ n) z).map f = ((P ^ n) z').map f :=
  Iff.rfl

/-- For measurable $f : S_Z \to S_Y$, Cameron lumpability is equivalent to
$(P^n)(z, f^{-1}(B)) = (P^n)(z', f^{-1}(B))$ for all $n \in \mathbb{N}$, all $z, z'$ with
$f(z) = f(z')$, and all measurable $B \subseteq S_Y$. -/
theorem isCameronLumpable_iff_forall_measurableSet {P : Kernel S_Z S_Z} {f : S_Z → S_Y}
    (hf : Measurable f) :
    IsCameronLumpable P f ↔
      ∀ n : ℕ, ∀ z z' : S_Z, f z = f z' → ∀ B : Set S_Y, MeasurableSet B →
        (P ^ n) z (f ⁻¹' B) = (P ^ n) z' (f ⁻¹' B) := by
  refine ⟨fun h n z z' hzz' B hB ↦ ?_, fun h n z z' hzz' ↦ ?_⟩
  · have hmap := congrArg (fun μ : Measure S_Y ↦ μ B) (h n z z' hzz')
    simpa only [Measure.map_apply hf hB] using hmap
  · ext B hB; simpa only [Measure.map_apply hf hB] using h n z z' hzz' B hB

/-- Every Cameron-lumpable kernel is in particular Burke–Rosenblatt lumpable (at $n = 1$). -/
theorem IsCameronLumpable.isBurkeRosenblattLumpable {P : Kernel S_Z S_Z} {f : S_Z → S_Y}
    (hP : IsCameronLumpable P f) : IsBurkeRosenblattLumpable P f :=
  (isBurkeRosenblattLumpable_iff P f).2 fun z z' hzz' ↦ by
    simpa only [pow_one] using hP 1 z z' hzz'

private theorem measurableSet_piLE_fiber' [MeasurableSingletonClass S_Y] {f : S_Z → S_Y}
    (hf : Measurable f) (n : ℕ) (z : S_Z) :
    MeasurableSet[Filtration.piLE n] {ω : ℕ → S_Z | f (ω n) = f z} :=
  (measurableSet_singleton (f z)).preimage (hf.comp (Filtration.adapted_piLE n))

private theorem measurableSet_fiber' [MeasurableSingletonClass S_Y] {f : S_Z → S_Y}
    (hf : Measurable f) (n : ℕ) (z : S_Z) :
    MeasurableSet {ω : ℕ → S_Z | f (ω n) = f z} :=
  Filtration.le Filtration.piLE n _ (measurableSet_piLE_fiber' hf n z)

private theorem measurableSet_piLE_singleton' [MeasurableSingletonClass S_Z] (n : ℕ) (z : S_Z) :
    MeasurableSet[Filtration.piLE n] {ω : ℕ → S_Z | ω n = z} :=
  (measurableSet_singleton z).preimage (Filtration.adapted_piLE n)

private theorem measurableSet_eval_singleton' [MeasurableSingletonClass S_Z] (n : ℕ) (z : S_Z) :
    MeasurableSet {ω : ℕ → S_Z | ω n = z} :=
  Filtration.le Filtration.piLE n _ (measurableSet_piLE_singleton' n z)

/-- Under Cameron lumpability, on any measurable spaces (with measurable singletons on $S_Y$), the
$k$-step joint event $\{Y_n = f(z),\, Y_{n+k} \in B\}$ factors as
$\mathbb{P}(Y_n = f(z)) \cdot (P^k)(z, f^{-1}(B))$. -/
theorem IsCameronLumpable.markovChainLaw_inter_fiber_preimage_add [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsCameronLumpable P f)
    (n k : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B) :
    markovChainLaw ν P ({ω | f (ω n) = f z} ∩ {ω | f (ω (n + k)) ∈ B}) =
      markovChainLaw ν P {ω | f (ω n) = f z} * (P ^ k) z (f ⁻¹' B) := by
  have hinter : {ω : ℕ → S_Z | f (ω (n + k)) ∈ B} =
      (fun ω : ℕ → S_Z ↦ ω (n + k)) ⁻¹' (f ⁻¹' B) := rfl
  rw [hinter, markovChainLaw_inter_preimage_eval_add ν P n k (measurableSet_piLE_fiber' hf n z)
    (hf hB)]
  have hcongr : ∀ ω ∈ {ω : ℕ → S_Z | f (ω n) = f z},
      (P ^ k) (ω n) (f ⁻¹' B) = (P ^ k) z (f ⁻¹' B) :=
    fun ω hω ↦ (isCameronLumpable_iff_forall_measurableSet hf).1 hP k (ω n) z hω B hB
  rw [setLIntegral_congr_fun (measurableSet_fiber' hf n z) hcongr, setLIntegral_const, mul_comm]

/-- Under Cameron lumpability, for arbitrary measurable state spaces with measurable singletons,
any state $z$ with $\mathbb{P}(Z_n = z) \neq 0$, and any $n, k \in \mathbb{N}$ and measurable $B$,
$\mathbb{P}(Y_{n+k} \in B \mid Z_n = z) = \mathbb{P}(Y_{n+k} \in B \mid Y_n = f(z))
  = \mathbb{P}(Y_{n+k} \in B \mid Z_n \in f^{-1}(\{f(z)\}))$. -/
theorem IsCameronLumpable.cond_eq_chain [MeasurableSingletonClass S_Z]
    [MeasurableSingletonClass S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    (hP : IsCameronLumpable P f) (n k : ℕ) (z : S_Z) {B : Set S_Y} (hB : MeasurableSet B)
    (hz : markovChainLaw ν P {ω | ω n = z} ≠ 0) :
    ((markovChainLaw ν P)[| {ω | ω n = z}]) {ω | f (ω (n + k)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + k)) ∈ B} ∧
      ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + k)) ∈ B} =
        ((markovChainLaw ν P)[| {ω | ω n ∈ f ⁻¹' {f z}}]) {ω | f (ω (n + k)) ∈ B} := by
  let μ := markovChainLaw ν P
  have hsub : {ω : ℕ → S_Z | ω n = z} ⊆ {ω : ℕ → S_Z | f (ω n) = f z} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]
  have hfz : μ {ω | f (ω n) = f z} ≠ 0 := fun h0 ↦ hz (measure_mono_null hsub h0)
  have hinter : {ω : ℕ → S_Z | f (ω (n + k)) ∈ B} =
      (fun ω : ℕ → S_Z ↦ ω (n + k)) ⁻¹' (f ⁻¹' B) := rfl
  have hsing : μ ({ω | ω n = z} ∩ {ω | f (ω (n + k)) ∈ B}) =
      μ {ω | ω n = z} * (P ^ k) z (f ⁻¹' B) := by
    rw [hinter, markovChainLaw_inter_preimage_eval_add ν P n k
      (measurableSet_piLE_singleton' n z) (hf hB)]
    have hcongr : ∀ ω ∈ {ω : ℕ → S_Z | ω n = z},
        (P ^ k) (ω n) (f ⁻¹' B) = (P ^ k) z (f ⁻¹' B) := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω; rw [hω]
    rw [setLIntegral_congr_fun (measurableSet_eval_singleton' n z) hcongr,
      setLIntegral_const, mul_comm]
  have hfib := hP.markovChainLaw_inter_fiber_preimage_add ν P hf n k z hB
  refine ⟨?_, rfl⟩
  rw [ProbabilityTheory.cond_apply (measurableSet_eval_singleton' n z),
    ProbabilityTheory.cond_apply (measurableSet_fiber' hf n z),
    hsing, hfib, ENNReal.inv_mul_cancel_left hz (measure_ne_top _ _),
    ENNReal.inv_mul_cancel_left hfz (measure_ne_top _ _)]

/-- **History-independence under Cameron lumpability (general spaces).** For any
`Filtration.piLE n`-measurable past history event $E \subseteq \{Y_n = f(z)\}$ of positive mass,
conditioning $\{Y_{n+k} \in B\}$ on the entire past $E$ equals conditioning on the present state
$\{Y_n = f(z)\}$. -/
theorem IsCameronLumpable.cond_history_eq_fiber [MeasurableSingletonClass S_Y]
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (hP : IsCameronLumpable P f)
    (n k : ℕ) (z : S_Z) {E : Set (ℕ → S_Z)} (hE : MeasurableSet[Filtration.piLE n] E)
    (hE_sub : E ⊆ {ω | f (ω n) = f z}) (hE_pos : markovChainLaw ν P E ≠ 0)
    {B : Set S_Y} (hB : MeasurableSet B) :
    ((markovChainLaw ν P)[| E]) {ω | f (ω (n + k)) ∈ B} =
      ((markovChainLaw ν P)[| {ω | f (ω n) = f z}]) {ω | f (ω (n + k)) ∈ B} := by
  have hfz : markovChainLaw ν P {ω | f (ω n) = f z} ≠ 0 :=
    fun h0 ↦ hE_pos (measure_mono_null hE_sub h0)
  have hinter : {ω : ℕ → S_Z | f (ω (n + k)) ∈ B} =
      (fun ω : ℕ → S_Z ↦ ω (n + k)) ⁻¹' (f ⁻¹' B) := rfl
  have hE_inter : markovChainLaw ν P (E ∩ {ω | f (ω (n + k)) ∈ B}) =
      markovChainLaw ν P E * (P ^ k) z (f ⁻¹' B) := by
    rw [hinter, markovChainLaw_inter_preimage_eval_add ν P n k hE (hf hB)]
    have hcongr : ∀ ω ∈ E, (P ^ k) (ω n) (f ⁻¹' B) = (P ^ k) z (f ⁻¹' B) := fun ω hω ↦
      (isCameronLumpable_iff_forall_measurableSet hf).1 hP k (ω n) z (hE_sub hω) B hB
    rw [setLIntegral_congr_fun (Filtration.le Filtration.piLE n E hE) hcongr,
      setLIntegral_const, mul_comm]
  have hfib := hP.markovChainLaw_inter_fiber_preimage_add ν P hf n k z hB
  rw [ProbabilityTheory.cond_apply (Filtration.le Filtration.piLE n E hE),
    ProbabilityTheory.cond_apply (measurableSet_fiber' hf n z),
    hE_inter, hfib, ENNReal.inv_mul_cancel_left hE_pos (measure_ne_top _ _),
    ENNReal.inv_mul_cancel_left hfz (measure_ne_top _ _)]

end CameronDefinition

section IntertwiningEquivalence

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- If $f : S_Z \to S_Y$ intertwines one-step kernels $P$ and $Q$ via $(P\ z).\mathrm{map}\ f =
Q(f(z))$, then it intertwines their $n$-step iterates for every $n \in \mathbb{N}$:
$((P^n)\ z).\mathrm{map}\ f = (Q^n)(f(z))$. -/
theorem pow_map_eq_of_map_eq (P : Kernel S_Z S_Z) (Q : Kernel S_Y S_Y) {f : S_Z → S_Y}
    (hf : Measurable f) (h : ∀ z : S_Z, (P z).map f = Q (f z)) (n : ℕ) (z : S_Z) :
    ((P ^ n) z).map f = (Q ^ n) (f z) := by
  have hinter : Kernel.deterministic f hf ∘ₖ P = Q ∘ₖ Kernel.deterministic f hf := by
    rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]
    ext a B hB
    rw [Kernel.map_apply' _ hf _ hB, Kernel.comap_apply']
    have hmap := congrArg (fun μ : Measure S_Y ↦ μ B) (h a)
    simpa only [Measure.map_apply hf hB] using hmap
  have hpow := Kernel.comp_pow_eq_pow_comp_of_comp_eq hinter n
  rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap] at hpow
  have happ := congrArg (fun K : Kernel S_Z S_Y ↦ K z) hpow
  simpa only [Kernel.map_apply _ hf, Kernel.comap_apply] using happ

/-- Any kernel $P$ intertwined with a target kernel $Q$ via measurable $f$ is Cameron lumpable
with respect to $f$. -/
theorem isCameronLumpable_of_intertwine (P : Kernel S_Z S_Z) (Q : Kernel S_Y S_Y)
    {f : S_Z → S_Y} (hf : Measurable f) (h : ∀ z : S_Z, (P z).map f = Q (f z)) :
    IsCameronLumpable P f := by
  intro n z z' hzz'
  rw [pow_map_eq_of_map_eq P Q hf h n z, pow_map_eq_of_map_eq P Q hf h n z', hzz']

/-- On a countable discrete target space $S_Y$ (with nonempty $S_Z$), Burke–Rosenblatt lumpability
implies Cameron lumpability. -/
theorem IsBurkeRosenblattLumpable.isCameronLumpable [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] {P : Kernel S_Z S_Z} {f : S_Z → S_Y} (hf : Measurable f)
    (hP : IsBurkeRosenblattLumpable P f) : IsCameronLumpable P f :=
  isCameronLumpable_of_intertwine P (lumpedKernel P f hf) hf
    (map_eq_lumpedKernel_of_isBurkeRosenblattLumpable hf hP)

/-- On a countable discrete target space $S_Y$ (with nonempty $S_Z$), Cameron lumpability is
equivalent to Burke–Rosenblatt lumpability. -/
theorem isCameronLumpable_iff_isBurkeRosenblattLumpable_of_discrete [Nonempty S_Z] [Countable S_Y]
    [MeasurableSingletonClass S_Y] {P : Kernel S_Z S_Z} {f : S_Z → S_Y} (hf : Measurable f) :
    IsCameronLumpable P f ↔ IsBurkeRosenblattLumpable P f :=
  ⟨fun h ↦ h.isBurkeRosenblattLumpable, fun h ↦ h.isCameronLumpable hf⟩

end IntertwiningEquivalence

section MeasurableSection

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- Lumped transition kernel on an arbitrary (possibly uncountable) target space $S_Y$ induced by a
kernel $P$ on $S_Z$, measurable map $f : S_Z \to S_Y$, and measurable section $s : S_Y \to S_Z$.
-/
def sectionLumpedKernel (P : Kernel S_Z S_Z) (f : S_Z → S_Y) (_hf : Measurable f)
    (s : S_Y → S_Z) (hs : Measurable s) : Kernel S_Y S_Y :=
  (P.comap s hs).map f

/-- Explicit formula for `sectionLumpedKernel`. -/
theorem sectionLumpedKernel_def (P : Kernel S_Z S_Z) (f : S_Z → S_Y) (hf : Measurable f)
    (s : S_Y → S_Z) (hs : Measurable s) :
    sectionLumpedKernel P f hf s hs = (P.comap s hs).map f := by rfl

instance instIsMarkovKernelSectionLumpedKernel (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) {s : S_Y → S_Z} (hs : Measurable s) :
    IsMarkovKernel (sectionLumpedKernel P f hf s hs) :=
  Kernel.IsMarkovKernel.map _ hf

/-- Evaluating `sectionLumpedKernel P f hf s hs` at $y \in S_Y$ gives $(P(s(y))).\mathrm{map}\ f$.
-/
@[simp]
theorem sectionLumpedKernel_apply (P : Kernel S_Z S_Z) {f : S_Z → S_Y} (hf : Measurable f)
    {s : S_Y → S_Z} (hs : Measurable s) (y : S_Y) :
    sectionLumpedKernel P f hf s hs y = (P (s y)).map f := by
  rw [sectionLumpedKernel, Kernel.map_apply _ hf, Kernel.comap_apply]

/-- Under Cameron lumpability and a measurable fiber-representative map $s : S_Y \to S_Z$
satisfying $f(s(f(z))) = f(z)$, $f$ intertwines $P$ and `sectionLumpedKernel P f hf s hs`. -/
theorem map_eq_sectionLumpedKernel {P : Kernel S_Z S_Z} {f : S_Z → S_Y} (hf : Measurable f)
    {s : S_Y → S_Z} (hs : Measurable s) (hsec : ∀ z : S_Z, f (s (f z)) = f z)
    (hP : IsCameronLumpable P f) (z : S_Z) :
    (P z).map f = sectionLumpedKernel P f hf s hs (f z) := by
  rw [sectionLumpedKernel_apply]
  exact (isBurkeRosenblattLumpable_iff P f).1 hP.isBurkeRosenblattLumpable z (s (f z)) (hsec z).symm

/-- In the presence of a measurable fiber section $s : S_Y \to S_Z$, Cameron lumpability is
equivalent to Burke–Rosenblatt lumpability on arbitrary measurable spaces. -/
theorem isCameronLumpable_iff_isBurkeRosenblattLumpable_of_section {P : Kernel S_Z S_Z}
    {f : S_Z → S_Y} (hf : Measurable f) {s : S_Y → S_Z} (hs : Measurable s)
    (hsec : ∀ z : S_Z, f (s (f z)) = f z) :
    IsCameronLumpable P f ↔ IsBurkeRosenblattLumpable P f := by
  refine ⟨fun h ↦ h.isBurkeRosenblattLumpable, fun h ↦ ?_⟩
  refine isCameronLumpable_of_intertwine P (sectionLumpedKernel P f hf s hs) hf fun z ↦ ?_
  rw [sectionLumpedKernel_apply]
  exact (isBurkeRosenblattLumpable_iff P f).1 h z (s (f z)) (hsec z).symm

/-- **Cameron's theorem on general spaces (path-law form).** For arbitrary (possibly continuous or
uncountable) measurable spaces $S_Z$ and $S_Y$ admitting a measurable fiber-representative map $s$,
if $P$ is Cameron lumpable with respect to $f$, then $Y_n = f(Z_n)$ has exact Markov path law
`markovChainLaw (ν.map f) (sectionLumpedKernel P f hf s hs)`. -/
theorem cameron_aggregated_markov_of_section (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    {s : S_Y → S_Z} (hs : Measurable s) (hsec : ∀ z : S_Z, f (s (f z)) = f z)
    (hP : IsCameronLumpable P f) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (sectionLumpedKernel P f hf s hs) := by
  have happ : aggregatedPath f = fun ω n ↦ f (ω n) := funext (aggregatedPath_def f)
  rw [aggregatedChainLaw_def, happ]
  exact Measure.markovChainLaw_map_comp ν P (sectionLumpedKernel P f hf s hs) hf
    (map_eq_sectionLumpedKernel hf hs hsec hP)

/-- **Cameron's theorem on general spaces (filtered process form).** Under Cameron lumpability and
a measurable fiber-representative map $s$, $Y_n(\omega) = f(\omega(n))$ is a Markov chain with
transition kernel `sectionLumpedKernel P f hf s hs` relative to `aggregatedFiltration f hf`. -/
theorem isMarkovChain_aggregated_of_cameron_of_section (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    {s : S_Y → S_Z} (hs : Measurable s) (hsec : ∀ z : S_Z, f (s (f z)) = f z)
    (hP : IsCameronLumpable P f) :
    IsMarkovChain (aggregatedFiltration f hf) (fun n (ω : ℕ → S_Z) ↦ f (ω n))
      (sectionLumpedKernel P f hf s hs) (markovChainLaw ν P) :=
  isMarkovChain_aggregatedFiltration_of_map_eq ν P (sectionLumpedKernel P f hf s hs) hf
    (map_eq_sectionLumpedKernel hf hs hsec hP)

/-- Under Cameron lumpability and a measurable fiber-representative map $s$, $Y_n(\omega) =
f(\omega(n))$ is also a Markov chain relative to the full filtration `Filtration.piLE`. -/
theorem isMarkovChain_piLE_of_cameron_of_section (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f)
    {s : S_Y → S_Z} (hs : Measurable s) (hsec : ∀ z : S_Z, f (s (f z)) = f z)
    (hP : IsCameronLumpable P f) :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → S_Z) ↦ f (ω n))
      (sectionLumpedKernel P f hf s hs) (markovChainLaw ν P) :=
  isMarkovChain_piLE_of_map_eq ν P (sectionLumpedKernel P f hf s hs) hf
    (map_eq_sectionLumpedKernel hf hs hsec hP)

private theorem comap_present_le_aggregatedFiltration (f : S_Z → S_Y) (hf : Measurable f) (n : ℕ) :
    MeasurableSpace.comap (fun ω : ℕ → S_Z ↦ f (ω n)) inferInstance ≤
      aggregatedFiltration f hf n := by
  rw [aggregatedFiltration_apply]
  have hcomp : (fun ω : ℕ → S_Z ↦ f (ω n)) =
      (fun (w : Fin (n + 1) → S_Y) ↦ w (Fin.last n)) ∘
        fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val) := rfl
  rw [hcomp]
  exact Measurable.comap_le ((measurable_pi_apply (Fin.last n)).comp (comap_measurable _))

/-- **Conditional-expectation Markov property (`condExp` tower equality) under Cameron
lumpability.** For any bounded measurable test function $g : S_Y \to \mathbb{R}$,
$\mathbb{E}[g(Y_{n+k}) \mid \mathcal{F}_n^Y] = \mathbb{E}[g(Y_{n+k}) \mid \sigma(Y_n)]$ almost
surely under `markovChainLaw ν P`. -/
theorem condExp_add_aggregated_eq_condExp_present_of_cameron_of_section
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) {s : S_Y → S_Z} (hs : Measurable s)
    (hsec : ∀ z : S_Z, f (s (f z)) = f z) (hP : IsCameronLumpable P f)
    (n k : ℕ) {g : S_Y → ℝ} (hg : Measurable g) (hb : ∃ C : ℝ, ∀ y : S_Y, ‖g y‖ ≤ C) :
    (markovChainLaw ν P)[fun ω : ℕ → S_Z ↦ g (f (ω (n + k))) | aggregatedFiltration f hf n]
        =ᵐ[markovChainLaw ν P]
      (markovChainLaw ν P)[fun ω : ℕ → S_Z ↦ g (f (ω (n + k))) |
        MeasurableSpace.comap (fun ω : ℕ → S_Z ↦ f (ω n)) inferInstance] := by
  let μ := markovChainLaw ν P
  let Q := sectionLumpedKernel P f hf s hs
  let mY := aggregatedFiltration f hf n
  let mYn : MeasurableSpace (ℕ → S_Z) :=
    MeasurableSpace.comap (fun ω : ℕ → S_Z ↦ f (ω n)) inferInstance
  have hmYn_le_mY : mYn ≤ mY := comap_present_le_aggregatedFiltration f hf n
  have hmY_le : mY ≤ MeasurableSpace.pi := Filtration.le (aggregatedFiltration f hf) n
  have hmc := isMarkovChain_aggregated_of_cameron_of_section ν P hf hs hsec hP
  have hce : μ[fun ω ↦ g (f (ω (n + k))) | mY] =ᵐ[μ] fun ω ↦ ∫ y, g y ∂(Q ^ k) (f (ω n)) :=
    hmc.condExp_add n k hg hb
  have hsm_q : StronglyMeasurable (fun y : S_Y ↦ ∫ y', g y' ∂(Q ^ k) y) :=
    hg.stronglyMeasurable.integral_kernel
  have hmYn_meas : @Measurable (ℕ → S_Z) S_Y mYn _ (fun ω : ℕ → S_Z ↦ f (ω n)) :=
    measurable_iff_comap_le.2 le_rfl
  have hsm_rhs : StronglyMeasurable[mYn] (fun ω : ℕ → S_Z ↦ ∫ y, g y ∂(Q ^ k) (f (ω n))) :=
    hsm_q.comp_measurable hmYn_meas
  have hint_rhs : Integrable (fun ω : ℕ → S_Z ↦ ∫ y, g y ∂(Q ^ k) (f (ω n))) μ := by
    obtain ⟨C, hC⟩ := hb
    refine Integrable.of_bound (hsm_rhs.mono (hmYn_le_mY.trans hmY_le)).aestronglyMeasurable
      (C := |C|) (ae_of_all _ fun ω ↦ ?_)
    have hnorm : ‖∫ y, g y ∂(Q ^ k) (f (ω n))‖ ≤ C := by
      calc ‖∫ y, g y ∂(Q ^ k) (f (ω n))‖
          ≤ ∫ y, ‖g y‖ ∂(Q ^ k) (f (ω n)) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, C ∂(Q ^ k) (f (ω n)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const C) (ae_of_all _ hC)
        _ = C := by simp
    exact hnorm.trans (le_abs_self C)
  have htower : μ[μ[fun ω ↦ g (f (ω (n + k))) | mY] | mYn] =ᵐ[μ]
      μ[fun ω ↦ g (f (ω (n + k))) | mYn] :=
    condExp_condExp_of_le hmYn_le_mY hmY_le
  have hcond_rhs : μ[μ[fun ω ↦ g (f (ω (n + k))) | mY] | mYn] =ᵐ[μ]
      μ[fun ω ↦ ∫ y, g y ∂(Q ^ k) (f (ω n)) | mYn] :=
    condExp_congr_ae hce
  have hfixed : μ[fun ω ↦ ∫ y, g y ∂(Q ^ k) (f (ω n)) | mYn] =
      fun ω ↦ ∫ y, g y ∂(Q ^ k) (f (ω n)) :=
    condExp_of_stronglyMeasurable (hmYn_le_mY.trans hmY_le) hsm_rhs hint_rhs
  filter_upwards [hce, htower, hcond_rhs] with ω h1 h2 h3
  rw [h1, ← h2, h3, hfixed]

/-- Event-indicator specialization of
`condExp_add_aggregated_eq_condExp_present_of_cameron_of_section`. -/
theorem condExp_indicator_add_aggregated_eq_condExp_present_of_cameron_of_section
    (ν : Measure S_Z) [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) {s : S_Y → S_Z} (hs : Measurable s)
    (hsec : ∀ z : S_Z, f (s (f z)) = f z) (hP : IsCameronLumpable P f)
    (n k : ℕ) {B : Set S_Y} (hB : MeasurableSet B) :
    (markovChainLaw ν P)[((fun ω : ℕ → S_Z ↦ f (ω (n + k))) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        aggregatedFiltration f hf n] =ᵐ[markovChainLaw ν P]
      (markovChainLaw ν P)[((fun ω : ℕ → S_Z ↦ f (ω (n + k))) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : ℕ → S_Z ↦ f (ω n)) inferInstance] := by
  have hind : ((fun ω : ℕ → S_Z ↦ f (ω (n + k))) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ (B.indicator (fun _ ↦ (1 : ℝ))) (f (ω (n + k))) := by
    ext ω; rfl
  rw [hind]
  exact condExp_add_aggregated_eq_condExp_present_of_cameron_of_section ν P hf hs hsec hP n k
    (measurable_const.indicator hB) ⟨1, fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]⟩

end MeasurableSection

section ProductProjection

variable {S_Y S_R : Type*} [MeasurableSpace S_Y] [MeasurableSpace S_R]

/-- Canonical lumped kernel for a first-coordinate projection `Prod.fst : S_Y × S_R → S_Y` using a
reference fiber coordinate `r₀ : S_R`. -/
def fstLumpedKernel (P : Kernel (S_Y × S_R) (S_Y × S_R)) (r₀ : S_R) : Kernel S_Y S_Y :=
  sectionLumpedKernel P Prod.fst measurable_fst (fun y ↦ (y, r₀))
    (measurable_id.prodMk measurable_const)

/-- Explicit formula for `fstLumpedKernel`. -/
theorem fstLumpedKernel_def (P : Kernel (S_Y × S_R) (S_Y × S_R)) (r₀ : S_R) :
    fstLumpedKernel P r₀ =
      sectionLumpedKernel P Prod.fst measurable_fst (fun y ↦ (y, r₀))
        (measurable_id.prodMk measurable_const) := by
  rfl

instance instIsMarkovKernelFstLumpedKernel (P : Kernel (S_Y × S_R) (S_Y × S_R))
    [IsMarkovKernel P] (r₀ : S_R) : IsMarkovKernel (fstLumpedKernel P r₀) :=
  instIsMarkovKernelSectionLumpedKernel P measurable_fst
    (measurable_id.prodMk measurable_const)

/-- Evaluating `fstLumpedKernel P r₀` at $y \in S_Y$ yields $(P\ (y, r_0)).\mathrm{map}\
\mathrm{Prod.fst}$. -/
@[simp]
theorem fstLumpedKernel_apply (P : Kernel (S_Y × S_R) (S_Y × S_R)) (r₀ : S_R) (y : S_Y) :
    fstLumpedKernel P r₀ y = (P (y, r₀)).map Prod.fst :=
  sectionLumpedKernel_apply P measurable_fst
    (measurable_id.prodMk measurable_const : Measurable fun y : S_Y ↦ (y, r₀)) y

/-- Product-projection specialization of `cameron_aggregated_markov_of_section`. -/
theorem cameron_aggregated_markov_fst (ν : Measure (S_Y × S_R)) [IsFiniteMeasure ν]
    (P : Kernel (S_Y × S_R) (S_Y × S_R)) [IsMarkovKernel P] (r₀ : S_R)
    (hP : IsCameronLumpable P Prod.fst) :
    aggregatedChainLaw ν P Prod.fst = markovChainLaw (ν.map Prod.fst) (fstLumpedKernel P r₀) :=
  cameron_aggregated_markov_of_section ν P measurable_fst
    (measurable_id.prodMk measurable_const : Measurable fun y : S_Y ↦ (y, r₀)) (fun _ ↦ rfl) hP

/-- Product-projection specialization of `isMarkovChain_aggregated_of_cameron_of_section`. -/
theorem isMarkovChain_aggregated_of_cameron_fst (ν : Measure (S_Y × S_R)) [IsFiniteMeasure ν]
    (P : Kernel (S_Y × S_R) (S_Y × S_R)) [IsMarkovKernel P] (r₀ : S_R)
    (hP : IsCameronLumpable P Prod.fst) :
    IsMarkovChain (aggregatedFiltration Prod.fst measurable_fst)
      (fun n (ω : ℕ → S_Y × S_R) ↦ (ω n).1) (fstLumpedKernel P r₀) (markovChainLaw ν P) :=
  isMarkovChain_aggregated_of_cameron_of_section ν P measurable_fst
    (measurable_id.prodMk measurable_const : Measurable fun y : S_Y ↦ (y, r₀)) (fun _ ↦ rfl) hP

/-- Product-projection specialization of `isMarkovChain_piLE_of_cameron_of_section`. -/
theorem isMarkovChain_piLE_of_cameron_fst (ν : Measure (S_Y × S_R)) [IsFiniteMeasure ν]
    (P : Kernel (S_Y × S_R) (S_Y × S_R)) [IsMarkovKernel P] (r₀ : S_R)
    (hP : IsCameronLumpable P Prod.fst) :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → S_Y × S_R) ↦ (ω n).1)
      (fstLumpedKernel P r₀) (markovChainLaw ν P) :=
  isMarkovChain_piLE_of_cameron_of_section ν P measurable_fst
    (measurable_id.prodMk measurable_const : Measurable fun y : S_Y ↦ (y, r₀)) (fun _ ↦ rfl) hP

/-- Product-projection specialization of
`condExp_add_aggregated_eq_condExp_present_of_cameron_of_section`. -/
theorem condExp_add_aggregated_eq_condExp_present_of_cameron_fst (ν : Measure (S_Y × S_R))
    [IsFiniteMeasure ν] (P : Kernel (S_Y × S_R) (S_Y × S_R)) [IsMarkovKernel P] (r₀ : S_R)
    (hP : IsCameronLumpable P Prod.fst) (n k : ℕ) {g : S_Y → ℝ} (hg : Measurable g)
    (hb : ∃ C : ℝ, ∀ y : S_Y, ‖g y‖ ≤ C) :
    (markovChainLaw ν P)[fun ω : ℕ → S_Y × S_R ↦ g (ω (n + k)).1 |
        aggregatedFiltration Prod.fst measurable_fst n] =ᵐ[markovChainLaw ν P]
      (markovChainLaw ν P)[fun ω : ℕ → S_Y × S_R ↦ g (ω (n + k)).1 |
        MeasurableSpace.comap (fun ω : ℕ → S_Y × S_R ↦ (ω n).1) inferInstance] :=
  condExp_add_aggregated_eq_condExp_present_of_cameron_of_section ν P measurable_fst
    (measurable_id.prodMk measurable_const : Measurable fun y : S_Y ↦ (y, r₀))
    (fun _ ↦ rfl) hP n k hg hb

end ProductProjection

section ContinuousWitness

/-- Lebesgue measure restricted to $(0, 1]$, forming the canonical non-atomic probability measure
for continuous-state Markov examples. -/
def unitLeb : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance instIsProbabilityMeasureUnitLeb : IsProbabilityMeasure unitLeb := by
  refine ⟨?_⟩
  rw [unitLeb, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

instance instNullSingletonClassUnitLeb : NullSingletonClass unitLeb := by
  refine ⟨fun x ↦ ?_⟩
  rw [unitLeb, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

/-- Continuous-state Markov kernel on $\mathbb{R} \times \mathbb{R}$ mapping $(v, z)$ to the law
of $(v/2 + T_1/2,\, (v + z)/4 + T_2/2)$ where $(T_1, T_2) \sim \mathrm{unitLeb} \otimes
\mathrm{unitLeb}$. -/
def continuousPairKernel : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (Kernel.id.prod (Kernel.const (ℝ × ℝ) (unitLeb.prod unitLeb))).map
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2))

instance instIsMarkovKernelContinuousPairKernel : IsMarkovKernel continuousPairKernel :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Non-atomic initial probability measure `unitLeb ×ₘ unitLeb` on $(0, 1]^2 \subseteq
\mathbb{R}^2$. -/
def continuousPairInit : Measure (ℝ × ℝ) := unitLeb.prod unitLeb

instance instIsProbabilityMeasureContinuousPairInit : IsProbabilityMeasure continuousPairInit := by
  rw [continuousPairInit]; infer_instance

/-- `continuousPairInit` has zero singleton masses (non-atomic continuous initial distribution).
-/
theorem nullSingletonClass_continuousPairInit : NullSingletonClass continuousPairInit := by
  refine ⟨fun p ↦ ?_⟩
  rw [continuousPairInit, Measure.prod_apply (measurableSet_singleton p)]
  have hfun : (fun x : ℝ ↦ unitLeb (Prod.mk x ⁻¹' ({p} : Set (ℝ × ℝ)))) = fun _ ↦ 0 := by
    ext x
    have hsub : Prod.mk x ⁻¹' ({p} : Set (ℝ × ℝ)) ⊆ {p.2} := by
      intro y hy; exact (Prod.ext_iff.1 hy).2
    exact measure_mono_null hsub (measure_singleton p.2)
  rw [hfun, lintegral_zero]

private theorem continuousPairKernel_map_fst (p : ℝ × ℝ) :
    (continuousPairKernel p).map Prod.fst = unitLeb.map (fun t : ℝ ↦ p.1 / 2 + t / 2) := by
  have hm1 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2) := by fun_prop
  rw [continuousPairKernel, Kernel.map_apply _ hm1, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.map_map measurable_fst hm1]
  have hcomp : Prod.fst ∘ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2)) =
      fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 / 2 + q.2.1 / 2 := rfl
  rw [hcomp]
  ext B hB
  have hmp1 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 / 2 + q.2.1 / 2 := by fun_prop
  have hmp2 : Measurable fun t : ℝ ↦ p.1 / 2 + t / 2 := by fun_prop
  rw [Measure.map_apply hmp1 hB, Measure.map_apply hmp2 hB,
    Measure.prod_apply (hB.preimage hmp1), lintegral_dirac]
  have hpre : Prod.mk p ⁻¹' ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 / 2 + q.2.1 / 2) ⁻¹' B) =
      ((fun t : ℝ ↦ p.1 / 2 + t / 2) ⁻¹' B) ×ˢ Set.univ := by
    ext t; simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

/-- `continuousPairKernel` is Cameron lumpable with respect to the continuous projection
`Prod.fst : ℝ × ℝ → ℝ`. -/
theorem isCameronLumpable_continuousPairKernel :
    IsCameronLumpable continuousPairKernel Prod.fst := by
  refine (isCameronLumpable_iff_isBurkeRosenblattLumpable_of_section measurable_fst
    (by fun_prop : Measurable fun x : ℝ ↦ (x, (0 : ℝ))) (fun _ ↦ rfl)).2 ?_
  refine (isBurkeRosenblattLumpable_iff continuousPairKernel Prod.fst).2 fun p p' hpp' ↦ ?_
  rw [continuousPairKernel_map_fst p, continuousPairKernel_map_fst p', hpp']

/-- Non-degeneracy along fibers: `continuousPairKernel` genuinely depends on the second
coordinate $z$, so $(0, 0)$ and $(0, 2)$ produce distinct transition distributions despite having
the same `Prod.fst` projection. -/
theorem continuousPairKernel_fiber_nontrivial :
    continuousPairKernel (0, 0) ≠ continuousPairKernel (0, 2) := by
  intro heq
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ 1 / 2}
  have hA : MeasurableSet A := measurableSet_le measurable_snd measurable_const
  have hm1 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2) := by fun_prop
  have hval := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ A) heq
  rw [continuousPairKernel, Kernel.map_apply _ hm1, Kernel.map_apply _ hm1, Kernel.prod_apply,
    Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply] at hval
  simp_rw [Kernel.const_apply, Measure.map_apply hm1 hA,
    Measure.prod_apply (hA.preimage hm1), lintegral_dirac] at hval
  have hleft : (unitLeb.prod unitLeb)
      (Prod.mk (0, 0) ⁻¹' ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2)) ⁻¹' A)) = 1 := by
    have hpre : Prod.mk (0, 0) ⁻¹' ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2)) ⁻¹' A) =
        Set.univ ×ˢ {t₂ : ℝ | t₂ / 2 ≤ 1 / 2} := by
      ext t; simp [A]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      unitLeb, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {t₂ : ℝ | t₂ / 2 ≤ 1 / 2} := by
      intro x hx; change x / 2 ≤ 1 / 2; linarith [hx.2]
    rw [Set.inter_eq_right.2 hsub, Real.volume_Ioc]; norm_num
  have hright : (unitLeb.prod unitLeb)
      (Prod.mk (0, 2) ⁻¹' ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2)) ⁻¹' A)) = 0 := by
    have hpre : Prod.mk (0, 2) ⁻¹' ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (q.1.1 / 2 + q.2.1 / 2, (q.1.1 + q.1.2) / 4 + q.2.2 / 2)) ⁻¹' A) =
        Set.univ ×ˢ {t₂ : ℝ | 1 / 2 + t₂ / 2 ≤ 1 / 2} := by
      ext t; simp [A]; norm_num
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      unitLeb, Measure.restrict_apply' measurableSet_Ioc]
    have hinter : {t₂ : ℝ | 1 / 2 + t₂ / 2 ≤ 1 / 2} ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hle, hx1, _⟩; linarith
    rw [hinter, measure_empty]
  rw [hleft, hright] at hval
  norm_num at hval

/-- The projected continuous process `Prod.fst (Z_n)` under `continuousPairInit` and
`continuousPairKernel` has exact Markov path law
`markovChainLaw unitLeb (fstLumpedKernel continuousPairKernel 0)`. -/
theorem aggregatedChainLaw_continuousPair_eq :
    aggregatedChainLaw continuousPairInit continuousPairKernel Prod.fst =
      markovChainLaw unitLeb (fstLumpedKernel continuousPairKernel 0) := by
  have hfst : continuousPairInit.map Prod.fst = unitLeb := by
    rw [continuousPairInit]; exact Measure.fst_prod
  simpa only [hfst] using
    cameron_aggregated_markov_fst continuousPairInit continuousPairKernel 0
      isCameronLumpable_continuousPairKernel

/-- The projected continuous process `n ↦ (Z_n).1` is a homogeneous Markov chain relative to its
aggregated history filtration. -/
theorem isMarkovChain_continuousPair :
    IsMarkovChain (aggregatedFiltration Prod.fst measurable_fst)
      (fun n (ω : ℕ → ℝ × ℝ) ↦ (ω n).1) (fstLumpedKernel continuousPairKernel 0)
      (markovChainLaw continuousPairInit continuousPairKernel) :=
  isMarkovChain_aggregated_of_cameron_fst continuousPairInit continuousPairKernel 0
    isCameronLumpable_continuousPairKernel

/-- Conditional-expectation Markov property for the continuous witness `continuousPairKernel`. -/
theorem condExp_continuousPair_markov (n k : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∃ C : ℝ, ∀ y : ℝ, ‖g y‖ ≤ C) :
    (markovChainLaw continuousPairInit continuousPairKernel)[
        fun ω : ℕ → ℝ × ℝ ↦ g (ω (n + k)).1 |
          aggregatedFiltration Prod.fst measurable_fst n]
      =ᵐ[markovChainLaw continuousPairInit continuousPairKernel]
        (markovChainLaw continuousPairInit continuousPairKernel)[
          fun ω : ℕ → ℝ × ℝ ↦ g (ω (n + k)).1 |
            MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ ↦ (ω n).1) inferInstance] :=
  condExp_add_aggregated_eq_condExp_present_of_cameron_fst continuousPairInit continuousPairKernel
    0 isCameronLumpable_continuousPairKernel n k hg hb

end ContinuousWitness

end ProbabilityTheory

end
