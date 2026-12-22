module

public import PaperLib.Dynamics.Random.RandomAttractor.Defs
public import PaperLib.Dynamics.Random.RandomAttractor.RandomSet

import PaperLib.Dynamics.Semigroup.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Random Pullback Omega-Limit Sets, Measurability, Invariance, and Attraction

This module develops pullback tail sets `PaperLib.Dynamics.pullbackTail`, random $\Omega$-limit
sets `PaperLib.Dynamics.randomOmegaLimit`, their measurable-projection regularity into the
completed $\sigma$-algebra, pointwise forward invariance, and invariance/attraction under compact
attraction in metric spaces:

1. **Pullback tails and random $\Omega$-limit sets**:
   $\mathrm{Tail}_B(T, \omega) = \bigcup_{t \ge T} \varphi(t, \vartheta_{-t}\omega)(B)$ and
   $\Omega_B(\omega) = \bigcap_{T \ge 0} \overline{\mathrm{Tail}_B(T, \omega)}$, with
   monotonicity, sequential characterization
   (`PaperLib.Dynamics.mem_randomOmegaLimit_iff_exists_seq`), and countable intersection
   representation (`PaperLib.Dynamics.randomOmegaLimit_eq_iInter_nat`).
2. **Measurable-projection regularity**:
   - `PaperLib.Dynamics.nullMeasurableSet_pullbackTail_subset_of_isClosed`: for Suslin (analytic)
     $B$, $T \ge 0$, and closed $F$, $\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq F\} \in
     \overline{\mathcal{F}}$.
   - `PaperLib.Dynamics.isEffrosMeasurable_null_closure_pullbackTail`,
     `PaperLib.Dynamics.measurableSet_graph_null_closure_pullbackTail`,
     `PaperLib.Dynamics.measurableSet_graph_null_randomOmegaLimit`, and
     `PaperLib.Dynamics.isEffrosMeasurable_null_randomOmegaLimit`: $\overline{\mathcal{F}}$-Effros
     measurability and $(\overline{\mathcal{F}} \otimes \mathcal{B}(E))$-graph measurability
     (and swapped $(\mathcal{B}(E) \otimes \overline{\mathcal{F}})$-graph measurability).
   - `PaperLib.Dynamics.nullMeasurableSet_pullbackTail_subset_cthickening`: for closed-valued
     $\mathcal{F}$-Effros-measurable $A$, $\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq
     A(\omega)^\delta\} \in \overline{\mathcal{F}}$.
3. **Invariance and compact attraction**:
   - `PaperLib.Dynamics.IsContinuousRDS.image_subset_randomOmegaLimit`: unconditional forward
     invariance $\varphi(s, \omega)(\Omega_B(\omega)) \subseteq \Omega_B(\vartheta_s\omega)$ for
     $s \ge 0$.
   - `PaperLib.Dynamics.randomOmegaLimit_subset_of_tendsto_compact`,
     `PaperLib.Dynamics.isCompact_randomOmegaLimit_of_tendsto_compact`,
     `PaperLib.Dynamics.tendsto_hausdorffESemidist_randomOmegaLimit_of_tendsto_compact`,
     `PaperLib.Dynamics.IsContinuousRDS.image_randomOmegaLimit_eq_of_tendsto_compact`, and
     `PaperLib.Dynamics.tendsto_hausdorffESemidist_of_subset_randomOmegaLimit`: full invariance
     and pullback attraction whenever a compact deterministic set attracts the pullback tail.
4. **Nontrivial witnesses**: positive contraction witness
   (`PaperLib.Dynamics.randomOmegaLimit_expContraction`) and empty-limit drift witness
   (`PaperLib.Dynamics.randomOmegaLimit_add_right`).

## Main declarations

- `PaperLib.Dynamics.pullbackTail`, `PaperLib.Dynamics.pullbackTail_def`,
  `PaperLib.Dynamics.mem_pullbackTail_iff`, `PaperLib.Dynamics.randomOmegaLimit`,
  `PaperLib.Dynamics.randomOmegaLimit_def`, `PaperLib.Dynamics.mem_randomOmegaLimit_iff`,
  `PaperLib.Dynamics.isClosed_randomOmegaLimit`,
  `PaperLib.Dynamics.randomOmegaLimit_eq_iInter_nat`,
  `PaperLib.Dynamics.mem_randomOmegaLimit_iff_exists_seq`.
- `PaperLib.Dynamics.nullMeasurableSet_pullbackTail_subset_of_isClosed`,
  `PaperLib.Dynamics.isEffrosMeasurable_null_closure_pullbackTail`,
  `PaperLib.Dynamics.measurableSet_graph_null_closure_pullbackTail`,
  `PaperLib.Dynamics.measurableSet_graph_null_randomOmegaLimit`,
  `PaperLib.Dynamics.isEffrosMeasurable_null_randomOmegaLimit`,
  `PaperLib.Dynamics.nullMeasurableSet_pullbackTail_subset_cthickening`.
- `PaperLib.Dynamics.IsContinuousRDS.image_subset_randomOmegaLimit`,
  `PaperLib.Dynamics.randomOmegaLimit_subset_of_tendsto_compact`,
  `PaperLib.Dynamics.isCompact_randomOmegaLimit_of_tendsto_compact`,
  `PaperLib.Dynamics.tendsto_hausdorffESemidist_randomOmegaLimit_of_tendsto_compact`,
  `PaperLib.Dynamics.IsContinuousRDS.image_randomOmegaLimit_eq_of_tendsto_compact`,
  `PaperLib.Dynamics.tendsto_hausdorffESemidist_of_subset_randomOmegaLimit`.
- `PaperLib.Dynamics.randomOmegaLimit_expContraction`,
  `PaperLib.Dynamics.randomOmegaLimit_add_right`.

## References

* Hans Crauel, Sarah Geiss, Michael Scheutzow, *Correction to: Criteria for Strong and Weak
  Random Attractors*, arXiv:2309.00571 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Pullback tails and random $\Omega$-limit sets -/

section PullbackAndOmegaLimit

/-- The pullback tail $\mathrm{Tail}_B(T, \omega) :=
\bigcup_{t \ge T} \varphi(t, \vartheta_{-t}\omega)(B)$ of a subset $B \subseteq E$ from
time $T$ onward. -/
@[expose] def pullbackTail {Ω E : Type*} (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω)
    (B : Set E) (T : ℝ) (ω : Ω) : Set E :=
  ⋃ (t : ℝ) (_ : T ≤ t), φ t (ϑ (-t) ω) '' B

/-- Definitional unfolding of `PaperLib.Dynamics.pullbackTail`. -/
lemma pullbackTail_def {Ω E : Type*} (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω)
    (B : Set E) (T : ℝ) (ω : Ω) :
    pullbackTail φ ϑ B T ω = ⋃ (t : ℝ) (_ : T ≤ t), φ t (ϑ (-t) ω) '' B :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.pullbackTail`. -/
@[grind =]
lemma mem_pullbackTail_iff {Ω E : Type*} {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {B : Set E} {T : ℝ} {ω : Ω} {x : E} :
    x ∈ pullbackTail φ ϑ B T ω ↔ ∃ t ≥ T, ∃ b ∈ B, φ t (ϑ (-t) ω) b = x := by
  simp [pullbackTail]

/-- Pullback tails are monotone in the initial subset $B$. -/
lemma pullbackTail_mono_left {Ω E : Type*} (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω)
    {B₁ B₂ : Set E} (hB : B₁ ⊆ B₂) (T : ℝ) (ω : Ω) :
    pullbackTail φ ϑ B₁ T ω ⊆ pullbackTail φ ϑ B₂ T ω :=
  Set.iUnion₂_mono fun _ _ ↦ Set.image_mono hB

/-- Pullback tails shrink as the start time $T$ increases. -/
lemma pullbackTail_antitone_time {Ω E : Type*} (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω)
    (B : Set E) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (ω : Ω) :
    pullbackTail φ ϑ B T₂ ω ⊆ pullbackTail φ ϑ B T₁ ω :=
  Set.iUnion₂_subset fun t ht ↦ Set.subset_iUnion₂ (s := fun t _ ↦ φ t (ϑ (-t) ω) '' B) t
    (hT.trans ht)

/-- The pullback tail of the empty set is empty. -/
@[simp]
lemma pullbackTail_empty {Ω E : Type*} (φ : ℝ → Ω → E → E) (ϑ : ℝ → Ω → Ω)
    (T : ℝ) (ω : Ω) : pullbackTail φ ϑ ∅ T ω = ∅ := by
  ext x
  simp [mem_pullbackTail_iff]

/-- The random pullback $\Omega$-limit set $\Omega_B(\omega) :=
\bigcap_{T \ge 0} \overline{\bigcup_{t \ge T} \varphi(t, \vartheta_{-t}\omega)(B)}$. -/
@[expose] def randomOmegaLimit {Ω E : Type*} [TopologicalSpace E] (φ : ℝ → Ω → E → E)
    (ϑ : ℝ → Ω → Ω) (B : Set E) (ω : Ω) : Set E :=
  ⋂ (T : ℝ) (_ : 0 ≤ T), closure (pullbackTail φ ϑ B T ω)

/-- Definitional unfolding of `PaperLib.Dynamics.randomOmegaLimit`. -/
lemma randomOmegaLimit_def {Ω E : Type*} [TopologicalSpace E] (φ : ℝ → Ω → E → E)
    (ϑ : ℝ → Ω → Ω) (B : Set E) (ω : Ω) :
    randomOmegaLimit φ ϑ B ω = ⋂ (T : ℝ) (_ : 0 ≤ T), closure (pullbackTail φ ϑ B T ω) :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.randomOmegaLimit`. -/
@[grind =]
lemma mem_randomOmegaLimit_iff {Ω E : Type*} [TopologicalSpace E] {φ : ℝ → Ω → E → E}
    {ϑ : ℝ → Ω → Ω} {B : Set E} {ω : Ω} {x : E} :
    x ∈ randomOmegaLimit φ ϑ B ω ↔ ∀ T ≥ 0, x ∈ closure (pullbackTail φ ϑ B T ω) := by
  simp [randomOmegaLimit]

/-- Every fiber $\Omega_B(\omega)$ of the random $\Omega$-limit set is closed. -/
lemma isClosed_randomOmegaLimit {Ω E : Type*} [TopologicalSpace E] (φ : ℝ → Ω → E → E)
    (ϑ : ℝ → Ω → Ω) (B : Set E) (ω : Ω) :
    IsClosed (randomOmegaLimit φ ϑ B ω) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Random $\Omega$-limit sets are monotone in the initial subset $B$. -/
lemma randomOmegaLimit_mono_left {Ω E : Type*} [TopologicalSpace E] (φ : ℝ → Ω → E → E)
    (ϑ : ℝ → Ω → Ω) {B₁ B₂ : Set E} (hB : B₁ ⊆ B₂) (ω : Ω) :
    randomOmegaLimit φ ϑ B₁ ω ⊆ randomOmegaLimit φ ϑ B₂ ω :=
  Set.iInter₂_mono fun T _ ↦ closure_mono (pullbackTail_mono_left φ ϑ hB T ω)

/-- The random $\Omega$-limit set of the empty set is empty. -/
@[simp]
lemma randomOmegaLimit_empty {Ω E : Type*} [TopologicalSpace E] (φ : ℝ → Ω → E → E)
    (ϑ : ℝ → Ω → Ω) (ω : Ω) :
    randomOmegaLimit φ ϑ ∅ ω = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ by simpa using (mem_randomOmegaLimit_iff.mp hx) 0 le_rfl

/-- Countable natural-number intersection formula $\Omega_B(\omega) =
\bigcap_{n \in \mathbb{N}} \overline{\mathrm{Tail}_B(n, \omega)}$. -/
lemma randomOmegaLimit_eq_iInter_nat {Ω E : Type*} [TopologicalSpace E] (φ : ℝ → Ω → E → E)
    (ϑ : ℝ → Ω → Ω) (B : Set E) (ω : Ω) :
    randomOmegaLimit φ ϑ B ω = ⋂ n : ℕ, closure (pullbackTail φ ϑ B n ω) := by
  ext x
  simp only [mem_randomOmegaLimit_iff, Set.mem_iInter]
  refine ⟨fun h n ↦ h n (Nat.cast_nonneg n), fun h T _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact closure_mono (pullbackTail_antitone_time φ ϑ B hn ω) (h n)

/-- Sequential characterization of membership in $\Omega_B(\omega)$ on any pseudometric space:
$x \in \Omega_B(\omega)$ if and only if there exist $t_n \to \infty$ and $b_n \in B$ with
$\varphi(t_n, \vartheta_{-t_n}\omega)(b_n) \to x$. -/
lemma mem_randomOmegaLimit_iff_exists_seq {Ω E : Type*} [PseudoMetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {B : Set E} {ω : Ω} {x : E} :
    x ∈ randomOmegaLimit φ ϑ B ω ↔
      ∃ (t : ℕ → ℝ) (b : ℕ → E), (∀ n : ℕ, b n ∈ B) ∧
        Tendsto t atTop atTop ∧
        Tendsto (fun n : ℕ ↦ φ (t n) (ϑ (-(t n)) ω) (b n)) atTop (𝓝 x) := by
  constructor
  · intro hx
    rw [mem_randomOmegaLimit_iff] at hx
    have hstep : ∀ n : ℕ, ∃ (t : ℝ) (b : E), (n : ℝ) ≤ t ∧ b ∈ B ∧
        dist (φ t (ϑ (-t) ω) b) x < 1 / ((n : ℝ) + 1) := by
      intro n
      have hx_cl := hx n (Nat.cast_nonneg n)
      obtain ⟨y, hy_tail, hy_dist⟩ :=
        Metric.mem_closure_iff.mp hx_cl (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨t, ht, b, hb, rfl⟩ := mem_pullbackTail_iff.mp hy_tail
      exact ⟨t, b, ht, hb, by simpa [dist_comm] using hy_dist⟩
    choose t b ht hb hdist using hstep
    refine ⟨t, b, hb, tendsto_atTop_mono ht tendsto_natCast_atTop_atTop, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
  · rintro ⟨t, b, hb, ht_top, hlim⟩
    rw [mem_randomOmegaLimit_iff]
    intro T _
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T |> ht_top.eventually] with n hn
    exact mem_pullbackTail_iff.mpr ⟨t n, hn, b n, hb n, rfl⟩

end PullbackAndOmegaLimit

/-! ### 2. Measurability via measurable projection -/

section Measurability

/-- Over an $s$-finite measure space $(\Omega, \mathcal{F}, P)$ and a Polish Borel space $E$,
for any Suslin subset $B \subseteq E$, $T \ge 0$, and closed $F \subseteq E$, the event
$\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq F\}$ belongs to the $P$-completion
$\overline{\mathcal{F}}$. -/
theorem nullMeasurableSet_pullbackTail_subset_of_isClosed
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) {T : ℝ} (hT : 0 ≤ T)
    {F : Set E} (hF : IsClosed F) :
    NullMeasurableSet {ω | pullbackTail φ ϑ B T ω ⊆ F} P := by
  have hSuslin_T : IsSuslinSpace (Set.Ici T) := isClosed_Ici.isSuslinSpace
  have hSuslin_B : IsSuslinSpace B := hB.isSuslinSpace
  let f : Ω × (Set.Ici T × B) → E := fun p ↦ φ p.2.1.val (ϑ (-p.2.1.val) p.1) p.2.2.val
  have hf_meas : Measurable f := by
    let g : Ω × (Set.Ici T × B) → Set.Ici (0 : ℝ) × Ω × E :=
      fun p ↦ (⟨p.2.1.val, hT.trans p.2.1.property⟩, p.1, p.2.2.val)
    have hg_meas : Measurable g :=
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).subtype_mk).prodMk
        (measurable_fst.prodMk
          (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))
    exact (hφ.measurable_pullback_joint hϑ_meas).comp hg_meas
  let G : Set (Ω × (Set.Ici T × B)) := f ⁻¹' Fᶜ
  have hG_meas : MeasurableSet G := hf_meas hF.measurableSet.compl
  have h_compl_eq : {ω | pullbackTail φ ϑ B T ω ⊆ F}ᶜ = Prod.fst '' G := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset, mem_pullbackTail_iff,
      Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨x, ⟨t, ht, b, hb, rfl⟩, hxF⟩
      exact ⟨⟨t, ht⟩, ⟨b, hb⟩, hxF⟩
    · rintro ⟨⟨t, ht⟩, ⟨b, hb⟩, hxF⟩
      exact ⟨f (ω, ⟨t, ht⟩, ⟨b, hb⟩), ⟨t, ht, b, hb, rfl⟩, hxF⟩
  have h_null : NullMeasurableSet (Prod.fst '' G) P := hG_meas.nullMeasurableSet_fst_image P
  exact NullMeasurableSet.of_compl (h_compl_eq ▸ h_null)

/-- For any Suslin subset $B \subseteq E$ and $T \ge 0$, the pullback-tail closure
$\omega \mapsto \overline{\mathrm{Tail}_B(T, \omega)}$ is $\overline{\mathcal{F}}$-Effros
measurable. -/
theorem isEffrosMeasurable_null_closure_pullbackTail
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) {T : ℝ} (hT : 0 ≤ T) :
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _
      (fun ω ↦ closure (pullbackTail φ ϑ B T ω)) := by
  intro U hU
  change NullMeasurableSet (SetValuedMap.preimage (fun ω ↦ closure (pullbackTail φ ϑ B T ω)) U) P
  have h_eq : SetValuedMap.preimage (fun ω ↦ closure (pullbackTail φ ϑ B T ω)) U =
      {ω | pullbackTail φ ϑ B T ω ⊆ Uᶜ}ᶜ := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, closure_inter_open_nonempty_iff hU,
      Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset, Set.mem_compl_iff, not_not]
    exact Iff.rfl
  rw [h_eq]
  exact (nullMeasurableSet_pullbackTail_subset_of_isClosed P hφ hϑ_meas hB hT
    hU.isClosed_compl).compl

/-- For any Suslin subset $B \subseteq E$ and $T \ge 0$, the pullback-tail closure graph
$\{(\omega, x) \mid x \in \overline{\mathrm{Tail}_B(T, \omega)}\}$ is
$(\overline{\mathcal{F}} \otimes \mathcal{B}(E))$-measurable. -/
theorem measurableSet_graph_null_closure_pullbackTail
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) {T : ℝ} (hT : 0 ≤ T) :
    @MeasurableSet (MeasureTheory.NullMeasurableSpace Ω P × E) _
      (SetValuedMap.graph (fun ω ↦ closure (pullbackTail φ ϑ B T ω))) :=
  (isEffrosMeasurable_null_closure_pullbackTail P hφ hϑ_meas hB hT).measurableSet_graph
    fun _ ↦ isClosed_closure

/-- For any Suslin subset $B \subseteq E$, the graph $\{(\omega, x) \mid x \in \Omega_B(\omega)\}$
of the random $\Omega$-limit set is $(\overline{\mathcal{F}} \otimes \mathcal{B}(E))$-measurable.
-/
theorem measurableSet_graph_null_randomOmegaLimit
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) :
    @MeasurableSet (MeasureTheory.NullMeasurableSpace Ω P × E) _
      (SetValuedMap.graph (randomOmegaLimit φ ϑ B)) := by
  have h_eq : @SetValuedMap.graph (MeasureTheory.NullMeasurableSpace Ω P) E
      (randomOmegaLimit φ ϑ B) =
      ⋂ n : ℕ, @SetValuedMap.graph (MeasureTheory.NullMeasurableSpace Ω P) E
        (fun ω ↦ closure (pullbackTail φ ϑ B n ω)) := by
    ext ⟨ω, x⟩
    simp only [SetValuedMap.mem_graph_iff, Set.mem_iInter]
    let ω' : Ω := ω
    change x ∈ randomOmegaLimit φ ϑ B ω' ↔ ∀ n : ℕ, x ∈ closure (pullbackTail φ ϑ B n ω')
    rw [randomOmegaLimit_eq_iInter_nat φ ϑ B ω', Set.mem_iInter]
  rw [h_eq]
  refine MeasurableSet.iInter fun n ↦ ?_
  exact measurableSet_graph_null_closure_pullbackTail P hφ hϑ_meas hB (Nat.cast_nonneg n)

/-- Swapped-coordinate graph measurability: $\{ (x, \omega) \mid x \in \Omega_B(\omega) \} \in
\mathcal{B}(E) \otimes \overline{\mathcal{F}}$. -/
theorem measurableSet_swap_graph_null_randomOmegaLimit
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) :
    @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
      {p : E × MeasureTheory.NullMeasurableSpace Ω P | p.1 ∈ randomOmegaLimit φ ϑ B p.2} := by
  change @MeasurableSet (E × MeasureTheory.NullMeasurableSpace Ω P) _
    ((Prod.swap : E × NullMeasurableSpace Ω P → NullMeasurableSpace Ω P × E) ⁻¹'
      SetValuedMap.graph (randomOmegaLimit φ ϑ B))
  exact (@measurable_swap E (NullMeasurableSpace Ω P) _ _)
    (measurableSet_graph_null_randomOmegaLimit P hφ hϑ_meas hB)

/-- Over any finite measure space $(\Omega, \mathcal{F}, P)$, the random $\Omega$-limit set
$\omega \mapsto \Omega_B(\omega)$ of a Suslin subset $B \subseteq E$ is closed-valued and
$\overline{\mathcal{F}}$-Effros measurable. -/
theorem isEffrosMeasurable_null_randomOmegaLimit
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {B : Set E} (hB : AnalyticSet B) :
    @MeasureTheory.IsEffrosMeasurable (MeasureTheory.NullMeasurableSpace Ω P) E _ _
      (randomOmegaLimit φ ϑ B) := by
  have : IsFiniteMeasure P.completion := ⟨by
    change P Set.univ < ∞
    exact measure_lt_top P Set.univ⟩
  exact @MeasureTheory.isEffrosMeasurable_of_measurableSet_graph
    (MeasureTheory.NullMeasurableSpace Ω P) E _ _ _ _ _ P.completion _ _ _
    (measurableSet_graph_null_randomOmegaLimit P hφ hϑ_meas hB)

/-- For any closed-valued $\mathcal{F}$-Effros-measurable random set $A$, Suslin set
$B \subseteq E$, $T \ge 0$, and radius $\delta \in \mathbb{R}$, the event
$\{\omega \mid \mathrm{Tail}_B(T, \omega) \subseteq A(\omega)^\delta\}$ belongs to the
$P$-completion $\overline{\mathcal{F}}$. -/
theorem nullMeasurableSet_pullbackTail_subset_cthickening
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ_meas : Measurable (Function.uncurry ϑ))
    {A : Ω → Set E} (hA_closed : ∀ ω, IsClosed (A ω)) (hA_meas : IsEffrosMeasurable A)
    {B : Set E} (hB : AnalyticSet B) {T : ℝ} (hT : 0 ≤ T) (δ : ℝ) :
    NullMeasurableSet {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ (A ω)} P := by
  have hSuslin_T : IsSuslinSpace (Set.Ici T) := isClosed_Ici.isSuslinSpace
  have hSuslin_B : IsSuslinSpace B := hB.isSuslinSpace
  let f : Ω × (Set.Ici T × B) → E := fun p ↦ φ p.2.1.val (ϑ (-p.2.1.val) p.1) p.2.2.val
  have hf_meas : Measurable f := by
    let g : Ω × (Set.Ici T × B) → Set.Ici (0 : ℝ) × Ω × E :=
      fun p ↦ (⟨p.2.1.val, hT.trans p.2.1.property⟩, p.1, p.2.2.val)
    have hg_meas : Measurable g :=
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).subtype_mk).prodMk
        (measurable_fst.prodMk
          (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))
    exact (hφ.measurable_pullback_joint hϑ_meas).comp hg_meas
  have hdist_meas : Measurable (fun p : Ω × (Set.Ici T × B) ↦
      Metric.infEDist (f p) (A p.1)) :=
    (PaperLib.MeasureTheory.measurable_infEDist_of_isEffrosMeasurable hA_closed hA_meas).comp
      (measurable_fst.prodMk hf_meas)
  let G : Set (Ω × (Set.Ici T × B)) := {p | ENNReal.ofReal δ < Metric.infEDist (f p) (A p.1)}
  have hG_meas : MeasurableSet G := hdist_meas measurableSet_Ioi
  have h_compl_eq :
      {ω | pullbackTail φ ϑ B T ω ⊆ Metric.cthickening δ (A ω)}ᶜ = Prod.fst '' G := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset, mem_pullbackTail_iff,
      Metric.mem_cthickening_iff, not_le, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right, G]
    constructor
    · rintro ⟨x, ⟨t, ht, b, hb, rfl⟩, hx⟩
      exact ⟨⟨t, ht⟩, ⟨b, hb⟩, hx⟩
    · rintro ⟨⟨t, ht⟩, ⟨b, hb⟩, hx⟩
      exact ⟨f (ω, ⟨t, ht⟩, ⟨b, hb⟩), ⟨t, ht, b, hb, rfl⟩, hx⟩
  exact NullMeasurableSet.of_compl (h_compl_eq ▸ hG_meas.nullMeasurableSet_fst_image P)

end Measurability

/-! ### 3. Pointwise invariance and compact attraction of $\Omega_B$ -/

section InvarianceAndAttraction

/-- Unconditional forward invariance of the random $\Omega$-limit set:
$\varphi(s, \omega)(\Omega_B(\omega)) \subseteq \Omega_B(\vartheta_s\omega)$ for all
$s \ge 0$ and $\omega \in \Omega$. -/
theorem IsContinuousRDS.image_subset_randomOmegaLimit
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P)
    (B : Set E) {s : ℝ} (hs : 0 ≤ s) (ω : Ω) :
    φ s ω '' randomOmegaLimit φ ϑ B ω ⊆ randomOmegaLimit φ ϑ B (ϑ s ω) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_randomOmegaLimit_iff]
  intro T hT
  have hx_cl : x ∈ closure (pullbackTail φ ϑ B T ω) := (mem_randomOmegaLimit_iff.mp hx) T hT
  have himg_cl : φ s ω x ∈ closure (φ s ω '' pullbackTail φ ϑ B T ω) :=
    image_closure_subset_closure_image (hφ.continuous_space hs ω) ⟨x, hx_cl, rfl⟩
  refine closure_mono ?_ himg_cl
  rintro _ ⟨_, hy_tail, rfl⟩
  obtain ⟨t, ht, b, hb, rfl⟩ := mem_pullbackTail_iff.mp hy_tail
  have ht0 : 0 ≤ t := hT.trans ht
  refine mem_pullbackTail_iff.mpr ⟨s + t, by linarith, b, hb, ?_⟩
  have hshift : ϑ (-(s + t)) (ϑ s ω) = ϑ (-t) ω := by
    rw [hϑ.map_neg_add s t (ϑ s ω), hϑ.neg_apply_self s ω]
  rw [hshift, hφ.cocycle hs ht0 (ϑ (-t) ω) b, hϑ.apply_neg_self t ω]

/-- If a compact set $C \subseteq E$ attracts $\varphi(t, \vartheta_{-t}\omega)(B)$ as
$t \to \infty$, then $\Omega_B(\omega) \subseteq C$. -/
theorem randomOmegaLimit_subset_of_tendsto_compact
    {Ω E : Type*} [MetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {B C : Set E} (hC : IsCompact C) {ω : Ω}
    (htend : Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C)
      atTop (𝓝 0)) :
    randomOmegaLimit φ ϑ B ω ⊆ C := by
  intro x hx
  obtain ⟨t, b, hb, ht_top, hlim⟩ := mem_randomOmegaLimit_iff_exists_seq.mp hx
  have h_inf : Tendsto (fun n : ℕ ↦ Metric.infEDist (φ (t n) (ϑ (-(t n)) ω) (b n)) C)
      atTop (𝓝 0) := by
    have hcomp : Tendsto
        (fun n : ℕ ↦ Metric.hausdorffESemidist (φ (t n) (ϑ (-(t n)) ω) '' B) C)
        atTop (𝓝 0) := htend.comp ht_top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun _ ↦ zero_le)
      (fun n ↦ Metric.infEDist_le_hausdorffESemidist ⟨b n, hb n, rfl⟩)
  have h_inf_x : Tendsto (fun n : ℕ ↦ Metric.infEDist (φ (t n) (ϑ (-(t n)) ω) (b n)) C)
      atTop (𝓝 (Metric.infEDist x C)) :=
    (Metric.continuous_infEDist.tendsto x).comp hlim
  have hzero : Metric.infEDist x C = 0 := tendsto_nhds_unique h_inf_x h_inf
  rw [← hC.isClosed.closure_eq]
  exact Metric.mem_closure_iff_infEDist_zero.mpr hzero

/-- If a compact set $C \subseteq E$ attracts $\varphi(t, \vartheta_{-t}\omega)(B)$ as
$t \to \infty$, then $\Omega_B(\omega)$ is compact. -/
theorem isCompact_randomOmegaLimit_of_tendsto_compact
    {Ω E : Type*} [MetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {B C : Set E} (hC : IsCompact C) {ω : Ω}
    (htend : Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C)
      atTop (𝓝 0)) :
    IsCompact (randomOmegaLimit φ ϑ B ω) :=
  hC.of_isClosed_subset (isClosed_randomOmegaLimit φ ϑ B ω)
    (randomOmegaLimit_subset_of_tendsto_compact hC htend)

private lemma tendsto_edist_zero_of_tendsto_nhds {E : Type*} [MetricSpace E]
    {u : ℕ → E} {c : E} (hu : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ edist (u n) c) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ ↦ dist (u n) c) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hu
  have he : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (dist (u n) c)) atTop (𝓝 0) := by
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hd
  exact he.congr fun n ↦ (edist_dist (u n) c).symm

/-- Pointwise attraction to $\Omega_B(\omega)$ whenever a compact set $C \subseteq E$ attracts
the pullback trajectory $\varphi(t, \vartheta_{-t}\omega)(B)$. -/
theorem tendsto_hausdorffESemidist_randomOmegaLimit_of_tendsto_compact
    {Ω E : Type*} [MetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {B C : Set E} (hC : IsCompact C) {ω : Ω}
    (htend : Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C)
      atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
        Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) (randomOmegaLimit φ ϑ B ω))
      atTop (𝓝 0) := by
  by_contra hnot
  rw [ENNReal.tendsto_nhds_zero] at hnot
  push Not at hnot
  obtain ⟨r, hr_pos, hr_freq⟩ := hnot
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < r := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have hr_real : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' hr_top
      refine ⟨r.toReal / 2, half_pos hr_real, ?_⟩
      nth_rw 2 [← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_real).mpr (half_lt_self hr_real)
  have hstep : ∀ n : ℕ, ∃ t ≥ (n : ℝ), ∃ b ∈ B,
      ENNReal.ofReal δ < Metric.infEDist (φ t (ϑ (-t) ω) b) (randomOmegaLimit φ ϑ B ω) := by
    intro n
    rw [Filter.frequently_atTop] at hr_freq
    obtain ⟨t, ht, hle⟩ := hr_freq n
    obtain ⟨x, hx, hlt⟩ :=
      Metric.lt_hausdorffESemidist_iff.mp (hδ_lt.trans hle)
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨t, ht, b, hb, hlt⟩
  choose t ht b hb hdist using hstep
  have h_inf_tend : Tendsto
      (fun n : ℕ ↦ Metric.hausdorffESemidist (φ (t n) (ϑ (-(t n)) ω) '' B) C)
      atTop (𝓝 0) :=
    htend.comp (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop)
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      Metric.hausdorffESemidist (φ (t n) (ϑ (-(t n)) ω) '' B) C < 1 :=
    h_inf_tend.eventually (Iio_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_lt
  have hC_step : ∀ k : ℕ, ∃ c ∈ C,
      edist (φ (t (k + N)) (ϑ (-(t (k + N))) ω) (b (k + N))) c <
        Metric.hausdorffESemidist (φ (t (k + N)) (ϑ (-(t (k + N))) ω) '' B) C +
          1 / ((k : ℝ≥0∞) + 1) := by
    intro k
    have hlt_top : Metric.hausdorffESemidist (φ (t (k + N)) (ϑ (-(t (k + N))) ω) '' B) C <
        Metric.hausdorffESemidist (φ (t (k + N)) (ϑ (-(t (k + N))) ω) '' B) C +
          1 / ((k : ℝ≥0∞) + 1) :=
      ENNReal.lt_add_right
        ((hN (k + N) (Nat.le_add_left N k)).trans ENNReal.one_lt_top).ne (by simp)
    exact Metric.exists_edist_lt_of_hausdorffESemidist_lt
      (s := φ (t (k + N)) (ϑ (-(t (k + N))) ω) '' B) ⟨b (k + N), hb (k + N), rfl⟩ hlt_top
  choose c hc hcdist using hC_step
  obtain ⟨c₀, -, φ', hφ'_strict, hφ'_lim⟩ := hC.tendsto_subseq hc
  have hφ'_add : Tendsto (fun m : ℕ ↦ φ' m + N) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_add_right (φ' m) N) hφ'_strict.tendsto_atTop
  have hx_tend : Tendsto (fun m : ℕ ↦
      φ (t (φ' m + N)) (ϑ (-(t (φ' m + N))) ω) (b (φ' m + N))) atTop (𝓝 c₀) := by
    rw [EMetric.tendsto_nhds]
    have h_tri : ∀ m : ℕ,
        edist (φ (t (φ' m + N)) (ϑ (-(t (φ' m + N))) ω) (b (φ' m + N))) c₀ ≤
          Metric.hausdorffESemidist
            (φ (t (φ' m + N)) (ϑ (-(t (φ' m + N))) ω) '' B) C +
            1 / ((φ' m : ℝ≥0∞) + 1) + edist (c (φ' m)) c₀ := fun m ↦
      (edist_triangle _ (c (φ' m)) c₀).trans (add_le_add (hcdist (φ' m)).le le_rfl)
    have h1 : Tendsto (fun m : ℕ ↦ Metric.hausdorffESemidist
        (φ (t (φ' m + N)) (ϑ (-(t (φ' m + N))) ω) '' B) C) atTop (𝓝 0) :=
      h_inf_tend.comp hφ'_add
    have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ≥0∞) / ((φ' m : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [one_div, Function.comp_def] using hinv.comp hφ'_strict.tendsto_atTop
    have h3 : Tendsto (fun m : ℕ ↦ edist (c (φ' m)) c₀) atTop (𝓝 0) :=
      tendsto_edist_zero_of_tendsto_nhds hφ'_lim
    have hsum : Tendsto (fun m : ℕ ↦
        Metric.hausdorffESemidist
          (φ (t (φ' m + N)) (ϑ (-(t (φ' m + N))) ω) '' B) C +
          1 / ((φ' m : ℝ≥0∞) + 1) + edist (c (φ' m)) c₀) atTop (𝓝 (0 + 0 + 0)) :=
      (h1.add h2).add h3
    rw [zero_add, zero_add] at hsum
    intro ε hε
    filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with m hm
    exact (h_tri m).trans_lt hm
  have hc₀_mem : c₀ ∈ randomOmegaLimit φ ϑ B ω := by
    refine mem_randomOmegaLimit_iff_exists_seq.mpr
      ⟨fun m ↦ t (φ' m + N), fun m ↦ b (φ' m + N), fun m ↦ hb (φ' m + N), ?_, hx_tend⟩
    exact tendsto_atTop_mono (fun m ↦ ht (φ' m + N))
      (tendsto_natCast_atTop_atTop.comp hφ'_add)
  have h_inf_x : Tendsto (fun m : ℕ ↦
      Metric.infEDist (φ (t (φ' m + N)) (ϑ (-(t (φ' m + N))) ω) (b (φ' m + N)))
        (randomOmegaLimit φ ϑ B ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_edist_zero_of_tendsto_nhds hx_tend) (fun _ ↦ zero_le) fun m ↦ ?_
    exact Metric.infEDist_le_edist_of_mem hc₀_mem
  obtain ⟨m, hm⟩ := (eventually_atTop.mp (h_inf_x.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr
    hδ_pos))))
  exact (hdist (φ' m + N)).not_ge (hm m le_rfl).le

/-- Simultaneous strict invariance $\varphi(s, \omega)(\Omega_B(\omega)) =
\Omega_B(\vartheta_s\omega)$ for all $s \ge 0$ whenever a compact set $C \subseteq E$ attracts
$\varphi(t, \vartheta_{-t}\omega)(B)$ as $t \to \infty$. -/
theorem IsContinuousRDS.image_randomOmegaLimit_eq_of_tendsto_compact
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    (hφ : IsContinuousRDS φ ϑ) (hϑ : IsRealMetricDynamicalSystem ϑ P)
    {B C : Set E} (hC : IsCompact C) {ω : Ω}
    (htend : Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C)
      atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) :
    φ s ω '' randomOmegaLimit φ ϑ B ω = randomOmegaLimit φ ϑ B (ϑ s ω) := by
  refine Subset.antisymm (hφ.image_subset_randomOmegaLimit hϑ B hs ω) ?_
  intro y hy
  obtain ⟨u, b, hb, hu_top, hy_lim⟩ := mem_randomOmegaLimit_iff_exists_seq.mp hy
  have hev_s : ∀ᶠ n : ℕ in atTop, s ≤ u n := hu_top.eventually (eventually_ge_atTop s)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_s
  let t : ℕ → ℝ := fun n ↦ u (n + N₁) - s
  have ht_nn : ∀ n : ℕ, 0 ≤ t n := fun n ↦ sub_nonneg.mpr (hN₁ (n + N₁) (Nat.le_add_left N₁ n))
  have ht_top : Tendsto t atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-s) (hu_top.comp (tendsto_add_atTop_nat N₁))).congr
      fun n ↦ by simp [t, sub_eq_add_neg]
  let x : ℕ → E := fun n ↦ φ (t n) (ϑ (-(t n)) ω) (b (n + N₁))
  have hx_img : ∀ n : ℕ, φ s ω (x n) =
      φ (u (n + N₁)) (ϑ (-(u (n + N₁))) (ϑ s ω)) (b (n + N₁)) := fun n ↦ by
    have hu_eq : u (n + N₁) = s + t n := by simp [t]
    have hshift : ϑ (-(u (n + N₁))) (ϑ s ω) = ϑ (-(t n)) ω := by
      rw [hu_eq, hϑ.map_neg_add s (t n) (ϑ s ω), hϑ.neg_apply_self s ω]
    rw [hshift, hu_eq, hφ.cocycle hs (ht_nn n) (ϑ (-(t n)) ω) (b (n + N₁)),
      hϑ.apply_neg_self (t n) ω]
  have h_inf_tend : Tendsto
      (fun n : ℕ ↦ Metric.hausdorffESemidist (φ (t n) (ϑ (-(t n)) ω) '' B) C)
      atTop (𝓝 0) :=
    htend.comp ht_top
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (h_inf_tend.eventually (Iio_mem_nhds one_pos))
  have hC_step : ∀ k : ℕ, ∃ c ∈ C,
      edist (x (k + N₂)) c <
        Metric.hausdorffESemidist (φ (t (k + N₂)) (ϑ (-(t (k + N₂))) ω) '' B) C +
          1 / ((k : ℝ≥0∞) + 1) := fun k ↦ by
    have hlt_top : Metric.hausdorffESemidist (φ (t (k + N₂)) (ϑ (-(t (k + N₂))) ω) '' B) C <
        Metric.hausdorffESemidist (φ (t (k + N₂)) (ϑ (-(t (k + N₂))) ω) '' B) C +
          1 / ((k : ℝ≥0∞) + 1) :=
      ENNReal.lt_add_right
        ((hN₂ (k + N₂) (Nat.le_add_left N₂ k)).trans ENNReal.one_lt_top).ne (by simp)
    exact Metric.exists_edist_lt_of_hausdorffESemidist_lt
      (s := φ (t (k + N₂)) (ϑ (-(t (k + N₂))) ω) '' B)
      ⟨b (k + N₂ + N₁), hb _, by simp [x, add_assoc]⟩ hlt_top
  choose c hc hcdist using hC_step
  obtain ⟨c₀, -, φ', hφ'_strict, hφ'_lim⟩ := hC.tendsto_subseq hc
  have hφ'_add₂ : Tendsto (fun m : ℕ ↦ φ' m + N₂) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_add_right (φ' m) N₂) hφ'_strict.tendsto_atTop
  have hx_sub_lim : Tendsto (fun m : ℕ ↦ x (φ' m + N₂)) atTop (𝓝 c₀) := by
    rw [EMetric.tendsto_nhds]
    have h_tri : ∀ m : ℕ, edist (x (φ' m + N₂)) c₀ ≤
        Metric.hausdorffESemidist
          (φ (t (φ' m + N₂)) (ϑ (-(t (φ' m + N₂))) ω) '' B) C +
          1 / ((φ' m : ℝ≥0∞) + 1) + edist (c (φ' m)) c₀ := fun m ↦
      (edist_triangle _ (c (φ' m)) c₀).trans (add_le_add (hcdist (φ' m)).le le_rfl)
    have h1 : Tendsto (fun m : ℕ ↦ Metric.hausdorffESemidist
        (φ (t (φ' m + N₂)) (ϑ (-(t (φ' m + N₂))) ω) '' B) C) atTop (𝓝 0) :=
      h_inf_tend.comp hφ'_add₂
    have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ≥0∞) / ((φ' m : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [one_div, Function.comp_def] using hinv.comp hφ'_strict.tendsto_atTop
    have h3 : Tendsto (fun m : ℕ ↦ edist (c (φ' m)) c₀) atTop (𝓝 0) :=
      tendsto_edist_zero_of_tendsto_nhds hφ'_lim
    have hsum : Tendsto (fun m : ℕ ↦
        Metric.hausdorffESemidist
          (φ (t (φ' m + N₂)) (ϑ (-(t (φ' m + N₂))) ω) '' B) C +
          1 / ((φ' m : ℝ≥0∞) + 1) + edist (c (φ' m)) c₀) atTop (𝓝 (0 + 0 + 0)) :=
      (h1.add h2).add h3
    rw [zero_add, zero_add] at hsum
    intro ε hε
    filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with m hm
    exact (h_tri m).trans_lt hm
  have hc₀_mem : c₀ ∈ randomOmegaLimit φ ϑ B ω := by
    refine mem_randomOmegaLimit_iff_exists_seq.mpr
      ⟨fun m ↦ t (φ' m + N₂), fun m ↦ b (φ' m + N₂ + N₁), fun m ↦ hb _, ?_, ?_⟩
    · exact ht_top.comp hφ'_add₂
    · simpa [x, add_assoc] using hx_sub_lim
  have hφ_lim₁ : Tendsto (fun m : ℕ ↦ φ s ω (x (φ' m + N₂))) atTop (𝓝 (φ s ω c₀)) :=
    ((hφ.continuous_space hs ω).tendsto c₀).comp hx_sub_lim
  have hφ_lim₂ : Tendsto (fun m : ℕ ↦ φ s ω (x (φ' m + N₂))) atTop (𝓝 y) := by
    have hφ'_add₁₂ : Tendsto (fun m : ℕ ↦ φ' m + N₂ + N₁) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_add_right (φ' m + N₂) N₁) hφ'_add₂
    have h_sub_u : Tendsto
        (fun m : ℕ ↦ φ (u (φ' m + N₂ + N₁)) (ϑ (-(u (φ' m + N₂ + N₁))) (ϑ s ω))
          (b (φ' m + N₂ + N₁))) atTop (𝓝 y) :=
      hy_lim.comp hφ'_add₁₂
    exact h_sub_u.congr fun m ↦ by simpa [add_assoc] using (hx_img (φ' m + N₂)).symm
  exact ⟨c₀, hc₀_mem, tendsto_nhds_unique hφ_lim₁ hφ_lim₂⟩

/-- If a compact set $C \subseteq E$ attracts $\varphi(t, \vartheta_{-t}\omega)(B)$ as
$t \to \infty$ and $\Omega_B(\omega) \subseteq A$, then $A$ attracts
$\varphi(t, \vartheta_{-t}\omega)(B)$ as $t \to \infty$. -/
theorem tendsto_hausdorffESemidist_of_subset_randomOmegaLimit
    {Ω E : Type*} [MetricSpace E] {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω}
    {B C A : Set E} (hC : IsCompact C) {ω : Ω}
    (htend : Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) C)
      atTop (𝓝 0))
    (hsub : randomOmegaLimit φ ϑ B ω ⊆ A) :
    Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t (ϑ (-t) ω) '' B) A)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_hausdorffESemidist_randomOmegaLimit_of_tendsto_compact hC htend)
    (fun _ ↦ zero_le) (fun _ ↦ Metric.hausdorffESemidist_anti_right hsub)

/-- If a $P$-almost surely compact random set $K$ strongly attracts $B$, then
$\Omega_B(\omega) \subseteq K(\omega)$ for $P$-almost every $\omega \in \Omega$. -/
theorem randomOmegaLimit_subset_ae_of_stronglyAttracts
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    {φ : ℝ → Ω → E → E} {ϑ : ℝ → Ω → Ω} {P : Measure Ω}
    {K : Ω → Set E} {B : Set E}
    (hK_cpt : ∀ᵐ ω ∂P, IsCompact (K ω))
    (h_attr : StronglyAttracts φ ϑ P K B) :
    ∀ᵐ ω ∂P, randomOmegaLimit φ ϑ B ω ⊆ K ω :=
  (hK_cpt.and h_attr).mono fun _ ⟨hKω, hω⟩ ↦ randomOmegaLimit_subset_of_tendsto_compact hKω hω

end InvarianceAndAttraction

/-! ### 4. Domain-authentic positive and empty-limit witnesses -/

section Witnesses

/-- Positive witness: for the exponential contraction $\varphi(t, \omega, x) = e^{-t} x$ on any
real normed space $E$, every nonempty bounded subset $B \subseteq E$ has random $\Omega$-limit
set $\Omega_B(\omega) = \{0\}$. -/
theorem randomOmegaLimit_expContraction {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϑ : ℝ → Ω → Ω) {B : Set E} (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B)
    (ω : Ω) :
    randomOmegaLimit (fun (t : ℝ) (_ : Ω) (x : E) ↦ Real.exp (-t) • x) ϑ B ω = {0} := by
  refine Subset.antisymm ?_ ?_
  · refine randomOmegaLimit_subset_of_tendsto_compact isCompact_singleton ?_
    rcases hB_bdd.subset_closedBall 0 with ⟨R, hR⟩
    let R' : ℝ := max R 0
    have h_bound : ∀ t : ℝ, Metric.hausdorffESemidist
        ((fun x : E ↦ Real.exp (-t) • x) '' B) {0} ≤
        ENNReal.ofReal (R' * Real.exp (-1 * t)) := fun t ↦ by
      refine Metric.hausdorffESemidist_le_iff.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ R' :=
        (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
      have hdist : dist (Real.exp (-t) • x) 0 ≤ R' * Real.exp (-1 * t) := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          neg_one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx_norm (Real.exp_pos _).le
      exact (Metric.infEDist_le_edist_of_mem (Set.mem_singleton (0 : E))).trans
        (by simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist)
    have h_enn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (R' * Real.exp (-1 * t)))
        atTop (𝓝 0) := by
      have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      exact h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
        (_root_.PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
          zero_lt_one R')
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_enn
      (fun _ ↦ zero_le) h_bound
  · rintro _ rfl
    rcases hB_ne with ⟨b₀, hb₀⟩
    refine mem_randomOmegaLimit_iff_exists_seq.mpr
      ⟨fun n ↦ (n : ℝ), fun _ ↦ b₀, fun _ ↦ hb₀, tendsto_natCast_atTop_atTop, ?_⟩
    have hnorm : Tendsto (fun n : ℕ ↦ ‖Real.exp (-(n : ℝ)) • b₀‖) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ ‖b₀‖ * Real.exp (-1 * (n : ℝ))) atTop (𝓝 0) :=
        (_root_.PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
          zero_lt_one ‖b₀‖).comp
          tendsto_natCast_atTop_atTop
      refine hmul.congr fun n ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, mul_comm]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Empty $\Omega$-limit witness: under the uniform drift $\varphi(t, \omega, x) = x + t$ on
$\mathbb{R}$, every bounded subset $B \subseteq \mathbb{R}$ has $\Omega_B(\omega) = \emptyset$. -/
theorem randomOmegaLimit_add_right {Ω : Type*} (ϑ : ℝ → Ω → Ω)
    {B : Set ℝ} (hB : Bornology.IsBounded B) (ω : Ω) :
    randomOmegaLimit (fun (t : ℝ) (_ : Ω) (x : ℝ) ↦ x + t) ϑ B ω = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨t, b, hb, ht_top, hlim⟩ := mem_randomOmegaLimit_iff_exists_seq.mp hx
  rcases hB.subset_closedBall 0 with ⟨R, hR⟩
  have hxb : ∀ᶠ n : ℕ in atTop, |b n + t n - x| < 1 :=
    (tendsto_iff_dist_tendsto_zero.mp hlim).eventually (Iio_mem_nhds one_pos)
  obtain ⟨n, hn1, hn2⟩ :=
    (hxb.and (ht_top.eventually (eventually_ge_atTop (max R 0 + |x| + 2)))).exists
  have hb_abs : |b n| ≤ max R 0 := by
    have hmem : b n ∈ Metric.closedBall (0 : ℝ) R := hR (hb n)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R 0)
  linarith [(abs_lt.mp hn1).1, (abs_lt.mp hn1).2, (abs_le.mp hb_abs).1, (abs_le.mp hb_abs).2,
    neg_abs_le x, le_abs_self x]

end Witnesses

end PaperLib.Dynamics
