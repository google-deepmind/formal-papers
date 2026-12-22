module

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Probability.Distributions.Geometric

import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Von Neumann Rejection Sampling and Bounding-Domain Indicator Filtering

This module develops von Neumann acceptance–rejection sampling on general measurable spaces,
bounding-domain indicator filtering, geometric trial-count expectations, deterministic multi-sample
stream extraction, and continuum witnesses on the unit interval:
1. Envelopes (`ProbabilityTheory.IsRejectionEnvelope`, `ProbabilityTheory.IsAERejectionEnvelope`),
   supremum envelopes (`ProbabilityTheory.supRejectionEnvelope`) with compact attainment, and
   auxiliary acceptance events (`ProbabilityTheory.rejectionAcceptEvent`,
   `ProbabilityTheory.normRejectionAcceptEvent`) against `TauCeti.Probability.uniformMeasure`.
2. Global acceptance rates (`ProbabilityTheory.rejectionAcceptProb`), normalized target measures
   (`ProbabilityTheory.rejectionTargetMeasure` via `ProbabilityTheory.normalizedDensityMeasure`),
   accepted laws (`ProbabilityTheory.rejectionAcceptedLaw`), von Neumann exactness, and
   bounding-domain indicator filtering $\mathbf{1}_\Omega D$ on $B \supseteq \Omega$.
3. Stream extractors (`ProbabilityTheory.rejectionAcceptedPrefix`,
   `ProbabilityTheory.rejectionSampleExtractor`), geometric trial-count expectations under
   `ProbabilityTheory.geometricMeasure`, and continuum linear witnesses on $[0, 1]$.

## Main declarations

* `ProbabilityTheory.IsRejectionEnvelope`, `ProbabilityTheory.IsAERejectionEnvelope`,
  `ProbabilityTheory.supRejectionEnvelope`, `ProbabilityTheory.rejectionAcceptEvent`,
  `ProbabilityTheory.normRejectionAcceptEvent`,
  `ProbabilityTheory.exists_mem_eq_supRejectionEnvelope`,
  `ProbabilityTheory.uniformMeasure_real_rejectionAcceptEvent_slice`,
  `ProbabilityTheory.uniformMeasure_real_normRejectionAcceptEvent_slice`.
* `ProbabilityTheory.rejectionAcceptProb`, `ProbabilityTheory.rejectionTargetMeasure`,
  `ProbabilityTheory.rejectionAcceptedLaw`, `ProbabilityTheory.rejectionAcceptProb_eq`,
  `ProbabilityTheory.rejectionAcceptedLaw_eq_rejectionTargetMeasure`,
  `ProbabilityTheory.rejectionAcceptedLaw_real_apply`,
  `ProbabilityTheory.rejectionAcceptedLaw_cond_indicator_eq`,
  `ProbabilityTheory.rejectionAcceptedLaw_cond_indicator_eq_rejectionTargetMeasure`.
* `ProbabilityTheory.rejectionAcceptedPrefix`, `ProbabilityTheory.rejectionSampleExtractor`,
  `ProbabilityTheory.integral_add_one_geometricMeasure`,
  `ProbabilityTheory.tsum_add_one_mul_geometricMeasure`,
  `ProbabilityTheory.sum_range_integral_add_one_geometricMeasure`,
  `ProbabilityTheory.length_rejectionSampleExtractor`,
  `ProbabilityTheory.rejectionAcceptedLaw_uniformMeasure_id_one_real_Icc`.

## References

* Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, et al.,
  *Reversible random number generation for adjoint Monte Carlo simulation of the heat equation*,
  arXiv:2302.02778 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section SetLevelEnvelopesAndIndicatorPointwise

variable {E : Type*}

/-- Scalar $M \in \mathbb{R}$ is an *envelope for $D : E \to \mathbb{R}$ on $\Omega \subseteq E$*
if $M > 0$ and $|D(x)| \le M$ for all $x \in \Omega$. -/
def IsRejectionEnvelope (Ω : Set E) (D : E → ℝ) (M : ℝ) : Prop := 0 < M ∧ ∀ x ∈ Ω, |D x| ≤ M

/-- Characterization of `ProbabilityTheory.IsRejectionEnvelope`. -/
@[simp, grind =]
theorem isRejectionEnvelope_iff {Ω : Set E} {D : E → ℝ} {M : ℝ} :
    IsRejectionEnvelope Ω D M ↔ 0 < M ∧ ∀ x ∈ Ω, |D x| ≤ M := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.IsRejectionEnvelope` under $\Omega_1 \subseteq \Omega_2$ and
$M_1 \le M_2$. -/
theorem IsRejectionEnvelope.mono {Ω₁ Ω₂ : Set E} {D : E → ℝ} {M₁ M₂ : ℝ}
    (h : IsRejectionEnvelope Ω₂ D M₁) (hΩ : Ω₁ ⊆ Ω₂) (hM : M₁ ≤ M₂) :
    IsRejectionEnvelope Ω₁ D M₂ :=
  ⟨h.1.trans_le hM, fun x hx ↦ (h.2 x (hΩ hx)).trans hM⟩

/-- Any envelope $M$ for $D$ on $\Omega$ is a global envelope for $\mathbf{1}_\Omega D$ on $E$. -/
theorem IsRejectionEnvelope.indicator_univ {Ω : Set E} {D : E → ℝ} {M : ℝ}
    (h : IsRejectionEnvelope Ω D M) : IsRejectionEnvelope univ (Ω.indicator D) M :=
  ⟨h.1, fun x _ ↦ by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]; exact h.2 x hx
    · rw [indicator_of_notMem hx, abs_zero]; exact h.1.le⟩

/-- Any envelope $M$ for $D$ on $\Omega$ is an envelope for $\mathbf{1}_\Omega D$ on any
$B \subseteq E$. -/
theorem IsRejectionEnvelope.indicator {Ω : Set E} {D : E → ℝ} {M : ℝ}
    (h : IsRejectionEnvelope Ω D M) (B : Set E) : IsRejectionEnvelope B (Ω.indicator D) M :=
  h.indicator_univ.mono (subset_univ B) le_rfl

/-- The *supremum envelope* $M_{\sup}(D, \Omega) = \sup\{|D(x)| : x \in \Omega\}$. -/
noncomputable def supRejectionEnvelope (Ω : Set E) (D : E → ℝ) : ℝ := sSup ((fun x ↦ |D x|) '' Ω)

/-- Definitional evaluation of `ProbabilityTheory.supRejectionEnvelope`. -/
@[simp, grind =]
theorem supRejectionEnvelope_apply (Ω : Set E) (D : E → ℝ) :
    supRejectionEnvelope Ω D = sSup ((fun x ↦ |D x|) '' Ω) := rfl

/-- Upper bound $|D(x)| \le M_{\sup}(D, \Omega)$ on $\Omega$ when $\{|D(x)| : x \in \Omega\}$ is
bounded above. -/
theorem abs_le_supRejectionEnvelope {Ω : Set E} {D : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |D x|) '' Ω)) {x : E} (hx : x ∈ Ω) :
    |D x| ≤ supRejectionEnvelope Ω D := le_csSup hbdd ⟨x, hx, rfl⟩

/-- Nonnegativity $0 \le M_{\sup}(D, \Omega)$ on a nonempty domain with bounded magnitudes. -/
theorem supRejectionEnvelope_nonneg {Ω : Set E} {D : E → ℝ} (hΩ : Ω.Nonempty)
    (hbdd : BddAbove ((fun x ↦ |D x|) '' Ω)) : 0 ≤ supRejectionEnvelope Ω D :=
  let ⟨x, hx⟩ := hΩ; (abs_nonneg (D x)).trans (abs_le_supRejectionEnvelope hbdd hx)

/-- Least-upper-bound inequality $M_{\sup}(D, \Omega) \le B$ on a nonempty domain $\Omega$. -/
theorem supRejectionEnvelope_le {Ω : Set E} {D : E → ℝ} (hΩ : Ω.Nonempty) {B : ℝ}
    (hB : ∀ x ∈ Ω, |D x| ≤ B) : supRejectionEnvelope Ω D ≤ B := by
  rw [supRejectionEnvelope_apply]
  refine csSup_le (hΩ.image _) ?_; rintro _ ⟨x, hx, rfl⟩; exact hB x hx

/-- Strict positivity $0 < M_{\sup}(D, \Omega)$ when $|D|$ is bounded above on $\Omega$ and nonzero
at some $x_0 \in \Omega$. -/
theorem supRejectionEnvelope_pos {Ω : Set E} {D : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |D x|) '' Ω)) (hpos : ∃ x₀ ∈ Ω, D x₀ ≠ 0) :
    0 < supRejectionEnvelope Ω D :=
  let ⟨_, hx₀, hne⟩ := hpos; (abs_pos.mpr hne).trans_le (abs_le_supRejectionEnvelope hbdd hx₀)

/-- Envelope validity of `ProbabilityTheory.supRejectionEnvelope` when $|D|$ is bounded above on
$\Omega$ and nonzero at some $x_0 \in \Omega$. -/
theorem isRejectionEnvelope_supRejectionEnvelope {Ω : Set E} {D : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |D x|) '' Ω)) (hpos : ∃ x₀ ∈ Ω, D x₀ ≠ 0) :
    IsRejectionEnvelope Ω D (supRejectionEnvelope Ω D) :=
  ⟨supRejectionEnvelope_pos hbdd hpos, fun _ hx ↦ abs_le_supRejectionEnvelope hbdd hx⟩

/-- The *acceptance event* $\mathcal{A}(D, M) = \{(x, r) \mid 0 \le r \le M \text{ and }
r \le |D(x)|\}$. -/
def rejectionAcceptEvent (D : E → ℝ) (M : ℝ) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ M ∧ p.2 ≤ |D p.1|}

/-- Definitional unfolding of `ProbabilityTheory.rejectionAcceptEvent`. -/
theorem rejectionAcceptEvent_def (D : E → ℝ) (M : ℝ) :
    rejectionAcceptEvent D M = {p | 0 ≤ p.2 ∧ p.2 ≤ M ∧ p.2 ≤ |D p.1|} := rfl

/-- Membership characterization for `ProbabilityTheory.rejectionAcceptEvent`. -/
@[simp, grind =]
theorem mem_rejectionAcceptEvent {D : E → ℝ} {M : ℝ} {p : E × ℝ} :
    p ∈ rejectionAcceptEvent D M ↔ 0 ≤ p.2 ∧ p.2 ≤ M ∧ p.2 ≤ |D p.1| := Iff.rfl

/-- The *normalized unit-interval acceptance event* $\mathcal{A}_{\mathrm{norm}}(D, M) =
\{(x, u) \mid 0 \le u \le 1 \text{ and } M u \le |D(x)|\}$. -/
def normRejectionAcceptEvent (D : E → ℝ) (M : ℝ) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ M * p.2 ≤ |D p.1|}

/-- Definitional unfolding of `ProbabilityTheory.normRejectionAcceptEvent`. -/
theorem normRejectionAcceptEvent_def (D : E → ℝ) (M : ℝ) :
    normRejectionAcceptEvent D M = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ M * p.2 ≤ |D p.1|} := rfl

/-- Membership characterization for `ProbabilityTheory.normRejectionAcceptEvent`. -/
@[simp, grind =]
theorem mem_normRejectionAcceptEvent {D : E → ℝ} {M : ℝ} {p : E × ℝ} :
    p ∈ normRejectionAcceptEvent D M ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ M * p.2 ≤ |D p.1| := Iff.rfl

/-- Scaling equivalence $(x, u) \in \mathcal{A}_{\mathrm{norm}}(D, M) \leftrightarrow
(x, M u) \in \mathcal{A}(D, M)$ for $M > 0$. -/
theorem mem_normRejectionAcceptEvent_iff {D : E → ℝ} {M : ℝ} (hM : 0 < M) (x : E) (u : ℝ) :
    (x, u) ∈ normRejectionAcceptEvent D M ↔ (x, M * u) ∈ rejectionAcceptEvent D M := by
  simp only [mem_normRejectionAcceptEvent, mem_rejectionAcceptEvent,
    mul_nonneg_iff_of_pos_left hM, mul_le_iff_le_one_right hM]

/-- Pointwise out-of-domain exclusion: for $x \notin \Omega$ and $r > 0$,
$(x, r) \notin \mathcal{A}(\mathbf{1}_\Omega D, M)$. -/
theorem notMem_rejectionAcceptEvent_indicator {Ω : Set E} (D : E → ℝ) (M : ℝ)
    {x : E} {r : ℝ} (hx : x ∉ Ω) (hr : 0 < r) :
    (x, r) ∉ rejectionAcceptEvent (Ω.indicator D) M := by
  intro h; simp only [mem_rejectionAcceptEvent, indicator_of_notMem hx, abs_zero] at h; linarith

/-- Any $(x, r) \in \mathcal{A}(\mathbf{1}_\Omega D, M)$ with $r > 0$ satisfies $x \in \Omega$ and
$r \le |D(x)|$. -/
theorem mem_and_le_abs_of_mem_rejectionAcceptEvent_indicator {Ω : Set E} {D : E → ℝ} {M : ℝ}
    {x : E} {r : ℝ} (h : (x, r) ∈ rejectionAcceptEvent (Ω.indicator D) M) (hr : 0 < r) :
    x ∈ Ω ∧ r ≤ |D x| := by
  have hx : x ∈ Ω := by by_contra hx; exact notMem_rejectionAcceptEvent_indicator D M hx hr h
  simp only [mem_rejectionAcceptEvent, indicator_of_mem hx] at h; exact ⟨hx, h.2.2⟩

/-- Conditional uniform acceptance mass on $(0, M]$ in `ℝ≥0∞` when $M > 0$ and $|D(x)| \le M$. -/
theorem uniformMeasure_rejectionAcceptEvent_slice {D : E → ℝ} {M : ℝ} (hM : 0 < M) {x : E}
    (hx : |D x| ≤ M) :
    TauCeti.Probability.uniformMeasure 0 M {r : ℝ | (x, r) ∈ rejectionAcceptEvent D M} =
      ENNReal.ofReal (|D x| / M) := by
  have hset : {r : ℝ | (x, r) ∈ rejectionAcceptEvent D M} ∩ Ioc 0 M = Ioc 0 |D x| := by
    ext r; simp only [mem_inter_iff, mem_ofPred_eq, mem_rejectionAcceptEvent, mem_Ioc]
    exact ⟨fun ⟨⟨_, _, hrD⟩, hr0, _⟩ ↦ ⟨hr0, hrD⟩,
      fun ⟨hr0, hrD⟩ ↦ ⟨⟨hr0.le, hrD.trans hx, hrD⟩, hr0, hrD.trans hx⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, hset, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_div_of_pos hM, ENNReal.div_eq_inv_mul]

/-- Real conditional uniform acceptance probability
$\mathrm{Unif}(0, M)_{\mathbb{R}}(\{r \mid (x, r) \in \mathcal{A}(D, M)\}) = |D(x)| / M$. -/
theorem uniformMeasure_real_rejectionAcceptEvent_slice {D : E → ℝ} {M : ℝ} (hM : 0 < M)
    {x : E} (hx : |D x| ≤ M) :
    (TauCeti.Probability.uniformMeasure 0 M).real
        {r : ℝ | (x, r) ∈ rejectionAcceptEvent D M} = |D x| / M := by
  rw [Measure.real, uniformMeasure_rejectionAcceptEvent_slice hM hx,
    ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hM.le)]

/-- Conditional unit-interval acceptance mass in `ℝ≥0∞` when $M > 0$ and $|D(x)| \le M$. -/
theorem uniformMeasure_normRejectionAcceptEvent_slice {D : E → ℝ} {M : ℝ} (hM : 0 < M) {x : E}
    (hx : |D x| ≤ M) :
    TauCeti.Probability.uniformMeasure 0 1 {u : ℝ | (x, u) ∈ normRejectionAcceptEvent D M} =
      ENNReal.ofReal (|D x| / M) := by
  have hset :
      {u : ℝ | (x, u) ∈ normRejectionAcceptEvent D M} ∩ Ioc 0 1 = Ioc 0 (|D x| / M) := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_normRejectionAcceptEvent, mem_Ioc]
    exact ⟨fun ⟨⟨_, _, hMu⟩, hu0, _⟩ ↦ ⟨hu0, (le_div_iff₀' hM).mpr hMu⟩, fun ⟨hu0, huD⟩ ↦
      ⟨⟨hu0.le, huD.trans ((div_le_one hM).mpr hx), (le_div_iff₀' hM).mp huD⟩,
        hu0, huD.trans ((div_le_one hM).mpr hx)⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    hset, Real.volume_Ioc, sub_zero]

/-- Real conditional unit-interval acceptance probability
$\mathrm{Unif}(0, 1)_{\mathbb{R}}(\{u \mid (x, u) \in \mathcal{A}_{\mathrm{norm}}(D, M)\}) =
|D(x)| / M$. -/
theorem uniformMeasure_real_normRejectionAcceptEvent_slice {D : E → ℝ} {M : ℝ} (hM : 0 < M)
    {x : E} (hx : |D x| ≤ M) :
    (TauCeti.Probability.uniformMeasure 0 1).real
        {u : ℝ | (x, u) ∈ normRejectionAcceptEvent D M} = |D x| / M := by
  rw [Measure.real, uniformMeasure_normRejectionAcceptEvent_slice hM hx,
    ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hM.le)]

/-- Ordered list $L_{D, M}(\omega, T)$ of accepted pairs $\omega(j)$ ($0 \le j < T$) satisfying
$\omega(j) \in \mathcal{A}(D, M)$. -/
noncomputable def rejectionAcceptedPrefix (D : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ)
    (T : ℕ) : List (E × ℝ) :=
  ((List.range T).map ω).filter fun p ↦ @decide (p ∈ rejectionAcceptEvent D M)
    (Classical.propDecidable _)

/-- Definitional unfolding of `ProbabilityTheory.rejectionAcceptedPrefix`. -/
theorem rejectionAcceptedPrefix_def (D : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ) (T : ℕ) :
    rejectionAcceptedPrefix D M ω T =
      ((List.range T).map ω).filter fun p ↦ @decide (p ∈ rejectionAcceptEvent D M)
        (Classical.propDecidable _) := rfl

/-- Over an empty horizon $T = 0$, the accepted prefix is empty. -/
@[simp, grind =]
theorem rejectionAcceptedPrefix_zero (D : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ) :
    rejectionAcceptedPrefix D M ω 0 = [] := by simp [rejectionAcceptedPrefix_def]

/-- One-step horizon extension of `ProbabilityTheory.rejectionAcceptedPrefix`. -/
theorem rejectionAcceptedPrefix_succ (D : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ) (T : ℕ) :
    rejectionAcceptedPrefix D M ω (T + 1) =
      rejectionAcceptedPrefix D M ω T ++
        @ite _ (ω T ∈ rejectionAcceptEvent D M) (Classical.propDecidable _) [ω T] [] := by
  rw [rejectionAcceptedPrefix_def, rejectionAcceptedPrefix_def, List.range_succ, List.map_append,
    List.filter_append]
  congr 1; classical
  simp only [List.map_singleton, List.filter_cons, List.filter_nil, decide_eq_true_eq]

/-- Membership characterization for `ProbabilityTheory.rejectionAcceptedPrefix`. -/
@[simp, grind =]
theorem mem_rejectionAcceptedPrefix {D : E → ℝ} {M : ℝ} {ω : ℕ → E × ℝ} {T : ℕ}
    {p : E × ℝ} :
    p ∈ rejectionAcceptedPrefix D M ω T ↔
      (∃ j < T, ω j = p) ∧ p ∈ rejectionAcceptEvent D M := by simp [rejectionAcceptedPrefix_def]

/-- The *$N$-sample rejection-sampling extractor* $\mathrm{Extract}_{D, M, N}(\omega)$ returning
the first $N$ accepted first coordinates at the least horizon $T_N(\omega)$ (and `[]` otherwise). -/
noncomputable def rejectionSampleExtractor (D : E → ℝ) (M : ℝ) (N : ℕ)
    (ω : ℕ → E × ℝ) : List E :=
  @dite _ (∃ T, N ≤ (rejectionAcceptedPrefix D M ω T).length) (Classical.propDecidable _)
    (fun h ↦ ((rejectionAcceptedPrefix D M ω (Nat.find h)).take N).map Prod.fst) (fun _ ↦ [])

/-- Definitional unfolding of `ProbabilityTheory.rejectionSampleExtractor`. -/
theorem rejectionSampleExtractor_def (D : E → ℝ) (M : ℝ) (N : ℕ) (ω : ℕ → E × ℝ) :
    rejectionSampleExtractor D M N ω =
      @dite _ (∃ T, N ≤ (rejectionAcceptedPrefix D M ω T).length) (Classical.propDecidable _)
        (fun h ↦ ((rejectionAcceptedPrefix D M ω (Nat.find h)).take N).map Prod.fst)
        (fun _ ↦ []) := rfl

/-- Explicit value of `ProbabilityTheory.rejectionSampleExtractor` when some horizon reaches $N$
accepted draws. -/
@[grind =]
theorem rejectionSampleExtractor_of_exists {D : E → ℝ} {M : ℝ} {N : ℕ}
    {ω : ℕ → E × ℝ} (h : ∃ T, N ≤ (rejectionAcceptedPrefix D M ω T).length) :
    rejectionSampleExtractor D M N ω =
      ((rejectionAcceptedPrefix D M ω (Nat.find h)).take N).map Prod.fst := by
  rw [rejectionSampleExtractor_def]; exact dite_eq_left h

/-- When no finite horizon reaches $N$ accepted draws, `ProbabilityTheory.rejectionSampleExtractor`
returns the empty list `[]`. -/
@[simp, grind =]
theorem rejectionSampleExtractor_of_not_exists {D : E → ℝ} {M : ℝ} {N : ℕ}
    {ω : ℕ → E × ℝ} (h : ¬ ∃ T, N ≤ (rejectionAcceptedPrefix D M ω T).length) :
    rejectionSampleExtractor D M N ω = [] := by
  rw [rejectionSampleExtractor_def]; exact dite_eq_right h

/-- Output length $|\mathrm{Extract}_{D, M, N}(\omega)| = N$ whenever some horizon reaches $N$
accepted draws. -/
theorem length_rejectionSampleExtractor {D : E → ℝ} {M : ℝ} {N : ℕ} {ω : ℕ → E × ℝ}
    (h : ∃ T, N ≤ (rejectionAcceptedPrefix D M ω T).length) :
    (rejectionSampleExtractor D M N ω).length = N := by
  rw [rejectionSampleExtractor_of_exists h, List.length_map, List.length_take,
    Nat.min_eq_left (Nat.find_spec h)]

/-- Every point $x$ in `ProbabilityTheory.rejectionSampleExtractor` arises from a stream entry
$\omega(j) = (x, r)$ satisfying $0 \le r \le M$ and $r \le |D(x)|$. -/
theorem exists_mem_of_mem_rejectionSampleExtractor {D : E → ℝ} {M : ℝ} {N : ℕ}
    {ω : ℕ → E × ℝ} {x : E} (hx : x ∈ rejectionSampleExtractor D M N ω) :
    ∃ j : ℕ, ∃ r : ℝ, ω j = (x, r) ∧ 0 ≤ r ∧ r ≤ M ∧ r ≤ |D x| := by
  by_cases h : ∃ T, N ≤ (rejectionAcceptedPrefix D M ω T).length
  · rw [rejectionSampleExtractor_of_exists h, List.mem_map] at hx
    obtain ⟨⟨y, r⟩, htake, rfl⟩ := hx
    have hmem := List.mem_of_mem_take htake
    rw [mem_rejectionAcceptedPrefix, mem_rejectionAcceptEvent] at hmem
    obtain ⟨⟨j, _, hj⟩, hr0, hrM, hrD⟩ := hmem; exact ⟨j, r, hj, hr0, hrM, hrD⟩
  · simp [rejectionSampleExtractor_of_not_exists h] at hx

/-- Under indicator filtering $\mathbf{1}_\Omega D$ along any stream with strictly positive
thresholds $\omega(j)_2 > 0$, every extracted point belongs to $\Omega$. -/
theorem mem_of_mem_rejectionSampleExtractor_indicator {Ω : Set E} {D : E → ℝ} {M : ℝ}
    {N : ℕ} {ω : ℕ → E × ℝ} (hω : ∀ j, 0 < (ω j).2) {x : E}
    (hx : x ∈ rejectionSampleExtractor (Ω.indicator D) M N ω) : x ∈ Ω := by
  obtain ⟨j, r, hj, hr0, hrM, hrD⟩ := exists_mem_of_mem_rejectionSampleExtractor hx
  exact (mem_and_le_abs_of_mem_rejectionAcceptEvent_indicator ⟨hr0, hrM, hrD⟩
    (by simpa [hj] using hω j)).1

end SetLevelEnvelopesAndIndicatorPointwise

section CompactAttainment

variable {E : Type*} [TopologicalSpace E]

/-- Compact attainment of `ProbabilityTheory.supRejectionEnvelope` for continuous $D$ on a nonempty
compact set $\Omega \subseteq E$. -/
theorem exists_mem_eq_supRejectionEnvelope {Ω : Set E} {D : E → ℝ} (hK : IsCompact Ω)
    (hΩ : Ω.Nonempty) (hD : ContinuousOn D Ω) :
    ∃ x_max ∈ Ω, |D x_max| = supRejectionEnvelope Ω D ∧ ∀ x ∈ Ω, |D x| ≤ |D x_max| := by
  have hcont : ContinuousOn (fun x ↦ |D x|) Ω := continuous_abs.comp_continuousOn hD
  obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hΩ hcont
  have hbdd : BddAbove ((fun x ↦ |D x|) '' Ω) := (hK.image_of_continuousOn hcont).bddAbove
  have hle : ∀ x ∈ Ω, |D x| ≤ |D x_max| := isMaxOn_iff.mp hmax
  exact ⟨x_max, hx_max,
    le_antisymm (abs_le_supRejectionEnvelope hbdd hx_max) (supRejectionEnvelope_le hΩ hle), hle⟩

/-- On a compact set $\Omega$ where $D$ is continuous and nonzero at some $x_0 \in \Omega$,
`ProbabilityTheory.supRejectionEnvelope` is an envelope for $D$ on $\Omega$. -/
theorem isRejectionEnvelope_supRejectionEnvelope_of_isCompact {Ω : Set E} {D : E → ℝ}
    (hK : IsCompact Ω) (hD : ContinuousOn D Ω) (hpos : ∃ x₀ ∈ Ω, D x₀ ≠ 0) :
    IsRejectionEnvelope Ω D (supRejectionEnvelope Ω D) :=
  isRejectionEnvelope_supRejectionEnvelope
    (hK.image_of_continuousOn (continuous_abs.comp_continuousOn hD)).bddAbove hpos

end CompactAttainment

end ProbabilityTheory

namespace TauCeti.Probability

/-- Every interval-uniform measure `TauCeti.Probability.uniformMeasure a b` is atomless. -/
instance instNullSingletonClassUniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) where
  measure_singleton r := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null inter_subset_left (measure_singleton r), mul_zero]

end TauCeti.Probability

namespace ProbabilityTheory

/-- Singleton nullity $\mathrm{Unif}(a, b)(\{r\}) = 0$ for all $a, b, r \in \mathbb{R}$. -/
theorem uniformMeasure_singleton (a b r : ℝ) :
    TauCeti.Probability.uniformMeasure a b {r} = 0 := measure_singleton r

section MeasureSpaceRejectionSampling

variable {E : Type*} [MeasurableSpace E]

/-- Scalar $M \in \mathbb{R}$ is a *$\nu$-almost-everywhere envelope* for $D : E \to \mathbb{R}$ if
$M > 0$ and $|D(x)| \le M$ for $\nu$-almost every $x \in E$. -/
def IsAERejectionEnvelope (ν : Measure E) (D : E → ℝ) (M : ℝ) : Prop := 0 < M ∧ ∀ᵐ x ∂ν, |D x| ≤ M

/-- Characterization of `ProbabilityTheory.IsAERejectionEnvelope`. -/
@[simp, grind =]
theorem isAERejectionEnvelope_iff {ν : Measure E} {D : E → ℝ} {M : ℝ} :
    IsAERejectionEnvelope ν D M ↔ 0 < M ∧ ∀ᵐ x ∂ν, |D x| ≤ M := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.IsAERejectionEnvelope` under $M_1 \le M_2$. -/
theorem IsAERejectionEnvelope.mono {ν : Measure E} {D : E → ℝ} {M₁ M₂ : ℝ}
    (h : IsAERejectionEnvelope ν D M₁) (hM : M₁ ≤ M₂) : IsAERejectionEnvelope ν D M₂ :=
  ⟨h.1.trans_le hM, h.2.mono fun _ hx ↦ hx.trans hM⟩

/-- Every pointwise envelope on a measurable set $\Omega$ is an almost-everywhere envelope for the
conditioned measure $\mu[\cdot \mid \Omega]$. -/
theorem IsRejectionEnvelope.isAERejectionEnvelope_cond {Ω : Set E} {D : E → ℝ} {M : ℝ}
    (h : IsRejectionEnvelope Ω D M) (hΩ : MeasurableSet Ω) (μ : Measure E) :
    IsAERejectionEnvelope (μ[|Ω]) D M := ⟨h.1, ae_cond_of_forall_mem hΩ h.2⟩

/-- Product measurability of `ProbabilityTheory.rejectionAcceptEvent` for measurable $D$. -/
theorem measurableSet_rejectionAcceptEvent {D : E → ℝ} (hD : Measurable D) (M : ℝ) :
    MeasurableSet (rejectionAcceptEvent D M) :=
  (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_le measurable_snd (hD.norm.comp measurable_fst)))

/-- Product measurability of `ProbabilityTheory.normRejectionAcceptEvent` for measurable $D$. -/
theorem measurableSet_normRejectionAcceptEvent {D : E → ℝ} (hD : Measurable D) (M : ℝ) :
    MeasurableSet (normRejectionAcceptEvent D M) :=
  (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_le (measurable_const.mul measurable_snd) (hD.norm.comp measurable_fst)))

/-- Single-trial global acceptance probability
$p_{\mathrm{acc}}(\nu, D, M) = (\nu \otimes \mathrm{Unif}(0, M))_{\mathbb{R}}(\mathcal{A}(D, M))$.
-/
noncomputable def rejectionAcceptProb (ν : Measure E) (D : E → ℝ) (M : ℝ) : ℝ :=
  (ν.prod (TauCeti.Probability.uniformMeasure 0 M)).real (rejectionAcceptEvent D M)

/-- Definitional evaluation of `ProbabilityTheory.rejectionAcceptProb`. -/
@[simp, grind =]
theorem rejectionAcceptProb_apply (ν : Measure E) (D : E → ℝ) (M : ℝ) :
    rejectionAcceptProb ν D M =
      (ν.prod (TauCeti.Probability.uniformMeasure 0 M)).real (rejectionAcceptEvent D M) := rfl

/-- Normalized magnitude target measure $\pi_{\nu, |D|}(\mathrm{d}x) =
(\int_E |D(y)|\,\nu(\mathrm{d}y))^{-1} |D(x)|\,\nu(\mathrm{d}x)$ via
`ProbabilityTheory.normalizedDensityMeasure`. -/
noncomputable def rejectionTargetMeasure (ν : Measure E) (D : E → ℝ) : Measure E :=
  normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal |D x|)

/-- Definitional unfolding of `ProbabilityTheory.rejectionTargetMeasure`. -/
@[grind =]
theorem rejectionTargetMeasure_def (ν : Measure E) (D : E → ℝ) :
    rejectionTargetMeasure ν D = normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal |D x|) := rfl

/-- Evaluation of `ProbabilityTheory.rejectionTargetMeasure` on a measurable set $s \subseteq E$.
-/
@[simp, grind =]
theorem rejectionTargetMeasure_apply (ν : Measure E) (D : E → ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    rejectionTargetMeasure ν D s =
      (∫⁻ x, ENNReal.ofReal |D x| ∂ν)⁻¹ * ∫⁻ x in s, ENNReal.ofReal |D x| ∂ν := by
  rw [rejectionTargetMeasure_def, normalizedDensityMeasure_apply ν _ hs]

/-- Real-valued set evaluation of `ProbabilityTheory.rejectionTargetMeasure` on a measurable set. -/
theorem rejectionTargetMeasure_real_apply (ν : Measure E) (D : E → ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    (rejectionTargetMeasure ν D).real s =
      (∫⁻ x in s, ENNReal.ofReal |D x| ∂ν).toReal /
        (∫⁻ x, ENNReal.ofReal |D x| ∂ν).toReal := by
  rw [rejectionTargetMeasure_def, normalizedDensityMeasure_real_apply ν _ hs]

/-- Scale invariance of `ProbabilityTheory.rejectionTargetMeasure` under finite nonzero scalar
multiples of the reference measure. -/
theorem rejectionTargetMeasure_smul (ν : Measure E) (D : E → ℝ) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    rejectionTargetMeasure (c • ν) D = rejectionTargetMeasure ν D := by
  ext s hs
  rw [rejectionTargetMeasure_apply _ D hs, rejectionTargetMeasure_apply _ D hs,
    Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul, ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc_top), mul_comm c⁻¹ _, mul_assoc,
    ← mul_assoc c⁻¹ c _, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]

/-- The *accepted sample law* $\mathcal{L}_{\mathrm{acc}}(\nu, D, M)$ on $E$: the first-coordinate
marginal of $(\nu \otimes \mathrm{Unif}(0, M))[\cdot \mid \mathcal{A}(D, M)]$. -/
noncomputable def rejectionAcceptedLaw (ν : Measure E) (D : E → ℝ) (M : ℝ) : Measure E :=
  ((ν.prod (TauCeti.Probability.uniformMeasure 0 M))[|rejectionAcceptEvent D M]).map Prod.fst

/-- Definitional unfolding of `ProbabilityTheory.rejectionAcceptedLaw`. -/
theorem rejectionAcceptedLaw_def (ν : Measure E) (D : E → ℝ) (M : ℝ) :
    rejectionAcceptedLaw ν D M =
      ((ν.prod (TauCeti.Probability.uniformMeasure 0 M))[|rejectionAcceptEvent D M]).map
        Prod.fst := rfl

/-- Evaluation of `ProbabilityTheory.rejectionAcceptedLaw` on a measurable set $s \subseteq E$. -/
@[simp, grind =]
theorem rejectionAcceptedLaw_apply (ν : Measure E) (D : E → ℝ) (M : ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    rejectionAcceptedLaw ν D M s =
      ((ν.prod (TauCeti.Probability.uniformMeasure 0 M)) (rejectionAcceptEvent D M))⁻¹ *
        (ν.prod (TauCeti.Probability.uniformMeasure 0 M))
          (rejectionAcceptEvent D M ∩ s ×ˢ univ) := by
  rw [rejectionAcceptedLaw_def, Measure.map_apply measurable_fst hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [hpre, cond_apply' (hs.prod MeasurableSet.univ)]

/-- Nonnegativity $0 \le p_{\mathrm{acc}}(\nu, D, M)$. -/
theorem rejectionAcceptProb_nonneg (ν : Measure E) (D : E → ℝ) (M : ℝ) :
    0 ≤ rejectionAcceptProb ν D M := measureReal_nonneg

/-- Upper bound $p_{\mathrm{acc}}(\nu, D, M) \le 1$ when $\nu$ is a probability measure. -/
theorem rejectionAcceptProb_le_one (ν : Measure E) [IsProbabilityMeasure ν]
    (D : E → ℝ) (M : ℝ) : rejectionAcceptProb ν D M ≤ 1 := by
  rw [rejectionAcceptProb_apply]
  rcases lt_or_ge 0 M with hM | hM
  · have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 M) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure hM
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · rw [TauCeti.Probability.uniformMeasure_eq_zero_of_le hM, Measure.prod_zero]; simp

/-- For $0 < \mu(\Omega) < \infty$, $\mu[\cdot \mid \Omega]$ has acceptance probability at most
$1$. -/
theorem rejectionAcceptProb_cond_le_one {μ : Measure E} {Ω : Set E} (hpos : 0 < μ Ω)
    (htop : μ Ω ≠ ⊤) (D : E → ℝ) (M : ℝ) :
    rejectionAcceptProb (μ[|Ω]) D M ≤ 1 := by
  have : IsProbabilityMeasure (μ[|Ω]) := cond_isProbabilityMeasure_of_finite hpos.ne' htop
  exact rejectionAcceptProb_le_one (μ[|Ω]) D M

/-- On a finite measure space, any measurable $D$ with a $\nu$-almost-everywhere envelope is
$\nu$-integrable. -/
theorem integrable_of_isAERejectionEnvelope {ν : Measure E} [IsFiniteMeasure ν]
    {D : E → ℝ} {M : ℝ} (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) :
    Integrable D ν :=
  (integrable_const M).mono' hD.aestronglyMeasurable
    (hM.2.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

/-- Under `ProbabilityTheory.IsAERejectionEnvelope` on a finite measure space, $x \mapsto |D(x)|$
is $\nu$-integrable. -/
theorem integrable_abs_of_isAERejectionEnvelope {ν : Measure E} [IsFiniteMeasure ν]
    {D : E → ℝ} {M : ℝ} (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) :
    Integrable (fun x ↦ |D x|) ν := (integrable_of_isAERejectionEnvelope hD hM).abs

/-- Joint product-measure identity in `ℝ≥0∞` over a measurable cylinder $A \times \mathbb{R}$. -/
theorem prod_rejectionAcceptEvent_inter_prod_univ {ν : Measure E} {D : E → ℝ} {M : ℝ}
    (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) {A : Set E} (hA : MeasurableSet A) :
    (ν.prod (TauCeti.Probability.uniformMeasure 0 M))
        (rejectionAcceptEvent D M ∩ A ×ˢ univ) =
      (ENNReal.ofReal M)⁻¹ * ∫⁻ x in A, ENNReal.ofReal |D x| ∂ν := by
  rw [Measure.prod_apply
    ((measurableSet_rejectionAcceptEvent hD M).inter (hA.prod MeasurableSet.univ))]
  have hslice : (fun x ↦ TauCeti.Probability.uniformMeasure 0 M
        (Prod.mk x ⁻¹' (rejectionAcceptEvent D M ∩ A ×ˢ univ))) =
      A.indicator (fun x ↦ TauCeti.Probability.uniformMeasure 0 M
        {r : ℝ | (x, r) ∈ rejectionAcceptEvent D M}) := by
    ext x; by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]; congr 1; ext r; simp [hx]
    · have hemp : Prod.mk x ⁻¹' (rejectionAcceptEvent D M ∩ A ×ˢ univ) = ∅ := by ext r; simp [hx]
      rw [indicator_of_notMem hx, hemp, measure_empty]
  rw [hslice, lintegral_indicator hA]
  have hae : ∀ᵐ x ∂(ν.restrict A),
      TauCeti.Probability.uniformMeasure 0 M {r : ℝ | (x, r) ∈ rejectionAcceptEvent D M} =
        (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal |D x| := by
    filter_upwards [ae_restrict_of_ae hM.2] with x hx
    rw [uniformMeasure_rejectionAcceptEvent_slice hM.1 hx, ENNReal.ofReal_div_of_pos hM.1,
      ENNReal.div_eq_inv_mul]
  rw [lintegral_congr_ae hae,
    lintegral_const_mul _ (by fun_prop : Measurable fun x ↦ ENNReal.ofReal |D x|)]

/-- Real-valued joint acceptance mass on $A \times \mathbb{R}$ for a finite proposal measure $\nu$:
$(\nu \otimes \mathrm{Unif}(0, M))_{\mathbb{R}}(\mathcal{A}(D, M) \cap (A \times \mathbb{R})) =
M^{-1} \int_A |D(x)|\,\nu(\mathrm{d}x)$. -/
theorem prod_real_rejectionAcceptEvent_inter_prod_univ {ν : Measure E} [IsFiniteMeasure ν]
    {D : E → ℝ} {M : ℝ} (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) {A : Set E}
    (hA : MeasurableSet A) :
    (ν.prod (TauCeti.Probability.uniformMeasure 0 M)).real
        (rejectionAcceptEvent D M ∩ A ×ˢ univ) =
      M⁻¹ * ∫ x in A, |D x| ∂ν := by
  have hint := (integrable_abs_of_isAERejectionEnvelope hD hM).integrableOn (s := A)
  rw [Measure.real, prod_rejectionAcceptEvent_inter_prod_univ hD hM hA, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.1.le,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Global acceptance rate $p_{\mathrm{acc}}(\nu, D, M) = M^{-1} \int_E |D(x)|\,\mathrm{d}\nu$
for a finite proposal measure $\nu$. -/
theorem rejectionAcceptProb_eq {ν : Measure E} [IsFiniteMeasure ν] {D : E → ℝ} {M : ℝ}
    (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) :
    rejectionAcceptProb ν D M = M⁻¹ * ∫ x, |D x| ∂ν := by
  have huniv : rejectionAcceptEvent D M ∩ (univ : Set E) ×ˢ (univ : Set ℝ) =
      rejectionAcceptEvent D M := by ext p; simp
  simpa only [rejectionAcceptProb_apply, huniv, Measure.restrict_univ] using
    prod_real_rejectionAcceptEvent_inter_prod_univ hD hM MeasurableSet.univ

/-- Conditional domain acceptance rate: $p_{\mathrm{acc}}(\mu[\cdot \mid \Omega], D, M) =
(M\,\mu_{\mathbb{R}}(\Omega))^{-1} \int_\Omega |D(x)|\,\mu(\mathrm{d}x)$. -/
theorem rejectionAcceptProb_cond_eq {μ : Measure E} {Ω : Set E} {D : E → ℝ} {M : ℝ}
    (hΩ : MeasurableSet Ω) (hD : Measurable D) (hpos : 0 < μ Ω) (htop : μ Ω ≠ ⊤)
    (hEnv : IsRejectionEnvelope Ω D M) :
    rejectionAcceptProb (μ[|Ω]) D M = (M * μ.real Ω)⁻¹ * ∫ x in Ω, |D x| ∂μ := by
  have : IsProbabilityMeasure (μ[|Ω]) := cond_isProbabilityMeasure_of_finite hpos.ne' htop
  rw [rejectionAcceptProb_eq hD (hEnv.isAERejectionEnvelope_cond hΩ μ), cond,
    integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul, ← mul_assoc, mul_inv]

/-- When $\nu$ is finite, $D$ is measurable with $\nu$-almost-everywhere envelope $M$, and
$\int_E |D|\,\mathrm{d}\nu > 0$, `ProbabilityTheory.rejectionTargetMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_rejectionTargetMeasure {ν : Measure E} [IsFiniteMeasure ν]
    {D : E → ℝ} {M : ℝ} (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M)
    (hInt : 0 < ∫ x, |D x| ∂ν) : IsProbabilityMeasure (rejectionTargetMeasure ν D) := by
  have hZ := (ofReal_integral_eq_lintegral_ofReal (integrable_abs_of_isAERejectionEnvelope hD hM)
    (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  exact isProbabilityMeasure_normalizedDensityMeasure
    (hZ ▸ ENNReal.ofReal_pos.mpr hInt) (hZ ▸ ENNReal.ofReal_ne_top)

/-- Von Neumann's fundamental exactness identity: for any proposal measure $\nu$, measurable
weight $D$, and $\nu$-almost-everywhere envelope $M$,
$\mathcal{L}_{\mathrm{acc}}(\nu, D, M) = \pi_{\nu, |D|}$. -/
theorem rejectionAcceptedLaw_eq_rejectionTargetMeasure {ν : Measure E} {D : E → ℝ} {M : ℝ}
    (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) :
    rejectionAcceptedLaw ν D M = rejectionTargetMeasure ν D := by
  have huniv : rejectionAcceptEvent D M ∩ (univ : Set E) ×ˢ (univ : Set ℝ) =
      rejectionAcceptEvent D M := by ext p; simp
  have hacc : (ν.prod (TauCeti.Probability.uniformMeasure 0 M)) (rejectionAcceptEvent D M) =
      (ENNReal.ofReal M)⁻¹ * ∫⁻ x, ENNReal.ofReal |D x| ∂ν := by
    simpa only [huniv, Measure.restrict_univ] using
      prod_rejectionAcceptEvent_inter_prod_univ hD hM MeasurableSet.univ
  have hc₀ : (ENNReal.ofReal M)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hc_top := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hM.1).ne'
  ext A hA
  rw [rejectionAcceptedLaw_apply ν D M hA, hacc,
    prod_rejectionAcceptEvent_inter_prod_univ hD hM hA, rejectionTargetMeasure_apply ν D hA,
    ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc_top), mul_comm ((ENNReal.ofReal M)⁻¹)⁻¹ _, mul_assoc,
    ← mul_assoc ((ENNReal.ofReal M)⁻¹)⁻¹ (ENNReal.ofReal M)⁻¹ _,
    ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]

/-- When $\nu$ is finite, $D$ is measurable with $\nu$-almost-everywhere envelope $M$, and
$\int_E |D|\,\mathrm{d}\nu > 0$, `ProbabilityTheory.rejectionAcceptedLaw` is a probability measure.
-/
theorem isProbabilityMeasure_rejectionAcceptedLaw {ν : Measure E} [IsFiniteMeasure ν]
    {D : E → ℝ} {M : ℝ} (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M)
    (hInt : 0 < ∫ x, |D x| ∂ν) : IsProbabilityMeasure (rejectionAcceptedLaw ν D M) := by
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hD hM]
  exact isProbabilityMeasure_rejectionTargetMeasure hD hM hInt

/-- Real-valued set evaluation of `ProbabilityTheory.rejectionAcceptedLaw` on $A \in \mathcal{E}$
under $\int_E |D|\,\mathrm{d}\nu > 0$: $\mathcal{L}_{\mathrm{acc}}(\nu, D, M)_{\mathbb{R}}(A) =
(\int_A |D(x)|\,\nu(\mathrm{d}x)) / (\int_E |D(x)|\,\nu(\mathrm{d}x))$. -/
theorem rejectionAcceptedLaw_real_apply {ν : Measure E} [IsFiniteMeasure ν] {D : E → ℝ}
    {M : ℝ} (hD : Measurable D) (hM : IsAERejectionEnvelope ν D M) (hInt : 0 < ∫ x, |D x| ∂ν)
    {A : Set E} (hA : MeasurableSet A) :
    (rejectionAcceptedLaw ν D M).real A = (∫ x in A, |D x| ∂ν) / ∫ x, |D x| ∂ν := by
  have hint : Integrable (fun x ↦ |D x|) ν := integrable_abs_of_isAERejectionEnvelope hD hM
  have hZ_ne : ∫ x, |D x| ∂ν ≠ 0 := hInt.ne'
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hD hM,
    rejectionTargetMeasure_real_apply ν D hA,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal hInt.le, div_eq_iff hZ_ne, div_mul_cancel₀ _ hZ_ne]

/-- Uniform domain proposal exactness:
$\mathcal{L}_{\mathrm{acc}}(\mu[\cdot \mid \Omega], D, M) = \pi_{\mu|_\Omega, |D|}$. -/
theorem rejectionAcceptedLaw_cond_eq_rejectionTargetMeasure_restrict {μ : Measure E} {Ω : Set E}
    {D : E → ℝ} {M : ℝ} (hΩ : MeasurableSet Ω) (hD : Measurable D) (hpos : 0 < μ Ω)
    (htop : μ Ω ≠ ⊤) (hEnv : IsRejectionEnvelope Ω D M) :
    rejectionAcceptedLaw (μ[|Ω]) D M = rejectionTargetMeasure (μ.restrict Ω) D := by
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hD (hEnv.isAERejectionEnvelope_cond hΩ μ),
    cond, rejectionTargetMeasure_smul _ D (ENNReal.inv_ne_zero.mpr htop)
      (ENNReal.inv_ne_top.mpr hpos.ne')]

/-- Under $0 < \mu(\Omega) < \infty$, an envelope $M$ on $\Omega$, and
$\int_\Omega |D|\,\mathrm{d}\mu > 0$, $\mathcal{L}_{\mathrm{acc}}(\mu[\cdot \mid \Omega], D, M)$ is
a probability measure. -/
theorem isProbabilityMeasure_rejectionAcceptedLaw_cond {μ : Measure E} {Ω : Set E} {D : E → ℝ}
    {M : ℝ} (hΩ : MeasurableSet Ω) (hD : Measurable D) (hpos : 0 < μ Ω) (htop : μ Ω ≠ ⊤)
    (hEnv : IsRejectionEnvelope Ω D M) (hInt : 0 < ∫ x in Ω, |D x| ∂μ) :
    IsProbabilityMeasure (rejectionAcceptedLaw (μ[|Ω]) D M) := by
  have : IsProbabilityMeasure (μ[|Ω]) := cond_isProbabilityMeasure_of_finite hpos.ne' htop
  have hInt_cond : 0 < ∫ x, |D x| ∂(μ[|Ω]) := by
    rw [cond, integral_smul_measure, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htop)
      (ENNReal.inv_ne_top.mpr hpos.ne')) hInt
  exact isProbabilityMeasure_rejectionAcceptedLaw hD (hEnv.isAERejectionEnvelope_cond hΩ μ)
    hInt_cond

/-- Out-of-domain product nullity:
$(\nu \otimes \mathrm{Unif}(0, M))(\mathcal{A}(\mathbf{1}_\Omega D, M) \cap
(\Omega^{\mathrm{c}} \times \mathbb{R})) = 0$. -/
theorem prod_rejectionAcceptEvent_indicator_inter_compl (ν : Measure E) (Ω : Set E)
    (D : E → ℝ) (M : ℝ) :
    (ν.prod (TauCeti.Probability.uniformMeasure 0 M))
        (rejectionAcceptEvent (Ω.indicator D) M ∩ Ωᶜ ×ˢ univ) = 0 := by
  have hsub : rejectionAcceptEvent (Ω.indicator D) M ∩ Ωᶜ ×ˢ univ ⊆ univ ×ˢ {(0 : ℝ)} := by
    rintro ⟨x, r⟩ ⟨⟨hr0, _, hrD⟩, hx, -⟩
    rw [mem_compl_iff] at hx; rw [indicator_of_notMem hx, abs_zero] at hrD
    exact ⟨mem_univ x, mem_singleton_iff.mpr (le_antisymm hrD hr0)⟩
  exact measure_mono_null hsub (by rw [Measure.prod_prod, uniformMeasure_singleton, mul_zero])

/-- Accepted-law concentration on $\Omega$:
$\mathcal{L}_{\mathrm{acc}}(\nu, \mathbf{1}_\Omega D, M)(\Omega^{\mathrm{c}}) = 0$ for measurable
$\Omega$. -/
theorem rejectionAcceptedLaw_indicator_compl (ν : Measure E) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (D : E → ℝ) (M : ℝ) : rejectionAcceptedLaw ν (Ω.indicator D) M Ωᶜ = 0 := by
  rw [rejectionAcceptedLaw_apply ν (Ω.indicator D) M hΩ.compl,
    prod_rejectionAcceptEvent_indicator_inter_compl, mul_zero]

/-- Acceptance probability under bounding-domain indicator filtering:
$p_{\mathrm{acc}}(\mu[\cdot \mid B], \mathbf{1}_\Omega D, M) =
(M\,\mu_{\mathbb{R}}(B))^{-1} \int_\Omega |D(x)|\,\mu(\mathrm{d}x)$. -/
theorem rejectionAcceptProb_cond_indicator_eq {μ : Measure E} {Ω B : Set E} {D : E → ℝ}
    {M : ℝ} (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hΩB : Ω ⊆ B) (hD : Measurable D)
    (hμΩ : 0 < μ Ω) (hμB : μ B ≠ ⊤) (hEnv : IsRejectionEnvelope Ω D M) :
    rejectionAcceptProb (μ[|B]) (Ω.indicator D) M =
      (M * μ.real B)⁻¹ * ∫ x in Ω, |D x| ∂μ := by
  rw [rejectionAcceptProb_cond_eq hB (hD.indicator hΩ) (hμΩ.trans_le (measure_mono hΩB)) hμB
      (hEnv.indicator B)]
  simp_rw [← Real.norm_eq_abs, norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
  rw [setIntegral_indicator hΩ, inter_eq_right.mpr hΩB]

/-- Acceptance-rate ratio identity for bounding-domain indicator filtering:
$p_{\mathrm{acc}}(\mu[\cdot \mid B], \mathbf{1}_\Omega D, M) =
(\mu_{\mathbb{R}}(\Omega) / \mu_{\mathbb{R}}(B))\,p_{\mathrm{acc}}(\mu[\cdot \mid \Omega], D, M)$.
-/
theorem rejectionAcceptProb_cond_indicator_eq_mul {μ : Measure E} {Ω B : Set E} {D : E → ℝ}
    {M : ℝ} (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hΩB : Ω ⊆ B) (hD : Measurable D)
    (hμΩ : 0 < μ Ω) (hμB : μ B ≠ ⊤) (hEnv : IsRejectionEnvelope Ω D M) :
    rejectionAcceptProb (μ[|B]) (Ω.indicator D) M =
      (μ.real Ω / μ.real B) * rejectionAcceptProb (μ[|Ω]) D M := by
  have hμΩ_top : μ Ω ≠ ⊤ := ne_top_of_le_ne_top hμB (measure_mono hΩB)
  have hΩ_pos : 0 < μ.real Ω := ENNReal.toReal_pos hμΩ.ne' hμΩ_top
  have hM_ne : M ≠ 0 := hEnv.1.ne'
  rw [rejectionAcceptProb_cond_indicator_eq hΩ hB hΩB hD hμΩ hμB hEnv,
    rejectionAcceptProb_cond_eq hΩ hD hμΩ hμΩ_top hEnv]; field_simp

/-- Exactness of bounding-domain indicator filtering: uniform proposals on $B \supseteq \Omega$
with $\mathbf{1}_\Omega D$ yield the same accepted law as uniform proposals on $\Omega$ with $D$. -/
theorem rejectionAcceptedLaw_cond_indicator_eq {μ : Measure E} {Ω B : Set E} {D : E → ℝ}
    {M : ℝ} (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hΩB : Ω ⊆ B) (hD : Measurable D)
    (hμΩ : 0 < μ Ω) (hμB : μ B ≠ ⊤) (hEnv : IsRejectionEnvelope Ω D M) :
    rejectionAcceptedLaw (μ[|B]) (Ω.indicator D) M = rejectionAcceptedLaw (μ[|Ω]) D M := by
  rw [rejectionAcceptedLaw_cond_eq_rejectionTargetMeasure_restrict hB (hD.indicator hΩ)
      (hμΩ.trans_le (measure_mono hΩB)) hμB (hEnv.indicator B),
    rejectionAcceptedLaw_cond_eq_rejectionTargetMeasure_restrict hΩ hD hμΩ
      (ne_top_of_le_ne_top hμB (measure_mono hΩB)) hEnv,
    rejectionTargetMeasure_def, rejectionTargetMeasure_def, normalizedDensityMeasure_def,
    normalizedDensityMeasure_def]
  simp_rw [← Real.eNorm_eq_ofReal_abs, eNorm_indicator_eq_indicator_eNorm,
    Real.eNorm_eq_ofReal_abs]
  rw [lintegral_indicator hΩ, withDensity_indicator hΩ, Measure.restrict_restrict hΩ,
    inter_eq_left.mpr hΩB]

/-- Bounding-domain indicator filtering recovers $\pi_{\mu|_\Omega, |D|}$. -/
theorem rejectionAcceptedLaw_cond_indicator_eq_rejectionTargetMeasure {μ : Measure E}
    {Ω B : Set E} {D : E → ℝ} {M : ℝ} (hΩ : MeasurableSet Ω) (hB : MeasurableSet B)
    (hΩB : Ω ⊆ B) (hD : Measurable D) (hμΩ : 0 < μ Ω) (hμB : μ B ≠ ⊤)
    (hEnv : IsRejectionEnvelope Ω D M) :
    rejectionAcceptedLaw (μ[|B]) (Ω.indicator D) M =
      rejectionTargetMeasure (μ.restrict Ω) D := by
  rw [rejectionAcceptedLaw_cond_indicator_eq hΩ hB hΩB hD hμΩ hμB hEnv,
    rejectionAcceptedLaw_cond_eq_rejectionTargetMeasure_restrict hΩ hD hμΩ
      (ne_top_of_le_ne_top hμB (measure_mono hΩB)) hEnv]

/-- Under $\int_\Omega |D(x)|\,\mu(\mathrm{d}x) > 0$,
$\mathcal{L}_{\mathrm{acc}}(\mu[\cdot \mid B], \mathbf{1}_\Omega D, M)$ is a probability measure. -/
theorem isProbabilityMeasure_rejectionAcceptedLaw_cond_indicator {μ : Measure E} {Ω B : Set E}
    {D : E → ℝ} {M : ℝ} (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hΩB : Ω ⊆ B)
    (hD : Measurable D) (hμΩ : 0 < μ Ω) (hμB : μ B ≠ ⊤) (hEnv : IsRejectionEnvelope Ω D M)
    (hInt : 0 < ∫ x in Ω, |D x| ∂μ) :
    IsProbabilityMeasure (rejectionAcceptedLaw (μ[|B]) (Ω.indicator D) M) := by
  rw [rejectionAcceptedLaw_cond_indicator_eq hΩ hB hΩB hD hμΩ hμB hEnv]
  exact isProbabilityMeasure_rejectionAcceptedLaw_cond hΩ hD hμΩ
    (ne_top_of_le_ne_top hμB (measure_mono hΩB)) hEnv hInt

end MeasureSpaceRejectionSampling

section GeometricTrialsAndContinuumWitness

/-- For $p \in (0, 1]$, the geometric failure-count masses $(1 - p)^k p$ sum to $1$. -/
theorem tsum_geometricMeasure_eq_one {p : unitInterval} (hp : p ≠ 0) :
    ∑' k : ℕ, (1 - (p : ℝ)) ^ k * (p : ℝ) = 1 := (hasSum_one_geometricMeasure hp).tsum_eq

/-- Integrability of $k \mapsto k + 1$ under `ProbabilityTheory.geometricMeasure` for all
$p \in [0, 1]$. -/
theorem integrable_add_one_geometricMeasure (p : unitInterval) :
    Integrable (fun k : ℕ ↦ (k : ℝ) + 1) (geometricMeasure p) :=
  TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)

/-- Summability of $k \mapsto (k + 1)(1 - p)^k p$ over $\mathbb{N}$ for $p \in (0, 1]$. -/
theorem summable_add_one_mul_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * ((1 - (p : ℝ)) ^ k * (p : ℝ))) := by
  refine ((integrable_geometricMeasure_iff hp).mp (integrable_add_one_geometricMeasure p)).congr
    fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1), mul_comm]

/-- Expected single-sample trial count $\int_{\mathbb{N}} (k + 1)\,\mathrm{Geom}(p)(\mathrm{d}k) =
1 / p$ for $p \in (0, 1]$. -/
theorem integral_add_one_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ k : ℕ, ((k : ℝ) + 1) ∂(geometricMeasure p) = 1 / (p : ℝ) := by
  rw [integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    integral_const, probReal_univ, one_smul]
  have hmap : ∫ k : ℕ, (k : ℝ) ∂(geometricMeasure p) =
      ∫ x : ℝ, x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) :=
    (integral_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
      aestronglyMeasurable_id).symm
  have hp0 : (0 : ℝ) < p := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  rw [hmap, TauCeti.Probability.integral_id_map_cast_geometricMeasure]; field_simp; ring

/-- Series form $\sum_{k=0}^\infty (k + 1)(1 - p)^k p = 1 / p$ for $p \in (0, 1]$. -/
theorem tsum_add_one_mul_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∑' k : ℕ, ((k : ℝ) + 1) * ((1 - (p : ℝ)) ^ k * (p : ℝ)) = 1 / (p : ℝ) := by
  rw [← integral_add_one_geometricMeasure hp, integral_geometricMeasure hp _]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]

/-- Sum of $N$ single-sample expected geometric trial counts equals $N / p$ for $p \in (0, 1]$. -/
theorem sum_range_integral_add_one_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (N : ℕ) :
    (∑ _ ∈ Finset.range N, ∫ k : ℕ, ((k : ℝ) + 1) ∂(geometricMeasure p)) =
      (N : ℝ) / (p : ℝ) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_add_one_geometricMeasure hp,
    mul_one_div]

/-- Continuum positive witness: $M = 1$ is an envelope for $D(x) = x$ on $[0, 1]$. -/
theorem isRejectionEnvelope_Icc_id_one : IsRejectionEnvelope (Icc (0 : ℝ) 1) id 1 :=
  ⟨zero_lt_one, fun _ hx ↦ by rw [id_eq, abs_of_nonneg hx.1]; exact hx.2⟩

/-- Continuum positive witness: $M = 1$ is a $\mathrm{Unif}(0, 1)$-almost-everywhere envelope for
$D(x) = x$ on $\mathbb{R}$. -/
theorem isAERejectionEnvelope_uniformMeasure_id_one :
    IsAERejectionEnvelope (TauCeti.Probability.uniformMeasure 0 1) id 1 :=
  ⟨zero_lt_one, TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ by
    rw [id_eq, abs_of_pos hx.1]; exact hx.2⟩

private lemma integral_abs_id_uniformMeasure_zero_one :
    ∫ x : ℝ, |id x| ∂(TauCeti.Probability.uniformMeasure 0 1) = 1 / 2 := by
  have hae : (fun x : ℝ ↦ |id x|) =ᵐ[TauCeti.Probability.uniformMeasure 0 1] fun x ↦ x :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ abs_of_pos hx.1
  rw [integral_congr_ae hae, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num

/-- Continuum acceptance-rate witness: $p_{\mathrm{acc}}(\mathrm{Unif}(0, 1), \mathrm{id}, 1) =
1 / 2$. -/
theorem rejectionAcceptProb_uniformMeasure_id_one :
    rejectionAcceptProb (TauCeti.Probability.uniformMeasure 0 1) id 1 = 1 / 2 := by
  rw [rejectionAcceptProb_eq measurable_id isAERejectionEnvelope_uniformMeasure_id_one,
    integral_abs_id_uniformMeasure_zero_one]; norm_num

/-- Continuum accepted-law witness: for $t \in [0, 1]$,
$\mathcal{L}_{\mathrm{acc}}(\mathrm{Unif}(0, 1), \mathrm{id}, 1)_{\mathbb{R}}([0, t]) = t^2$. -/
theorem rejectionAcceptedLaw_uniformMeasure_id_one_real_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rejectionAcceptedLaw (TauCeti.Probability.uniformMeasure 0 1) id 1).real (Icc 0 t) =
      t ^ 2 := by
  have hInt : 0 < ∫ x : ℝ, |id x| ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    rw [integral_abs_id_uniformMeasure_zero_one]; positivity
  rw [rejectionAcceptedLaw_real_apply measurable_id isAERejectionEnvelope_uniformMeasure_id_one
    hInt measurableSet_Icc, integral_abs_id_uniformMeasure_zero_one]
  have hset : Icc 0 t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨⟨_, hxt⟩, hx0, _⟩ ↦ ⟨hx0, hxt⟩,
      fun ⟨hx0, hxt⟩ ↦ ⟨⟨hx0.le, hxt⟩, hx0, hxt.trans ht.2⟩⟩
  have hnum : ∫ x in Icc 0 t, |id x| ∂(TauCeti.Probability.uniformMeasure 0 1) = t ^ 2 / 2 := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul, Measure.restrict_restrict measurableSet_Icc, hset]
    have hae : (fun x : ℝ ↦ |id x|) =ᵐ[volume.restrict (Ioc 0 t)] fun x ↦ x :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ abs_of_pos hx.1
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le ht.1, integral_id]; ring
  rw [hnum]; ring

/-- Envelope sharpness (negative continuum witness): $M' = 1 / 2$ is not an envelope for
$D(x) = x$ on $[0, 1]$. -/
theorem not_isRejectionEnvelope_Icc_id_half : ¬ IsRejectionEnvelope (Icc (0 : ℝ) 1) id (1 / 2) := by
  intro h; have h1 := h.2 1 ⟨zero_le_one, le_rfl⟩; norm_num at h1

/-- Envelope sharpness (almost-everywhere negative continuum witness): $M' = 1 / 2$ is not a
$\mathrm{Unif}(0, 1)$-almost-everywhere envelope for $D(x) = x$. -/
theorem not_isAERejectionEnvelope_uniformMeasure_id_half :
    ¬ IsAERejectionEnvelope (TauCeti.Probability.uniformMeasure 0 1) id (1 / 2) := by
  intro h
  have hsub : Ici (3 / 4 : ℝ) ⊆ {x : ℝ | ¬ |id x| ≤ 1 / 2} := fun x hx ↦ by
    rw [mem_Ici] at hx; rw [mem_ofPred_eq, id_eq, abs_of_nonneg (by linarith)]; linarith
  have h0 : TauCeti.Probability.uniformMeasure 0 1 (Ici (3 / 4 : ℝ)) = 0 :=
    measure_mono_null hsub (ae_iff.mp h.2)
  rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num)] at h0; norm_num at h0

/-- Negative acceptance-event witness: $(1 / 4, 3 / 4) \notin \mathcal{A}(\mathrm{id}, 1)$. -/
theorem notMem_rejectionAcceptEvent_id_one_quarter :
    ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∉ rejectionAcceptEvent id 1 := by simp; norm_num

/-- Positive acceptance-event witness: $(3 / 4, 1 / 4) \in \mathcal{A}(\mathrm{id}, 1)$. -/
theorem mem_rejectionAcceptEvent_id_one_three_quarters :
    ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ rejectionAcceptEvent id 1 := by simp; norm_num

/-- Negative normalized acceptance-event witness:
$(1 / 4, 3 / 4) \notin \mathcal{A}_{\mathrm{norm}}(\mathrm{id}, 1)$. -/
theorem notMem_normRejectionAcceptEvent_id_one_quarter :
    ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∉ normRejectionAcceptEvent id 1 := by simp; norm_num

/-- Positive normalized acceptance-event witness:
$(3 / 4, 1 / 4) \in \mathcal{A}_{\mathrm{norm}}(\mathrm{id}, 1)$. -/
theorem mem_normRejectionAcceptEvent_id_one_three_quarters :
    ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ normRejectionAcceptEvent id 1 := by simp; norm_num

end GeometricTrialsAndContinuumWitness

end ProbabilityTheory
