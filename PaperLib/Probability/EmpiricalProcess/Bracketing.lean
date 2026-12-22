module

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Metric Bracketing Entropy and the Glivenko–Cantelli Theorem

Pointwise function brackets $[l, u]$, $L^1(P)$ $\varepsilon$-brackets, finite $L^1(P)$ bracketing
covers and numbers $N_{[\,]}(\varepsilon, \mathcal{F}, L^1(P)) \in \mathbb{N} \cup \{\infty\}$,
deterministic finite-bracket discrepancy sandwich inequalities, bracketing calculus and Lipschitz
parameter bounds via `Metric.externalCoveringNumber`, the Blum–DeHardt Glivenko–Cantelli theorem
under pairwise independence, and atomless versus atomic witnesses for finite-subset indicators.

## Main declarations

- `ProbabilityTheory.functionBracket`, `ProbabilityTheory.IsL1Bracket`,
  `ProbabilityTheory.IsBracketingCover`, `ProbabilityTheory.bracketingNumber`,
  `ProbabilityTheory.IsGlivenkoCantelliAlong`, `ProbabilityTheory.IsGlivenkoCantelli`: brackets,
  bracketing covers/numbers in `ℕ∞`, and Glivenko–Cantelli predicates.
- `ProbabilityTheory.integrable_of_isBracketingCover`, `ProbabilityTheory.bracketEnvelopeMax`,
  `ProbabilityTheory.empiricalSupDiscrepancy_le_add_bracketEnvelopeMax`: automatic $L^1(P)$
  integrability and deterministic finite-bracket sandwich inequality.
- `ProbabilityTheory.bracketingNumber_anti_eps_mono_set`,
  `ProbabilityTheory.bracketingNumber_two_mul_le_card_of_uniformBall`,
  `ProbabilityTheory.integrable_of_lipschitz_dist`,
  `ProbabilityTheory.bracketingNumber_range_le_externalCoveringNumber_of_lipschitz`,
  `ProbabilityTheory.bracketingNumber_range_lt_top_of_lipschitz`: bracketing calculus, uniform-ball
  comparison, and Lipschitz-in-parameter covering bounds.
- `ProbabilityTheory.isGlivenkoCantelliAlong_of_bracketingNumber_lt_top`,
  `ProbabilityTheory.isGlivenkoCantelli_of_bracketingNumber_lt_top`,
  `ProbabilityTheory.finiteIndicatorClass`,
  `ProbabilityTheory.not_isGlivenkoCantelli_finiteIndicatorClass`,
  `ProbabilityTheory.bracketingNumber_finiteIndicatorClass_eq_top`,
  `ProbabilityTheory.exists_nontrivial_isL1Bracket_separation`,
  `ProbabilityTheory.exists_nontrivial_isGlivenkoCantelliAlong_separation`,
  `ProbabilityTheory.exists_nontrivial_glivenkoCantelli_separation`: Blum–DeHardt Glivenko–Cantelli
  theorem, atomless failure for `finiteIndicatorClass`, and `[Nontrivial]` separation witnesses.

## References

* Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance estimation of
  multi-dimensional Lévy processes*, arXiv:2011.12697 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Function Brackets, Bracketing Numbers, and the Glivenko–Cantelli Property -/

section PointwiseBracket
variable {α : Type*}
/-- Pointwise function bracket $[l, u] := \{f : \alpha \to \mathbb{R} \mid l \le f \le u\}$. -/
def functionBracket (l u : α → ℝ) : Set (α → ℝ) := {f | ∀ a, l a ≤ f a ∧ f a ≤ u a}

/-- Definitional expansion of `functionBracket`. -/
lemma functionBracket_def (l u : α → ℝ) :
    functionBracket l u = {f | ∀ a, l a ≤ f a ∧ f a ≤ u a} := rfl

/-- Membership characterization for `functionBracket`. -/
@[simp, grind =] theorem mem_functionBracket_iff {l u f : α → ℝ} :
    f ∈ functionBracket l u ↔ ∀ a, l a ≤ f a ∧ f a ≤ u a := Iff.rfl

/-- Every function belongs to the degenerate bracket $[f, f]$. -/
theorem self_mem_functionBracket (f : α → ℝ) : f ∈ functionBracket f f :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- The lower endpoint $l$ belongs to $[l, u]$ whenever $l \le u$ pointwise. -/
theorem left_mem_functionBracket {l u : α → ℝ} (hlu : ∀ a, l a ≤ u a) :
    l ∈ functionBracket l u := fun a ↦ ⟨le_rfl, hlu a⟩

/-- The upper endpoint $u$ belongs to $[l, u]$ whenever $l \le u$ pointwise. -/
theorem right_mem_functionBracket {l u : α → ℝ} (hlu : ∀ a, l a ≤ u a) :
    u ∈ functionBracket l u := fun a ↦ ⟨hlu a, le_rfl⟩

/-- A function bracket $[l, u]$ is nonempty iff $l(a) \le u(a)$ for all $a \in \alpha$. -/
@[simp] theorem functionBracket_nonempty_iff {l u : α → ℝ} :
    (functionBracket l u).Nonempty ↔ ∀ a, l a ≤ u a :=
  ⟨fun ⟨_, hf⟩ a ↦ (hf a).1.trans (hf a).2, fun hlu ↦ ⟨l, left_mem_functionBracket hlu⟩⟩

/-- Enlarging the endpoints widens `functionBracket`. -/
theorem functionBracket_mono {l' l u u' : α → ℝ} (hl : ∀ a, l' a ≤ l a) (hu : ∀ a, u a ≤ u' a) :
    functionBracket l u ⊆ functionBracket l' u' :=
  fun _ hf a ↦ ⟨(hl a).trans (hf a).1, (hf a).2.trans (hu a)⟩

/-- The finite family $\{(g - \delta, g + \delta) : g \in G\}$ of uniform $\delta$-ball brackets. -/
def uniformBallBrackets (δ : ℝ) (G : Finset (α → ℝ)) : Finset ((α → ℝ) × (α → ℝ)) :=
  G.map ⟨fun g ↦ (fun a ↦ g a - δ, fun a ↦ g a + δ),
    fun _ _ h ↦ funext fun a ↦ sub_left_injective (congrFun (congrArg Prod.fst h) a)⟩

/-- Definitional expansion of `uniformBallBrackets`. -/
lemma uniformBallBrackets_def (δ : ℝ) (G : Finset (α → ℝ)) :
    uniformBallBrackets δ G = G.map ⟨fun g ↦ (fun a ↦ g a - δ, fun a ↦ g a + δ),
      fun _ _ h ↦ funext fun a ↦ sub_left_injective (congrFun (congrArg Prod.fst h) a)⟩ := rfl

/-- Membership characterization for `uniformBallBrackets`. -/
@[simp, grind =] theorem mem_uniformBallBrackets_iff {δ : ℝ} {G : Finset (α → ℝ)}
    {p : (α → ℝ) × (α → ℝ)} :
    p ∈ uniformBallBrackets δ G ↔ ∃ g ∈ G, (fun a ↦ g a - δ, fun a ↦ g a + δ) = p := by
  rw [uniformBallBrackets_def, Finset.mem_map]; rfl

/-- Cardinality of `uniformBallBrackets δ G` equals `G.card`. -/
@[simp, grind =] theorem card_uniformBallBrackets (δ : ℝ) (G : Finset (α → ℝ)) :
    (uniformBallBrackets δ G).card = G.card := Finset.card_map _

/-- Finite family $\{(f_\theta - \delta F, f_\theta + \delta F) : \theta \in J\}$. -/
def lipschitzBrackets {Θ : Type*} [DecidableEq ((α → ℝ) × (α → ℝ))] (f : Θ → α → ℝ) (F : α → ℝ)
    (δ : ℝ) (J : Finset Θ) : Finset ((α → ℝ) × (α → ℝ)) :=
  J.image fun θ ↦ (f θ - δ • F, f θ + δ • F)

/-- Definitional expansion of `lipschitzBrackets`. -/
lemma lipschitzBrackets_def {Θ : Type*} [DecidableEq ((α → ℝ) × (α → ℝ))] (f : Θ → α → ℝ)
    (F : α → ℝ) (δ : ℝ) (J : Finset Θ) :
    lipschitzBrackets f F δ J = J.image fun θ ↦ (f θ - δ • F, f θ + δ • F) := rfl

/-- Membership characterization for `lipschitzBrackets`. -/
@[simp, grind =] theorem mem_lipschitzBrackets_iff {Θ : Type*} [DecidableEq ((α → ℝ) × (α → ℝ))]
    {f : Θ → α → ℝ} {F : α → ℝ} {δ : ℝ} {J : Finset Θ} {p : (α → ℝ) × (α → ℝ)} :
    p ∈ lipschitzBrackets f F δ J ↔ ∃ θ ∈ J, (f θ - δ • F, f θ + δ • F) = p := Finset.mem_image

/-- `lipschitzBrackets` has cardinality at most `J.card`. -/
theorem card_lipschitzBrackets_le {Θ : Type*} [DecidableEq ((α → ℝ) × (α → ℝ))] (f : Θ → α → ℝ)
    (F : α → ℝ) (δ : ℝ) (J : Finset Θ) : (lipschitzBrackets f F δ J).card ≤ J.card :=
  Finset.card_image_le
end PointwiseBracket

section MeasureBracketing
variable {α : Type*} [MeasurableSpace α]
/-- An $L^1(P)$ $\varepsilon$-bracket $(l, u)$: $l, u \in L^1(P)$, $l \le u$ pointwise, and
$\int (u - l)\,\mathrm{d}P \le \varepsilon$. -/
def IsL1Bracket (P : Measure α) (ε : ℝ) (l u : α → ℝ) : Prop :=
  Integrable l P ∧ Integrable u P ∧ (∀ a, l a ≤ u a) ∧ ∫ a, (u a - l a) ∂P ≤ ε

/-- Definitional expansion of `IsL1Bracket`. -/
lemma isL1Bracket_def (P : Measure α) (ε : ℝ) (l u : α → ℝ) : IsL1Bracket P ε l u =
    (Integrable l P ∧ Integrable u P ∧ (∀ a, l a ≤ u a) ∧ ∫ a, (u a - l a) ∂P ≤ ε) := rfl

/-- Characterization of `IsL1Bracket` by integrability, pointwise order, and $L^1(P)$ gap. -/
@[simp, grind =] theorem isL1Bracket_iff {P : Measure α} {ε : ℝ} {l u : α → ℝ} :
    IsL1Bracket P ε l u ↔
      Integrable l P ∧ Integrable u P ∧ (∀ a, l a ≤ u a) ∧ ∫ a, (u a - l a) ∂P ≤ ε := Iff.rfl

/-- Lower endpoint integrability of an $L^1(P)$ $\varepsilon$-bracket. -/
theorem IsL1Bracket.integrable_left {P : Measure α} {ε : ℝ} {l u : α → ℝ}
    (h : IsL1Bracket P ε l u) : Integrable l P := h.1

/-- Upper endpoint integrability of an $L^1(P)$ $\varepsilon$-bracket. -/
theorem IsL1Bracket.integrable_right {P : Measure α} {ε : ℝ} {l u : α → ℝ}
    (h : IsL1Bracket P ε l u) : Integrable u P := h.2.1

/-- Pointwise order $l(a) \le u(a)$ of an $L^1(P)$ $\varepsilon$-bracket. -/
theorem IsL1Bracket.le {P : Measure α} {ε : ℝ} {l u : α → ℝ}
    (h : IsL1Bracket P ε l u) (a : α) : l a ≤ u a := h.2.2.1 a

/-- $L^1(P)$ width bound $\int (u - l)\,\mathrm{d}P \le \varepsilon$. -/
theorem IsL1Bracket.integral_sub_le {P : Measure α} {ε : ℝ} {l u : α → ℝ}
    (h : IsL1Bracket P ε l u) : ∫ a, (u a - l a) ∂P ≤ ε := h.2.2.2

/-- Every $L^1(P)$ $\varepsilon$-bracket forces $\varepsilon \ge 0$ since $u - l \ge 0$. -/
theorem IsL1Bracket.eps_nonneg {P : Measure α} {ε : ℝ} {l u : α → ℝ} (h : IsL1Bracket P ε l u) :
    0 ≤ ε := (integral_nonneg fun a ↦ sub_nonneg.mpr (h.le a)).trans h.integral_sub_le

/-- Monotonicity of `IsL1Bracket` in the scale parameter $\varepsilon$. -/
theorem IsL1Bracket.mono_eps {P : Measure α} {ε₁ ε₂ : ℝ} {l u : α → ℝ}
    (h : IsL1Bracket P ε₁ l u) (hε : ε₁ ≤ ε₂) : IsL1Bracket P ε₂ l u :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hε⟩

/-- Any $f \in L^1(P)$ forms an $L^1(P)$ $\varepsilon$-bracket $(f, f)$ for $\varepsilon \ge 0$. -/
theorem isL1Bracket_self {P : Measure α} {ε : ℝ} {f : α → ℝ} (hf : Integrable f P) (hε : 0 ≤ ε) :
    IsL1Bracket P ε f f := ⟨hf, hf, fun _ ↦ le_rfl, by simpa using hε⟩

/-- Finite $L^1(P)$ $\varepsilon$-bracketing cover $B$ of $\mathcal{F}$. -/
def IsBracketingCover (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (B : Finset ((α → ℝ) × (α → ℝ))) : Prop :=
  (∀ p ∈ B, IsL1Bracket P ε p.1 p.2) ∧ ∀ f ∈ ℱ, ∃ p ∈ B, f ∈ functionBracket p.1 p.2

/-- Definitional expansion of `IsBracketingCover`. -/
lemma isBracketingCover_def (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (B : Finset ((α → ℝ) × (α → ℝ))) : IsBracketingCover P ε ℱ B =
      ((∀ p ∈ B, IsL1Bracket P ε p.1 p.2) ∧ ∀ f ∈ ℱ, ∃ p ∈ B, f ∈ functionBracket p.1 p.2) := rfl

/-- Characterization of `IsBracketingCover` by $L^1(P)$ bracket validity and covering of
$\mathcal{F}$. -/
@[simp, grind =] theorem isBracketingCover_iff {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} : IsBracketingCover P ε ℱ B ↔
      (∀ p ∈ B, IsL1Bracket P ε p.1 p.2) ∧ ∀ f ∈ ℱ, ∃ p ∈ B, f ∈ functionBracket p.1 p.2 :=
  Iff.rfl

/-- The empty bracket family covers the empty function class at every scale $\varepsilon$. -/
theorem isBracketingCover_empty_both (P : Measure α) (ε : ℝ) :
    IsBracketingCover P ε (∅ : Set (α → ℝ)) ∅ := by simp

/-- The empty bracket family covers $\mathcal{F}$ iff $\mathcal{F} = \emptyset$. -/
theorem isBracketingCover_empty_right {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    IsBracketingCover P ε ℱ ∅ ↔ ℱ = ∅ :=
  ⟨fun ⟨_, hcov⟩ ↦ eq_empty_iff_forall_notMem.mpr fun f hf ↦
    let ⟨_, hp, _⟩ := hcov f hf; Finset.notMem_empty _ hp, fun h ↦ by simp [h]⟩

/-- Any bracketing cover of a nonempty class $\mathcal{F}$ is nonempty. -/
theorem IsBracketingCover.nonempty_of_nonempty {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsBracketingCover P ε ℱ B) (hℱ : ℱ.Nonempty) :
    B.Nonempty := let ⟨f, hf⟩ := hℱ; let ⟨p, hp, _⟩ := hB.2 f hf; ⟨p, hp⟩

/-- Any nonempty bracketing cover forces $\varepsilon \ge 0$. -/
theorem IsBracketingCover.eps_nonneg_of_nonempty {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsBracketingCover P ε ℱ B) (hne : B.Nonempty) :
    0 ≤ ε := let ⟨p, hp⟩ := hne; (hB.1 p hp).eps_nonneg

/-- Enlarging $\varepsilon_1 \le \varepsilon_2$ preserves `IsBracketingCover`. -/
theorem IsBracketingCover.mono_eps {P : Measure α} {ε₁ ε₂ : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsBracketingCover P ε₁ ℱ B) (hε : ε₁ ≤ ε₂) :
    IsBracketingCover P ε₂ ℱ B := ⟨fun p hp ↦ (hB.1 p hp).mono_eps hε, hB.2⟩

/-- Restricting to a subclass $\mathcal{F} \subseteq \mathcal{G}$ preserves `IsBracketingCover`. -/
theorem IsBracketingCover.mono_set {P : Measure α} {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsBracketingCover P ε 𝒢 B) (hsub : ℱ ⊆ 𝒢) :
    IsBracketingCover P ε ℱ B := ⟨hB.1, fun f hf ↦ hB.2 f (hsub hf)⟩

/-- Union of finite $\varepsilon$-bracketing covers of $\mathcal{F}$ and $\mathcal{G}$. -/
theorem IsBracketingCover.union {P : Measure α} {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)}
    {B₁ B₂ : Finset ((α → ℝ) × (α → ℝ))} [DecidableEq ((α → ℝ) × (α → ℝ))]
    (h₁ : IsBracketingCover P ε ℱ B₁) (h₂ : IsBracketingCover P ε 𝒢 B₂) :
    IsBracketingCover P ε (ℱ ∪ 𝒢) (B₁ ∪ B₂) :=
  ⟨fun p hp ↦ (Finset.mem_union.mp hp).elim (h₁.1 p) (h₂.1 p), fun f hf ↦ hf.elim
    (fun hf₁ ↦ let ⟨p, hp, hpf⟩ := h₁.2 f hf₁; ⟨p, Finset.mem_union_left B₂ hp, hpf⟩)
    (fun hf₂ ↦ let ⟨p, hp, hpf⟩ := h₂.2 f hf₂; ⟨p, Finset.mem_union_right B₁ hp, hpf⟩)⟩

/-- The $L^1(P)$ bracketing number $N_{[\,]}(\varepsilon, \mathcal{F}, L^1(P)) \in \mathbb{N} \cup
\{\infty\}$ ($\top$ when no finite $L^1(P)$ $\varepsilon$-bracketing cover exists). -/
def bracketingNumber (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sInf ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) '' {B | IsBracketingCover P ε ℱ B})

/-- Definitional expansion of `bracketingNumber`. -/
lemma bracketingNumber_def (P : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    bracketingNumber P ε ℱ = sInf ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsBracketingCover P ε ℱ B}) := rfl

/-- Every finite $L^1(P)$ $\varepsilon$-bracketing cover $B$ gives `bracketingNumber ≤ B.card`. -/
theorem bracketingNumber_le_card {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsBracketingCover P ε ℱ B) :
    bracketingNumber P ε ℱ ≤ B.card := csInf_le (OrderBot.bddBelow _) ⟨B, hB, rfl⟩

/-- The $L^1(P)$ bracketing number of the empty class is `0`. -/
@[simp, grind =] theorem bracketingNumber_empty (P : Measure α) (ε : ℝ) :
    bracketingNumber P ε (∅ : Set (α → ℝ)) = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using bracketingNumber_le_card (isBracketingCover_empty_both P ε))

/-- `bracketingNumber P ε ℱ` vanishes iff $\mathcal{F} = \emptyset$. -/
@[simp] theorem bracketingNumber_eq_zero_iff {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    bracketingNumber P ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ bracketingNumber_empty P ε⟩
  by_contra hne
  have hone : (1 : ℕ∞) ≤ bracketingNumber P ε ℱ := by
    rw [bracketingNumber_def]; refine le_sInf fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr
      (Nat.succ_le_of_lt (hB.nonempty_of_nonempty (ne_empty_iff_nonempty.mp hne)).card_pos)
  exact absurd (hone.trans_eq h0) (by simp)

/-- `bracketingNumber P ε ℱ` is strictly positive iff $\mathcal{F}$ is nonempty. -/
theorem bracketingNumber_pos_iff {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    0 < bracketingNumber P ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, bracketingNumber_eq_zero_iff, ← ne_empty_iff_nonempty]

/-- `bracketingNumber P ε ℱ ≠ ⊤` iff a finite $L^1(P)$ $\varepsilon$-bracketing cover exists. -/
theorem bracketingNumber_ne_top_iff {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    bracketingNumber P ε ℱ ≠ ⊤ ↔ ∃ B, IsBracketingCover P ε ℱ B := by
  rw [bracketingNumber_def]
  refine ⟨fun hne ↦ ?_, fun ⟨B, hB⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top B.card) (bracketingNumber_le_card hB)⟩
  by_contra! hall
  have hemp : ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsBracketingCover P ε ℱ B}) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨B, hB, _⟩ ↦ hall B hB
  exact hne (by rw [hemp, sInf_empty])

/-- `bracketingNumber P ε ℱ < ⊤` iff a finite $L^1(P)$ $\varepsilon$-bracketing cover exists. -/
theorem bracketingNumber_lt_top_iff {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    bracketingNumber P ε ℱ < ⊤ ↔ ∃ B, IsBracketingCover P ε ℱ B :=
  lt_top_iff_ne_top.trans bracketingNumber_ne_top_iff

/-- `bracketingNumber P ε ℱ = ⊤` iff no finite $L^1(P)$ $\varepsilon$-bracketing cover exists. -/
theorem bracketingNumber_eq_top_iff {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    bracketingNumber P ε ℱ = ⊤ ↔ ∀ B, ¬ IsBracketingCover P ε ℱ B := by
  rw [← not_iff_not, ← ne_eq, bracketingNumber_ne_top_iff]; push Not; rfl

/-- Attainment of the minimum cardinality whenever `bracketingNumber P ε ℱ < ⊤`. -/
theorem exists_isBracketingCover_card_eq {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    (h : bracketingNumber P ε ℱ < ⊤) :
    ∃ B, IsBracketingCover P ε ℱ B ∧ (B.card : ℕ∞) = bracketingNumber P ε ℱ := by
  obtain ⟨B₀, hB₀⟩ := bracketingNumber_lt_top_iff.mp h
  obtain ⟨B, hB, hcard⟩ := csInf_mem (s := (fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
    {B | IsBracketingCover P ε ℱ B}) ⟨B₀.card, B₀, hB₀, rfl⟩
  exact ⟨B, hB, hcard⟩

/-- A singleton $\{f\}$ with $f \in L^1(P)$ has bracketing number $1$ for $\varepsilon \ge 0$. -/
theorem bracketingNumber_singleton {P : Measure α} {ε : ℝ} {f : α → ℝ}
    (hf : Integrable f P) (hε : 0 ≤ ε) : bracketingNumber P ε {f} = 1 := by
  classical
  have hcov : IsBracketingCover P ε {f} {(f, f)} :=
    ⟨fun p hp ↦ (Finset.mem_singleton.mp hp).symm ▸ isL1Bracket_self hf hε,
     fun g hg ↦ ⟨(f, f), Finset.mem_singleton_self (f, f),
       (mem_singleton_iff.mp hg) ▸ self_mem_functionBracket f⟩⟩
  exact le_antisymm (by simpa using bracketingNumber_le_card hcov)
    (Order.one_le_iff_pos.mpr (bracketingNumber_pos_iff.mpr (singleton_nonempty f)))
end MeasureBracketing

section GlivenkoCantelliPredicates
variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
/-- $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ is Glivenko–Cantelli along $X : \mathbb{N} \to
\Omega \to \alpha$ on $(\Omega, \mu)$ relative to $P$ if $\|\hat{P}_{X(\omega), n} -
P\|_{\mathcal{F}} \to 0$ $\mu$-almost surely. -/
def IsGlivenkoCantelliAlong (P : Measure α) (ℱ : Set (α → ℝ)) (μ : Measure Ω)
    (X : ℕ → Ω → α) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto
    (fun n : ℕ ↦ empiricalSupDiscrepancy P ℱ (fun k : Fin (n + 1) ↦ X k ω)) atTop (𝓝 0)

/-- Definitional expansion of `IsGlivenkoCantelliAlong`. -/
lemma isGlivenkoCantelliAlong_def (P : Measure α) (ℱ : Set (α → ℝ)) (μ : Measure Ω)
    (X : ℕ → Ω → α) : IsGlivenkoCantelliAlong P ℱ μ X = ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P ℱ (fun k : Fin (n + 1) ↦ X k ω)) atTop (𝓝 0) := rfl

/-- Almost-sure convergence characterization of `IsGlivenkoCantelliAlong`. -/
@[simp, grind =] theorem isGlivenkoCantelliAlong_iff {P : Measure α} {ℱ : Set (α → ℝ)}
    {μ : Measure Ω} {X : ℕ → Ω → α} : IsGlivenkoCantelliAlong P ℱ μ X ↔ ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P ℱ (fun k : Fin (n + 1) ↦ X k ω)) atTop (𝓝 0) :=
  Iff.rfl

/-- The empty function class is trivially Glivenko–Cantelli along every sequence. -/
theorem isGlivenkoCantelliAlong_empty (P : Measure α) (μ : Measure Ω) (X : ℕ → Ω → α) :
    IsGlivenkoCantelliAlong P ∅ μ X := by simp

/-- $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ is $P$-Glivenko–Cantelli if
$\|\hat{P}_{\omega, n} - P\|_{\mathcal{F}} \to 0$ for $P^{\otimes \mathbb{N}}$-almost every
$\omega \in \alpha^{\mathbb{N}}$. -/
def IsGlivenkoCantelli (P : Measure α) (ℱ : Set (α → ℝ)) : Prop :=
  IsGlivenkoCantelliAlong P ℱ (Measure.infinitePi fun _ : ℕ ↦ P) (fun n ω ↦ ω n)

/-- Definitional expansion of `IsGlivenkoCantelli`. -/
lemma isGlivenkoCantelli_def (P : Measure α) (ℱ : Set (α → ℝ)) : IsGlivenkoCantelli P ℱ =
    IsGlivenkoCantelliAlong P ℱ (Measure.infinitePi fun _ : ℕ ↦ P) (fun n ω ↦ ω n) := rfl

/-- Almost-sure convergence characterization of `IsGlivenkoCantelli` on `Measure.infinitePi`. -/
@[simp, grind =] theorem isGlivenkoCantelli_iff {P : Measure α} {ℱ : Set (α → ℝ)} :
    IsGlivenkoCantelli P ℱ ↔ ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P ℱ (fun k : Fin (n + 1) ↦ ω k)) atTop (𝓝 0) := Iff.rfl

/-- The empty function class is trivially $P$-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_empty (P : Measure α) : IsGlivenkoCantelli P ∅ := by simp
end GlivenkoCantelliPredicates

/-! ### Deterministic Finite-Bracket Discrepancy Sandwich Inequality -/

section BracketDiscrepancyBound
variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]
/-- Every $P$-a.e. measurable $f \in [l, u]$ in an $L^1(P)$ bracket belongs to $L^1(P)$. -/
theorem integrable_of_mem_functionBracket {P : Measure α} {ε : ℝ} {l u f : α → ℝ}
    (hbr : IsL1Bracket P ε l u) (hf : AEMeasurable f P) (hmem : f ∈ functionBracket l u) :
    Integrable f P := by
  refine (hbr.integrable_left.abs.add hbr.integrable_right.abs).mono' hf.aestronglyMeasurable
    (ae_of_all P fun a ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.mpr ⟨by linarith [(hmem a).1, neg_abs_le (l a), abs_nonneg (u a)],
    by linarith [(hmem a).2, le_abs_self (u a), abs_nonneg (l a)]⟩

/-- Every $P$-a.e. measurable $f \in \mathcal{F}$ under an $L^1(P)$ cover belongs to $L^1(P)$. -/
theorem integrable_of_isBracketingCover {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hcov : IsBracketingCover P ε ℱ B)
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f P) {f : α → ℝ} (hf : f ∈ ℱ) : Integrable f P :=
  let ⟨p, hp, hpf⟩ := hcov.2 f hf; integrable_of_mem_functionBracket (hcov.1 p hp) (hmeas f hf) hpf

/-- Single-bracket deterministic sandwich inequality for $f \in [l, u]$ in $L^1(P)$. -/
theorem abs_empiricalExpectation_sub_integral_le_of_isL1Bracket {P : Measure α} {ε : ℝ}
    {l u f : α → ℝ} (hbr : IsL1Bracket P ε l u) (hf : Integrable f P)
    (hmem : f ∈ functionBracket l u) (x : κ → α) :
    |empiricalExpectation x f - ∫ a, f a ∂P| ≤
      ε + max |empiricalExpectation x u - ∫ a, u a ∂P|
              |empiricalExpectation x l - ∫ a, l a ∂P| := by
  have hel : empiricalExpectation x l ≤ empiricalExpectation x f :=
    empiricalExpectation_mono fun i ↦ (hmem (x i)).1
  have heu : empiricalExpectation x f ≤ empiricalExpectation x u :=
    empiricalExpectation_mono fun i ↦ (hmem (x i)).2
  have hil : ∫ a, l a ∂P ≤ ∫ a, f a ∂P := integral_mono hbr.integrable_left hf fun a ↦ (hmem a).1
  have hiu : ∫ a, f a ∂P ≤ ∫ a, u a ∂P := integral_mono hf hbr.integrable_right fun a ↦ (hmem a).2
  have hgap : ∫ a, u a ∂P - ∫ a, l a ∂P ≤ ε :=
    (integral_sub hbr.integrable_right hbr.integrable_left).symm.trans_le hbr.integral_sub_le
  set du := empiricalExpectation x u - ∫ a, u a ∂P; set dl := empiricalExpectation x l - ∫ a, l a ∂P
  exact abs_le.mpr ⟨by linarith [neg_abs_le dl, le_max_right |du| |dl|],
    by linarith [le_abs_self du, le_max_left |du| |dl|]⟩

/-- Finite bracket-envelope maximum
$\max_{(l, u) \in B} \max(|\hat{P}_x u - P u|, |\hat{P}_x l - P l|)$ over $B$. -/
def bracketEnvelopeMax (P : Measure α) (B : Finset ((α → ℝ) × (α → ℝ))) (hB : B.Nonempty)
    (x : κ → α) : ℝ := B.sup' hB fun p ↦
  max |empiricalExpectation x p.2 - ∫ a, p.2 a ∂P| |empiricalExpectation x p.1 - ∫ a, p.1 a ∂P|

/-- Definitional expansion of `bracketEnvelopeMax`. -/
lemma bracketEnvelopeMax_def (P : Measure α) (B : Finset ((α → ℝ) × (α → ℝ))) (hB : B.Nonempty)
    (x : κ → α) : bracketEnvelopeMax P B hB x = B.sup' hB fun p ↦
      max |empiricalExpectation x p.2 - ∫ a, p.2 a ∂P|
          |empiricalExpectation x p.1 - ∫ a, p.1 a ∂P| := rfl

/-- On a singleton bracket family `{p}`, `bracketEnvelopeMax` evaluates the endpoint discrepancy
maximum for `p`. -/
@[simp, grind =] theorem bracketEnvelopeMax_singleton (P : Measure α) (p : (α → ℝ) × (α → ℝ))
    (x : κ → α) : bracketEnvelopeMax P {p} (Finset.singleton_nonempty p) x =
      max |empiricalExpectation x p.2 - ∫ a, p.2 a ∂P|
          |empiricalExpectation x p.1 - ∫ a, p.1 a ∂P| := by simp [bracketEnvelopeMax_def]

/-- `bracketEnvelopeMax` is unconditionally nonnegative at every sample configuration. -/
theorem bracketEnvelopeMax_nonneg (P : Measure α) (B : Finset ((α → ℝ) × (α → ℝ)))
    (hB : B.Nonempty) (x : κ → α) : 0 ≤ bracketEnvelopeMax P B hB x :=
  let ⟨_, hp⟩ := hB
  (abs_nonneg _).trans ((le_max_left _ _).trans (Finset.le_sup' (fun q : (α → ℝ) × (α → ℝ) ↦
    max |empiricalExpectation x q.2 - ∫ a, q.2 a ∂P|
        |empiricalExpectation x q.1 - ∫ a, q.1 a ∂P|) hp))

private lemma abs_sub_le_add_bracketEnvelopeMax {P : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : B.Nonempty) (hcov : IsBracketingCover P ε ℱ B)
    (hint : ∀ f ∈ ℱ, Integrable f P) {f : α → ℝ} (hf : f ∈ ℱ) (x : κ → α) :
    |empiricalExpectation x f - ∫ a, f a ∂P| ≤ ε + bracketEnvelopeMax P B hB x :=
  let ⟨p, hp, hmem⟩ := hcov.2 f hf
  (abs_empiricalExpectation_sub_integral_le_of_isL1Bracket (hcov.1 p hp) (hint f hf) hmem x).trans
    (add_le_add_right (Finset.le_sup' (fun q : (α → ℝ) × (α → ℝ) ↦
      max |empiricalExpectation x q.2 - ∫ a, q.2 a ∂P|
          |empiricalExpectation x q.1 - ∫ a, q.1 a ∂P|) hp) ε)

/-- Any $P$-a.e. measurable class with a finite $L^1(P)$ cover has `BddAbove` deviations. -/
theorem bddAbove_empiricalSupDiscrepancy_of_isBracketingCover {P : Measure α} {ε : ℝ}
    {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))} (hcov : IsBracketingCover P ε ℱ B)
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f P) (x : κ → α) :
    BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  · exact ⟨ε + bracketEnvelopeMax P B (hcov.nonempty_of_nonempty hℱ) x, fun _ ⟨_, hf, hEq⟩ ↦
      hEq ▸ abs_sub_le_add_bracketEnvelopeMax (hcov.nonempty_of_nonempty hℱ) hcov
        (fun _ hg ↦ integrable_of_isBracketingCover hcov hmeas hg) hf x⟩

/-- Deterministic finite-bracket discrepancy sandwich inequality for integrable classes (including
$\mathcal{F} = \emptyset$): $\|\hat{P}_x - P\|_{\mathcal{F}} \le \varepsilon + M_x(B)$. -/
theorem empiricalSupDiscrepancy_le_add_bracketEnvelopeMax_of_integrable {P : Measure α} {ε : ℝ}
    {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))} (hB : B.Nonempty)
    (hcov : IsBracketingCover P ε ℱ B) (hint : ∀ f ∈ ℱ, Integrable f P) (x : κ → α) :
    empiricalSupDiscrepancy P ℱ x ≤ ε + bracketEnvelopeMax P B hB x :=
  (empiricalSupDiscrepancy_le_iff
    (add_nonneg (hcov.eps_nonneg_of_nonempty hB) (bracketEnvelopeMax_nonneg P B hB x))
    ⟨ε + bracketEnvelopeMax P B hB x, fun _ ⟨_, hf, hEq⟩ ↦
      hEq ▸ abs_sub_le_add_bracketEnvelopeMax hB hcov hint hf x⟩).mpr
    fun _ hf ↦ abs_sub_le_add_bracketEnvelopeMax hB hcov hint hf x

/-- Deterministic finite-bracket discrepancy sandwich inequality: for every class $\mathcal{F}$ of
$P$-almost everywhere measurable functions (including $\mathcal{F} = \emptyset$) covered by a
nonempty finite $L^1(P)$ $\varepsilon$-bracketing cover $B$, and every $x : \kappa \to \alpha$,
$\|\hat{P}_x - P\|_{\mathcal{F}} \le \varepsilon +
\max_{(l, u) \in B} \max(|\hat{P}_x u - P u|,\, |\hat{P}_x l - P l|)$. -/
theorem empiricalSupDiscrepancy_le_add_bracketEnvelopeMax {P : Measure α} {ε : ℝ}
    {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))} (hB : B.Nonempty)
    (hcov : IsBracketingCover P ε ℱ B) (hmeas : ∀ f ∈ ℱ, AEMeasurable f P) (x : κ → α) :
    empiricalSupDiscrepancy P ℱ x ≤ ε + bracketEnvelopeMax P B hB x :=
  empiricalSupDiscrepancy_le_add_bracketEnvelopeMax_of_integrable hB hcov
    (fun _ hf ↦ integrable_of_isBracketingCover hcov hmeas hf) x
end BracketDiscrepancyBound

/-! ### Bracketing Number Calculus and Lipschitz-in-Parameter Bracketing -/

section BracketingCalculus
variable {α : Type*} [MeasurableSpace α]
/-- `bracketingNumber` is monotone in $\mathcal{F}$ and antitone in $\varepsilon$. -/
theorem bracketingNumber_anti_eps_mono_set {P : Measure α} {ε₁ ε₂ : ℝ} {ℱ 𝒢 : Set (α → ℝ)}
    (hsub : ℱ ⊆ 𝒢) (hε : ε₁ ≤ ε₂) : bracketingNumber P ε₂ ℱ ≤ bracketingNumber P ε₁ 𝒢 := by
  rcases eq_top_or_lt_top (bracketingNumber P ε₁ 𝒢) with htop | hlt
  · simp [htop]
  · obtain ⟨B, hB, hcard⟩ := exists_isBracketingCover_card_eq hlt
    exact hcard ▸ bracketingNumber_le_card ((hB.mono_set hsub).mono_eps hε)

/-- Monotonicity of `bracketingNumber` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem bracketingNumber_mono_set {P : Measure α} (ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    bracketingNumber P ε ℱ ≤ bracketingNumber P ε 𝒢 :=
  bracketingNumber_anti_eps_mono_set hsub le_rfl

/-- Antitonicity of `bracketingNumber` under $\varepsilon_1 \le \varepsilon_2$. -/
theorem bracketingNumber_anti_eps {P : Measure α} {ε₁ ε₂ : ℝ} (ℱ : Set (α → ℝ)) (hε : ε₁ ≤ ε₂) :
    bracketingNumber P ε₂ ℱ ≤ bracketingNumber P ε₁ ℱ :=
  bracketingNumber_anti_eps_mono_set Subset.rfl hε

/-- Subadditivity of `bracketingNumber` over binary unions $\mathcal{F} \cup \mathcal{G}$. -/
theorem bracketingNumber_union_le (P : Measure α) (ε : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    bracketingNumber P ε (ℱ ∪ 𝒢) ≤ bracketingNumber P ε ℱ + bracketingNumber P ε 𝒢 := by
  classical
  rcases eq_top_or_lt_top (bracketingNumber P ε ℱ) with h₁ | h₁
  · simp [h₁]
  rcases eq_top_or_lt_top (bracketingNumber P ε 𝒢) with h₂ | h₂
  · simp [h₂]
  obtain ⟨B₁, hB₁, hcard₁⟩ := exists_isBracketingCover_card_eq h₁
  obtain ⟨B₂, hB₂, hcard₂⟩ := exists_isBracketingCover_card_eq h₂
  exact (bracketingNumber_le_card (hB₁.union hB₂)).trans
    ((Nat.cast_le.mpr (Finset.card_union_le B₁ B₂)).trans_eq (by push_cast; rw [hcard₁, hcard₂]))

/-- Uniform ball comparison on probability spaces (cover form): `uniformBallBrackets δ G` is a
finite $L^1(P)$ $(2 \delta)$-bracketing cover of $\mathcal{F}$ ($\delta \ge 0$). -/
theorem isBracketingCover_uniformBallBrackets (P : Measure α) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0 ≤ δ) {ℱ : Set (α → ℝ)} {G : Finset (α → ℝ)} (hG : ∀ g ∈ G, Integrable g P)
    (hnet : ∀ f ∈ ℱ, ∃ g ∈ G, ∀ a, |f a - g a| ≤ δ) :
    IsBracketingCover P (2 * δ) ℱ (uniformBallBrackets δ G) := by
  refine ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨g, hgG, rfl⟩ := mem_uniformBallBrackets_iff.mp hp
    have hg := hG g hgG
    refine ⟨hg.sub (integrable_const δ), hg.add (integrable_const δ), fun _ ↦ by linarith, ?_⟩
    have hdiff : (fun a : α ↦ (g a + δ) - (g a - δ)) = fun _ ↦ 2 * δ := by ext; ring
    rw [hdiff, integral_const, probReal_univ, one_smul]
  · obtain ⟨g, hgG, hfg⟩ := hnet f hf
    refine ⟨(fun a ↦ g a - δ, fun a ↦ g a + δ), mem_uniformBallBrackets_iff.mpr ⟨g, hgG, rfl⟩,
      fun a ↦ ?_⟩
    have ha := abs_sub_le_iff.mp (hfg a); exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- Uniform ball comparison on probability spaces (`bracketingNumber` form):
$N_{[\,]}(2 \delta, \mathcal{F}, L^1(P)) \le |G|$. -/
theorem bracketingNumber_two_mul_le_card_of_uniformBall (P : Measure α) [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 ≤ δ) {ℱ : Set (α → ℝ)} {G : Finset (α → ℝ)} (hG : ∀ g ∈ G, Integrable g P)
    (hnet : ∀ f ∈ ℱ, ∃ g ∈ G, ∀ a, |f a - g a| ≤ δ) :
    bracketingNumber P (2 * δ) ℱ ≤ G.card :=
  (bracketingNumber_le_card (isBracketingCover_uniformBallBrackets P hδ hG hnet)).trans_eq (by simp)

section LipschitzParametric
variable {Θ : Type*} [PseudoMetricSpace Θ]
/-- Automatic $L^1(P)$ propagation for Lipschitz families from a single $\theta_0 \in \Theta$. -/
theorem integrable_of_lipschitz_dist {P : Measure α} {F : α → ℝ} (hF : Integrable F P)
    {f : Θ → α → ℝ} (hmeas : ∀ θ, AEMeasurable (f θ) P)
    (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ') {θ₀ : Θ}
    (hθ₀ : Integrable (f θ₀) P) (θ : Θ) : Integrable (f θ) P := by
  refine (hθ₀.abs.add (hF.abs.mul_const (dist θ θ₀))).mono' (hmeas θ).aestronglyMeasurable
    (ae_of_all P fun a ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h1 : |f θ a| ≤ |f θ₀ a| + |f θ a - f θ₀ a| := by
    linarith [abs_sub_abs_le_abs_sub (f θ a) (f θ₀ a)]
  have h2 : F a * dist θ θ₀ ≤ |F a| * dist θ θ₀ :=
    mul_le_mul_of_nonneg_right (le_abs_self (F a)) dist_nonneg
  exact h1.trans (add_le_add_right ((hlip θ θ₀ a).trans h2) _)

private lemma isBracketingCover_image_lipschitzBrackets_aux [DecidableEq ((α → ℝ) × (α → ℝ))]
    {P : Measure α} {F : α → ℝ} (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    {f : Θ → α → ℝ} {S : Set Θ} {δ : ℝ≥0} {J : Finset Θ} (hf_int : ∀ θ ∈ J, Integrable (f θ) P)
    (hlip : ∀ θ ∈ S, ∀ θ' ∈ J, ∀ a, |f θ a - f θ' a| ≤ F a * dist θ θ')
    (hcov : Metric.IsCover δ S (J : Set Θ)) :
    IsBracketingCover P (2 * (δ : ℝ) * ∫ a, F a ∂P) (f '' S) (lipschitzBrackets f F δ J) := by
  have hδ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨θ, hθJ, rfl⟩ := mem_lipschitzBrackets_iff.mp hp
    have hθ := hf_int θ hθJ; have hδF : Integrable ((δ : ℝ) • F) P := hF_int.smul (δ : ℝ)
    refine ⟨hθ.sub hδF, hθ.add hδF, fun a ↦ by dsimp; linarith [mul_nonneg hδ (hF_nonneg a)], ?_⟩
    have hdiff : (fun a ↦ (f θ + (δ : ℝ) • F) a - (f θ - (δ : ℝ) • F) a) =
        fun a ↦ (2 * (δ : ℝ)) * F a := by ext a; dsimp; ring
    rw [hdiff, integral_const_mul]
  · rintro _ ⟨θ, hθS, rfl⟩
    have hmem := hcov.subset_iUnion_closedBall hθS
    simp only [mem_iUnion, Finset.mem_coe, Metric.mem_closedBall] at hmem
    obtain ⟨θ', hθ'J, hdist⟩ := hmem
    refine ⟨(f θ' - (δ : ℝ) • F, f θ' + (δ : ℝ) • F),
      mem_lipschitzBrackets_iff.mpr ⟨θ', hθ'J, rfl⟩, fun a ↦ ?_⟩
    have hbound : |f θ a - f θ' a| ≤ (δ : ℝ) * F a := (hlip θ hθS θ' hθ'J a).trans
      ((mul_le_mul_of_nonneg_left hdist (hF_nonneg a)).trans_eq (mul_comm _ _))
    have ha := abs_sub_le_iff.mp hbound; dsimp; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- Lipschitz-in-parameter bracketing (subset cover form) over $S \subseteq \Theta$. -/
theorem isBracketingCover_image_lipschitzBrackets [DecidableEq ((α → ℝ) × (α → ℝ))]
    {P : Measure α} {F : α → ℝ} (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    {f : Θ → α → ℝ} (hf_int : ∀ θ, Integrable (f θ) P)
    (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ')
    {S : Set Θ} {δ : ℝ≥0} {J : Finset Θ} (hcov : Metric.IsCover δ S (J : Set Θ)) :
    IsBracketingCover P (2 * (δ : ℝ) * ∫ a, F a ∂P) (f '' S) (lipschitzBrackets f F δ J) :=
  isBracketingCover_image_lipschitzBrackets_aux hF_int hF_nonneg (fun θ _ ↦ hf_int θ)
    (fun θ _ θ' _ a ↦ hlip θ θ' a) hcov

/-- Lipschitz-in-parameter bracketing (full-range cover form) over $\Theta$. -/
theorem isBracketingCover_range_lipschitzBrackets [DecidableEq ((α → ℝ) × (α → ℝ))]
    {P : Measure α} {F : α → ℝ} (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    {f : Θ → α → ℝ} (hf_int : ∀ θ, Integrable (f θ) P)
    (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ')
    {δ : ℝ≥0} {J : Finset Θ} (hcov : Metric.IsCover δ (Set.univ : Set Θ) (J : Set Θ)) :
    IsBracketingCover P (2 * (δ : ℝ) * ∫ a, F a ∂P) (Set.range f) (lipschitzBrackets f F δ J) :=
  Set.image_univ (f := f) ▸
    isBracketingCover_image_lipschitzBrackets hF_int hF_nonneg hf_int hlip hcov

/-- Lipschitz-in-parameter bracketing bound (subset form):
$N_{[\,]}(2 \delta \int F\,\mathrm{d}P, f(S), L^1(P)) \le N_{\mathrm{ext}}(\delta, S)$. -/
theorem bracketingNumber_image_le_externalCoveringNumber_of_lipschitz {P : Measure α} {F : α → ℝ}
    (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a) {f : Θ → α → ℝ}
    (hf_int : ∀ θ, Integrable (f θ) P) (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ')
    (S : Set Θ) (δ : ℝ≥0) :
    bracketingNumber P (2 * (δ : ℝ) * ∫ a, F a ∂P) (f '' S) ≤
      Metric.externalCoveringNumber δ S := by
  classical
  rw [Metric.externalCoveringNumber]; refine le_iInf₂ fun C hC ↦ ?_
  by_cases hfin : C.Finite
  · let J : Finset Θ := hfin.toFinset
    exact ((bracketingNumber_le_card (isBracketingCover_image_lipschitzBrackets hF_int hF_nonneg
      hf_int hlip (by simpa [J] using hC))).trans (mod_cast card_lipschitzBrackets_le f F δ J)
      ).trans_eq hfin.encard_eq_coe_toFinset_card.symm
  · rw [Set.Infinite.encard_eq hfin]; exact le_top

/-- Lipschitz-in-parameter bracketing bound (full-range form):
$N_{[\,]}(2 \delta \int F\,\mathrm{d}P, \mathrm{range}\,f, L^1(P)) \le
N_{\mathrm{ext}}(\delta, \Theta)$. -/
theorem bracketingNumber_range_le_externalCoveringNumber_of_lipschitz {P : Measure α} {F : α → ℝ}
    (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a) {f : Θ → α → ℝ}
    (hf_int : ∀ θ, Integrable (f θ) P) (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ')
    (δ : ℝ≥0) :
    bracketingNumber P (2 * (δ : ℝ) * ∫ a, F a ∂P) (Set.range f) ≤
      Metric.externalCoveringNumber δ (Set.univ : Set Θ) :=
  Set.image_univ (f := f) ▸ bracketingNumber_image_le_externalCoveringNumber_of_lipschitz hF_int
    hF_nonneg hf_int hlip Set.univ δ

private lemma exists_lipschitzBrackets_image_of_totallyBounded [DecidableEq ((α → ℝ) × (α → ℝ))]
    {P : Measure α} {F : α → ℝ} (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    {S : Set Θ} (hS : TotallyBounded S) {f : Θ → α → ℝ} (hf_int : ∀ θ ∈ S, Integrable (f θ) P)
    (hlip : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ a, |f θ a - f θ' a| ≤ F a * dist θ θ') {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ≥0) (J : Finset Θ),
      (J : Set Θ) ⊆ S ∧ IsBracketingCover P ε (f '' S) (lipschitzBrackets f F δ J) := by
  have hI_nonneg : 0 ≤ ∫ a, F a ∂P := integral_nonneg hF_nonneg
  rcases hI_nonneg.eq_or_lt with hI0 | hI_pos
  · obtain ⟨N, hNS, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded one_ne_zero hS
    let J : Finset Θ := hN_fin.toFinset
    have hJS : (J : Set Θ) ⊆ S := by simpa [J] using hNS
    exact ⟨1, J, hJS, (isBracketingCover_image_lipschitzBrackets_aux hF_int hF_nonneg
      (fun θ hθ ↦ hf_int θ (hJS hθ)) (fun θ hθ θ' hθ' ↦ hlip θ hθ θ' (hJS hθ'))
      (by simpa [J] using hN_cov)).mono_eps (by rw [← hI0]; linarith)⟩
  · let r : ℝ := ε / (2 * ∫ a, F a ∂P)
    have hr_pos : 0 < r := div_pos hε (by positivity)
    let δ : ℝ≥0 := r.toNNReal
    have hδ_coe : (δ : ℝ) = r := Real.coe_toNNReal r hr_pos.le
    have hδ_ne : δ ≠ 0 := fun h0 ↦ hr_pos.ne' (by simpa [h0] using hδ_coe.symm)
    obtain ⟨N, hNS, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hδ_ne hS
    let J : Finset Θ := hN_fin.toFinset
    have hJS : (J : Set Θ) ⊆ S := by simpa [J] using hNS
    have hscale : 2 * (δ : ℝ) * ∫ a, F a ∂P = ε := by
      rw [hδ_coe]; dsimp [r]; field_simp [hI_pos.ne']
    exact ⟨δ, J, hJS, hscale ▸ isBracketingCover_image_lipschitzBrackets_aux hF_int hF_nonneg
      (fun θ hθ ↦ hf_int θ (hJS hθ)) (fun θ hθ θ' hθ' ↦ hlip θ hθ θ' (hJS hθ'))
      (by simpa [J] using hN_cov)⟩

/-- Over totally bounded $S \subseteq \Theta$ with measurable $F$ and $f_\theta$ ($\theta \in S$),
$f(S)$ admits a finite $L^1(P)$ $\varepsilon$-bracketing cover with measurable endpoints. -/
theorem exists_measurable_isBracketingCover_image_of_lipschitz {P : Measure α} {F : α → ℝ}
    (hF_meas : Measurable F) (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    {S : Set Θ} (hS : TotallyBounded S) {f : Θ → α → ℝ}
    (hf_meas : ∀ θ ∈ S, Measurable (f θ)) (hf_int : ∀ θ ∈ S, Integrable (f θ) P)
    (hlip : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ a, |f θ a - f θ' a| ≤ F a * dist θ θ') {ε : ℝ} (hε : 0 < ε) :
    ∃ B, IsBracketingCover P ε (f '' S) B ∧ ∀ p ∈ B, Measurable p.1 ∧ Measurable p.2 := by
  classical
  obtain ⟨δ, J, hJS, hcov⟩ :=
    exists_lipschitzBrackets_image_of_totallyBounded hF_int hF_nonneg hS hf_int hlip hε
  refine ⟨lipschitzBrackets f F δ J, hcov, fun p hp ↦ ?_⟩
  obtain ⟨θ, hθJ, rfl⟩ := mem_lipschitzBrackets_iff.mp hp
  have hm := hf_meas θ (hJS hθJ)
  exact ⟨hm.sub (hF_meas.const_smul (δ : ℝ)), hm.add (hF_meas.const_smul (δ : ℝ))⟩

/-- Over totally bounded $\Theta$ with measurable $F$ and $f_\theta$, `Set.range f` admits a finite
$L^1(P)$ $\varepsilon$-bracketing cover with measurable endpoints for every $\varepsilon > 0$. -/
theorem exists_measurable_isBracketingCover_range_of_lipschitz {P : Measure α} {F : α → ℝ}
    (hF_meas : Measurable F) (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    (hΘ : TotallyBounded (Set.univ : Set Θ)) {f : Θ → α → ℝ}
    (hf_meas : ∀ θ, Measurable (f θ)) (hf_int : ∀ θ, Integrable (f θ) P)
    (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ') {ε : ℝ} (hε : 0 < ε) :
    ∃ B, IsBracketingCover P ε (Set.range f) B ∧ ∀ p ∈ B, Measurable p.1 ∧ Measurable p.2 :=
  Set.image_univ (f := f) ▸ exists_measurable_isBracketingCover_image_of_lipschitz hF_meas hF_int
    hF_nonneg hΘ (fun θ _ ↦ hf_meas θ) (fun θ _ ↦ hf_int θ) (fun θ _ θ' _ ↦ hlip θ θ') hε

/-- For totally bounded $S$, $N_{[\,]}(\varepsilon, f(S), L^1(P)) < \top$ ($\varepsilon > 0$). -/
theorem bracketingNumber_image_lt_top_of_lipschitz {P : Measure α} {F : α → ℝ}
    (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a) {S : Set Θ} (hS : TotallyBounded S)
    {f : Θ → α → ℝ} (hf_int : ∀ θ ∈ S, Integrable (f θ) P)
    (hlip : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ a, |f θ a - f θ' a| ≤ F a * dist θ θ') {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε (f '' S) < ⊤ := by
  classical
  obtain ⟨_, _, _, hcov⟩ :=
    exists_lipschitzBrackets_image_of_totallyBounded hF_int hF_nonneg hS hf_int hlip hε
  exact bracketingNumber_lt_top_iff.mpr ⟨_, hcov⟩

/-- For totally bounded $\Theta$, $N_{[\,]}(\varepsilon, \mathrm{range}\,f, L^1(P)) < \top$. -/
theorem bracketingNumber_range_lt_top_of_lipschitz {P : Measure α} {F : α → ℝ}
    (hF_int : Integrable F P) (hF_nonneg : ∀ a, 0 ≤ F a)
    (hΘ : TotallyBounded (Set.univ : Set Θ)) {f : Θ → α → ℝ} (hf_int : ∀ θ, Integrable (f θ) P)
    (hlip : ∀ θ θ' a, |f θ a - f θ' a| ≤ F a * dist θ θ') {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε (Set.range f) < ⊤ :=
  Set.image_univ (f := f) ▸ bracketingNumber_image_lt_top_of_lipschitz hF_int hF_nonneg hΘ
    (fun θ _ ↦ hf_int θ) (fun θ _ θ' _ ↦ hlip θ θ') hε
end LipschitzParametric
end BracketingCalculus

/-! ### Blum–DeHardt Bracketing Glivenko–Cantelli Theorem and Atomless Counterexample -/

section BlumDeHardt
/-- Single-observable Etemadi strong law for `empiricalExpectation` without Borel measurability of
$g \in L^1(P)$ along pairwise independent measurable maps with common law $P$. -/
theorem ae_tendsto_empiricalExpectation_sub_integral_zero {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure α} {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) {g : α → ℝ} (hg : Integrable g P) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) g - ∫ a, g a ∂P)
      atTop (𝓝 0) := by
  let g₀ : α → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.measurable_mk
  have hg₀_ae : g =ᵐ[P] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ P := hg.congr hg₀_ae
  let Z : ℕ → Ω → ℝ := fun k ↦ g₀ ∘ X k
  have hZ0_int : Integrable (Z 0) μ :=
    (integrable_map_measure ((hmap 0).symm ▸ hg₀_int.aestronglyMeasurable) (hX 0).aemeasurable).mp
      ((hmap 0).symm ▸ hg₀_int)
  have hZ_indep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j :=
    fun i j hij ↦ (hindep hij).comp hg₀_meas hg₀_meas
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i ↦
    { aemeasurable_fst := (hg₀_meas.comp (hX i)).aemeasurable
      aemeasurable_snd := (hg₀_meas.comp (hX 0)).aemeasurable
      map_eq := by
        dsimp [Z]
        rw [← Measure.map_map hg₀_meas (hX i), ← Measure.map_map hg₀_meas (hX 0), hmap i, hmap 0] }
  have hZ0_mean : ∫ ω, Z 0 ω ∂μ = ∫ a, g a ∂P := by
    dsimp [Z]
    rw [← integral_map (hX 0).aemeasurable ((hmap 0).symm ▸ hg₀_int.aestronglyMeasurable), hmap 0,
      integral_congr_ae hg₀_ae.symm]
  have hsl := strong_law_ae_real Z hZ0_int hZ_indep hZ_ident
  have heq_coord : ∀ k : ℕ, ∀ᵐ ω ∂μ, g (X k ω) = g₀ (X k ω) := fun k ↦ by
    obtain ⟨t, ht_sub, ht_meas, ht_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hg₀_ae)
    have hpre_null : μ (X k ⁻¹' t) = 0 := by
      rw [← Measure.map_apply (hX k) ht_meas, hmap k]; exact ht_null
    exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ ht_sub hω) hpre_null)
  filter_upwards [hsl, ae_all_iff.mpr heq_coord] with ω hω_sl hω_eq
  have hsucc : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), Z i ω) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ a, g a ∂P)) := hZ0_mean ▸ hω_sl.comp (tendsto_add_atTop_nat 1)
  have hsub := hsucc.sub_const (∫ a, g a ∂P); rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  rw [empiricalExpectation_def, Fintype.card_fin, div_eq_inv_mul,
    Fin.sum_univ_eq_sum_range (fun i ↦ g (X i ω))]
  exact congrArg (fun s ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * s - ∫ a, g a ∂P)
    (Finset.sum_congr rfl fun i _ ↦ (hω_eq i).symm)

/-- **Blum–DeHardt Bracketing Glivenko–Cantelli Theorem** (`Integrable` form) along pairwise
independent sequences with common pushforward law $P$. -/
theorem isGlivenkoCantelliAlong_of_integrable_of_bracketingNumber_lt_top {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure α} {ℱ : Set (α → ℝ)}
    (hint : ∀ f ∈ ℱ, Integrable f P) (hbr : ∀ ε > 0, bracketingNumber P ε ℱ < ⊤)
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ℱ μ X := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · exact isGlivenkoCantelliAlong_empty P μ X
  · let scale : ℕ → ℝ := fun m ↦ (2 * ((m : ℝ) + 1))⁻¹
    have hscale_pos : ∀ m : ℕ, 0 < scale m := fun m ↦ by dsimp [scale]; positivity
    have hex_cov : ∀ m : ℕ, ∃ B, IsBracketingCover P (scale m) ℱ B :=
      fun m ↦ bracketingNumber_lt_top_iff.mp (hbr (scale m) (hscale_pos m))
    let B : ℕ → Finset ((α → ℝ) × (α → ℝ)) := fun m ↦ Classical.choose (hex_cov m)
    have hB_cov : ∀ m : ℕ, IsBracketingCover P (scale m) ℱ (B m) :=
      fun m ↦ Classical.choose_spec (hex_cov m)
    have hB_ne : ∀ m : ℕ, (B m).Nonempty := fun m ↦ (hB_cov m).nonempty_of_nonempty hℱ
    have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ p ∈ B m,
        Tendsto (fun n : ℕ ↦
          empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) p.2 - ∫ a, p.2 a ∂P) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦
          empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) p.1 - ∫ a, p.1 a ∂P) atTop (𝓝 0) :=
      fun m ↦ (ae_ball_iff (B m).countable_toSet).mpr fun p hp ↦
        (ae_tendsto_empiricalExpectation_sub_integral_zero hX hmap hindep
          ((hB_cov m).1 p hp).integrable_right).and
        (ae_tendsto_empiricalExpectation_sub_integral_zero hX hmap hindep
          ((hB_cov m).1 p hp).integrable_left)
    rw [isGlivenkoCantelliAlong_iff]
    filter_upwards [ae_all_iff.mpr hae_m] with ω hω
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦
        hc.trans_le (empiricalSupDiscrepancy_nonneg _ _ _), fun η hη ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt η⁻¹
    have hinv_lt : ((m : ℝ) + 1)⁻¹ < η :=
      (inv_lt_comm₀ hη (by positivity)).mp (hm.trans (by linarith))
    have hscale_lt : scale m < η / 2 := by dsimp [scale]; rw [mul_inv]; linarith
    have hη2 : |(0 : ℝ)| < η / 2 := by simpa using half_pos hη
    have hev_p : ∀ p ∈ B m, ∀ᶠ n : ℕ in atTop,
        max |empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) p.2 - ∫ a, p.2 a ∂P|
            |empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) p.1 - ∫ a, p.1 a ∂P| < η / 2 :=
      fun p hp ↦ by
        filter_upwards [(tendsto_order.mp (hω m p hp).1.abs).2 (η / 2) hη2,
          (tendsto_order.mp (hω m p hp).2.abs).2 (η / 2) hη2] with _ hn2 hn1 using max_lt hn2 hn1
    filter_upwards [(Filter.eventually_all_finset (B m)).mpr hev_p] with n hn
    have hmax : bracketEnvelopeMax P (B m) (hB_ne m) (fun k : Fin (n + 1) ↦ X k ω) < η / 2 :=
      (Finset.sup'_lt_iff (hB_ne m)).mpr hn
    linarith [empiricalSupDiscrepancy_le_add_bracketEnvelopeMax_of_integrable (hB_ne m)
      (hB_cov m) hint (fun k : Fin (n + 1) ↦ X k ω)]

/-- **Blum–DeHardt Bracketing Glivenko–Cantelli Theorem**: if every $f \in \mathcal{F}$ is
$P$-almost everywhere measurable and $N_{[\,]}(\varepsilon, \mathcal{F}, L^1(P)) < \top$ for all
$\varepsilon > 0$, then $\mathcal{F}$ is Glivenko–Cantelli along every pairwise independent sequence
of measurable maps $X_n : \Omega \to \alpha$ with common pushforward law $P$. -/
theorem isGlivenkoCantelliAlong_of_bracketingNumber_lt_top {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure α} {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f P) (hbr : ∀ ε > 0, bracketingNumber P ε ℱ < ⊤)
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ℱ μ X :=
  let ⟨_, hB₁⟩ := bracketingNumber_lt_top_iff.mp (hbr 1 zero_lt_one)
  isGlivenkoCantelliAlong_of_integrable_of_bracketingNumber_lt_top
    (fun _ hf ↦ integrable_of_isBracketingCover hB₁ hmeas hf) hbr hX hmap hindep

/-- Product-space Blum–DeHardt Glivenko–Cantelli theorem on $P^{\otimes \mathbb{N}}$. -/
theorem isGlivenkoCantelli_of_bracketingNumber_lt_top {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f P) (hbr : ∀ ε > 0, bracketingNumber P ε ℱ < ⊤) :
    IsGlivenkoCantelli P ℱ :=
  isGlivenkoCantelliAlong_of_bracketingNumber_lt_top hmeas hbr (fun n ↦ measurable_pi_apply n)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
    (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij)

/-- Measurable-endpoint Blum–DeHardt Glivenko–Cantelli corollary along pairwise independent maps. -/
theorem isGlivenkoCantelliAlong_of_forall_exists_measurable_isBracketingCover {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure α} {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f P)
    (hbr : ∀ ε > 0, ∃ B, IsBracketingCover P ε ℱ B ∧ ∀ p ∈ B, Measurable p.1 ∧ Measurable p.2)
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ℱ μ X :=
  isGlivenkoCantelliAlong_of_bracketingNumber_lt_top hmeas
    (fun ε hε ↦ let ⟨B, hB, _⟩ := hbr ε hε; bracketingNumber_lt_top_iff.mpr ⟨B, hB⟩) hX hmap hindep

/-- Measurable-endpoint Blum–DeHardt Glivenko–Cantelli corollary on $P^{\otimes \mathbb{N}}$. -/
theorem isGlivenkoCantelli_of_forall_exists_measurable_isBracketingCover {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f P)
    (hbr : ∀ ε > 0, ∃ B, IsBracketingCover P ε ℱ B ∧ ∀ p ∈ B, Measurable p.1 ∧ Measurable p.2) :
    IsGlivenkoCantelli P ℱ :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P hmeas
    fun ε hε ↦ let ⟨B, hB, _⟩ := hbr ε hε; bracketingNumber_lt_top_iff.mpr ⟨B, hB⟩

/-! ### Atomless Failure vs Atomic Validity for Finite-Subset Indicators -/

/-- The class $\mathcal{F}_{\mathrm{fin}}(\alpha) := \{\mathbf{1}_F : F \subseteq \alpha
\text{ is finite}\}$ of finite-subset indicator functions on $\alpha$. -/
def finiteIndicatorClass (α : Type*) : Set (α → ℝ) :=
  {f | ∃ F : Finset α, f = (F : Set α).indicator 1}

/-- Definitional expansion of `finiteIndicatorClass`. -/
lemma finiteIndicatorClass_def (α : Type*) :
    finiteIndicatorClass α = {f | ∃ F : Finset α, f = (F : Set α).indicator 1} := rfl

/-- Membership characterization for `finiteIndicatorClass`. -/
@[simp, grind =] theorem mem_finiteIndicatorClass_iff {α : Type*} {f : α → ℝ} :
    f ∈ finiteIndicatorClass α ↔ ∃ F : Finset α, f = (F : Set α).indicator 1 := Iff.rfl

/-- Every finite-set indicator $\mathbf{1}_F$ belongs to `finiteIndicatorClass α`. -/
theorem indicator_mem_finiteIndicatorClass {α : Type*} (F : Finset α) :
    (F : Set α).indicator (1 : α → ℝ) ∈ finiteIndicatorClass α := ⟨F, rfl⟩

/-- `finiteIndicatorClass α` is nonempty (containing $0 = \mathbf{1}_\emptyset$). -/
theorem finiteIndicatorClass_nonempty (α : Type*) : (finiteIndicatorClass α).Nonempty :=
  ⟨0, ∅, by ext; simp⟩

/-- When singletons are measurable, every member of `finiteIndicatorClass α` is measurable. -/
theorem measurable_of_mem_finiteIndicatorClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : α → ℝ} (hf : f ∈ finiteIndicatorClass α) : Measurable f := by
  rcases hf with ⟨F, rfl⟩; exact measurable_one.indicator F.measurableSet

/-- Every member of `finiteIndicatorClass α` takes values in $[0, 1]$ everywhere on $\alpha$. -/
theorem mem_Icc_of_mem_finiteIndicatorClass {α : Type*} {f : α → ℝ}
    (hf : f ∈ finiteIndicatorClass α) (a : α) : 0 ≤ f a ∧ f a ≤ 1 := by
  rcases hf with ⟨F, rfl⟩; by_cases ha : a ∈ F <;> simp [ha]

/-- Under atomless $P$ (`[NullSingletonClass P]`), every $f \in \mathcal{F}_{\mathrm{fin}}$
has integral $0$. -/
theorem integral_eq_zero_of_mem_finiteIndicatorClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [NullSingletonClass P]
    {f : α → ℝ} (hf : f ∈ finiteIndicatorClass α) : ∫ a, f a ∂P = 0 := by
  rcases hf with ⟨F, rfl⟩
  rw [integral_indicator_one F.measurableSet, Measure.real_def, F.measure_zero P,
    ENNReal.toReal_zero]

/-- On any space with measurable singletons and atomless measure $P$, the empirical supremum
discrepancy of `finiteIndicatorClass α` equals $1$ at every nonempty finite sample $x$. -/
theorem empiricalSupDiscrepancy_finiteIndicatorClass {α κ : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype κ] [Nonempty κ] (P : Measure α) [NullSingletonClass P]
    (x : κ → α) : empiricalSupDiscrepancy P (finiteIndicatorClass α) x = 1 := by
  classical
  have hdev : ∀ f ∈ finiteIndicatorClass α, |empiricalExpectation x f - ∫ a, f a ∂P| ≤ 1 :=
    fun f hf ↦ by
      rw [integral_eq_zero_of_mem_finiteIndicatorClass P hf, sub_zero]
      have h0 : 0 ≤ empiricalExpectation x f := by
        simpa using empiricalExpectation_mono (x := x) (f := 0) (g := f)
          fun i ↦ (mem_Icc_of_mem_finiteIndicatorClass hf (x i)).1
      have h1 : empiricalExpectation x f ≤ 1 := by
        simpa using empiricalExpectation_mono (x := x) (f := f) (g := fun _ ↦ (1 : ℝ))
          fun i ↦ (mem_Icc_of_mem_finiteIndicatorClass hf (x i)).2
      exact (abs_of_nonneg h0).trans_le h1
  have hbdd : BddAbove
      ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' finiteIndicatorClass α) :=
    ⟨1, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hdev f hf⟩
  refine le_antisymm ((empiricalSupDiscrepancy_le_iff zero_le_one hbdd).mpr hdev) ?_
  let F : Finset α := Finset.univ.image x
  have hF_mem : (F : Set α).indicator (1 : α → ℝ) ∈ finiteIndicatorClass α :=
    indicator_mem_finiteIndicatorClass F
  have hemp_eq : empiricalExpectation x ((F : Set α).indicator (1 : α → ℝ)) =
      empiricalExpectation x (fun _ ↦ (1 : ℝ)) :=
    le_antisymm (empiricalExpectation_mono fun i ↦ by by_cases h : x i ∈ F <;> simp [h])
      (empiricalExpectation_mono fun i ↦ by
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem x (Finset.mem_univ i)))]
        exact le_rfl)
  have hval : |empiricalExpectation x ((F : Set α).indicator (1 : α → ℝ)) -
      ∫ a, (F : Set α).indicator (1 : α → ℝ) a ∂P| = 1 := by
    rw [integral_eq_zero_of_mem_finiteIndicatorClass P hF_mem, sub_zero, hemp_eq,
      empiricalExpectation_const, abs_one]
  exact hval ▸ abs_sub_le_empiricalSupDiscrepancy hbdd hF_mem

/-- Along every trajectory $x : \mathbb{N} \to \alpha$ and prefix length $n \in \mathbb{N}$,
$\|\hat{P}_{x, n} - P\|_{\mathcal{F}_{\mathrm{fin}}(\alpha)} = 1$ whenever $P$ is atomless. -/
theorem empiricalSupDiscrepancy_prefix_finiteIndicatorClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [NullSingletonClass P] (x : ℕ → α) (n : ℕ) :
    empiricalSupDiscrepancy P (finiteIndicatorClass α) (fun k : Fin (n + 1) ↦ x k) = 1 :=
  empiricalSupDiscrepancy_finiteIndicatorClass P (fun k : Fin (n + 1) ↦ x k)

/-- Under any atomless probability law $P$, `finiteIndicatorClass α` fails Glivenko–Cantelli. -/
theorem not_isGlivenkoCantelli_finiteIndicatorClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P] :
    ¬ IsGlivenkoCantelli P (finiteIndicatorClass α) := by
  intro hgc
  obtain ⟨ω, hω⟩ := (isGlivenkoCantelli_iff.mp hgc).exists
  simp_rw [empiricalSupDiscrepancy_prefix_finiteIndicatorClass P ω] at hω
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hω)

/-- Under atomless $P$, `finiteIndicatorClass α` admits no finite $\varepsilon$-cover
($\varepsilon < 1$). -/
theorem not_isBracketingCover_finiteIndicatorClass {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P]
    {ε : ℝ} (hε : ε < 1) (B : Finset ((α → ℝ) × (α → ℝ))) :
    ¬ IsBracketingCover P ε (finiteIndicatorClass α) B := by
  classical
  rintro ⟨hB_br, hB_cov⟩
  let B' : Finset ((α → ℝ) × (α → ℝ)) :=
    B.filter fun p ↦ ∃ F : Finset α, (F : Set α).indicator 1 ∈ functionBracket p.1 p.2
  have hex_lt : ∀ p ∈ B', ∃ z : α, p.2 z < 1 := fun p hp ↦ by
    obtain ⟨hpB, F, hF⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpl_int, hpu_int, _, hp_gap⟩ := hB_br p hpB
    have hpl_le : p.1 ≤ᵐ[P] 0 := ae_iff.mpr <| measure_mono_null
      (fun z hz ↦ by
        by_contra hzF; have hle := (hF z).1; rw [Set.indicator_of_notMem hzF] at hle; exact hz hle)
      (F.measure_zero P)
    have hint_l : ∫ z, p.1 z ∂P ≤ 0 := by
      simpa using integral_mono_ae hpl_int (integrable_zero _ _ _) hpl_le
    by_contra! hall
    have hone_le : (1 : ℝ) ≤ ∫ z, p.2 z ∂P := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hpu_int hall
    linarith [integral_sub hpu_int hpl_int]
  let F_star : Finset α := B'.attach.image fun p ↦ Classical.choose (hex_lt p.val p.property)
  obtain ⟨p, hpB, hp_cov⟩ := hB_cov _ (indicator_mem_finiteIndicatorClass F_star)
  have hpB' : p ∈ B' := Finset.mem_filter.mpr ⟨hpB, F_star, hp_cov⟩
  let z_p : α := Classical.choose (hex_lt p hpB')
  have hzp_mem : z_p ∈ F_star := Finset.mem_image.mpr ⟨⟨p, hpB'⟩, Finset.mem_attach _ _, rfl⟩
  have hone_le_u : 1 ≤ p.2 z_p := by simpa [Finset.mem_coe.mpr hzp_mem] using (hp_cov z_p).2
  linarith [Classical.choose_spec (hex_lt p hpB')]

/-- Under atomless $P$, `bracketingNumber P ε (finiteIndicatorClass α) = ⊤` ($\varepsilon < 1$). -/
theorem bracketingNumber_finiteIndicatorClass_eq_top {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P] {ε : ℝ} (hε : ε < 1) :
    bracketingNumber P ε (finiteIndicatorClass α) = ⊤ :=
  bracketingNumber_eq_top_iff.mpr (not_isBracketingCover_finiteIndicatorClass P hε)

/-- Specialization of `bracketingNumber_finiteIndicatorClass_eq_top` to $\varepsilon \in [0, 1)$. -/
theorem bracketingNumber_finiteIndicatorClass_eq_top_of_mem_Ico {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P] {ε : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) : bracketingNumber P ε (finiteIndicatorClass α) = ⊤ :=
  bracketingNumber_finiteIndicatorClass_eq_top P hε.2

/-- Sharpness of `NullSingletonClass`: `bracketingNumber (Measure.dirac a₀) 0` is at most $2$. -/
theorem bracketingNumber_finiteIndicatorClass_dirac_le_two {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a₀ : α) :
    bracketingNumber (Measure.dirac a₀) 0 (finiteIndicatorClass α) ≤ 2 := by
  classical
  let u₀ : α → ℝ := ({a₀}ᶜ : Set α).indicator 1
  let l₁ : α → ℝ := ({a₀} : Set α).indicator 1
  let B : Finset ((α → ℝ) × (α → ℝ)) := {(0, u₀), (l₁, 1)}
  have hu₀_meas : Measurable u₀ := measurable_one.indicator (MeasurableSet.singleton a₀).compl
  have hl₁_meas : Measurable l₁ := measurable_one.indicator (MeasurableSet.singleton a₀)
  have hcov : IsBracketingCover (Measure.dirac a₀) 0 (finiteIndicatorClass α) B := by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rcases (by simpa [B] using hp : p = (0, u₀) ∨ p = (l₁, 1)) with rfl | rfl
      · refine ⟨integrable_zero _ _ _, (integrable_const 1).mono' hu₀_meas.aestronglyMeasurable
          (ae_of_all _ fun a ↦ by by_cases ha : a = a₀ <;> simp [u₀, ha]),
          fun a ↦ by by_cases ha : a = a₀ <;> simp [u₀, ha], ?_⟩
        rw [integral_dirac]; simp [u₀]
      · refine ⟨(integrable_const 1).mono' hl₁_meas.aestronglyMeasurable
          (ae_of_all _ fun a ↦ by by_cases ha : a = a₀ <;> simp [l₁, ha]),
          integrable_const 1, fun a ↦ by by_cases ha : a = a₀ <;> simp [l₁, ha], ?_⟩
        rw [integral_dirac]; simp [l₁]
    · rintro _ ⟨F, rfl⟩
      by_cases ha₀ : a₀ ∈ F
      · refine ⟨(l₁, 1), by simp [B], fun a ↦ ?_⟩
        by_cases ha : a = a₀ <;> by_cases haF : a ∈ F <;> simp_all [l₁]
      · refine ⟨(0, u₀), by simp [B], fun a ↦ ?_⟩
        by_cases ha : a = a₀ <;> by_cases haF : a ∈ F <;> simp_all [u₀]
  exact (bracketingNumber_le_card hcov).trans (mod_cast Finset.card_le_two)

/-- Under `Measure.dirac a₀`, `finiteIndicatorClass α` is Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_finiteIndicatorClass_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a₀ : α) :
    IsGlivenkoCantelli (Measure.dirac a₀) (finiteIndicatorClass α) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top (Measure.dirac a₀)
    (fun _ hf ↦ (measurable_of_mem_finiteIndicatorClass hf).aemeasurable) fun _ hε ↦
      ((bracketingNumber_anti_eps _ hε.le).trans
        (bracketingNumber_finiteIndicatorClass_dirac_le_two a₀)).trans_lt (ENat.natCast_lt_top 2)

/-- Concrete `[Nontrivial]` separation witness on `(ℝ, volume.restrict (Set.Icc 0 1))` exhibiting
both an uncountable Lipschitz parametric Glivenko–Cantelli class (`bracketingNumber < ⊤` for all
$\varepsilon > 0$) and `finiteIndicatorClass ℝ` (`¬ IsGlivenkoCantelli`, `bracketingNumber = ⊤`
for $\varepsilon < 1$, and prefix discrepancy identically $1$). -/
theorem exists_nontrivial_glivenkoCantelli_separation :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧ NullSingletonClass P ∧
      ∃ (ℱ_pos ℱ_neg : Set (ℝ → ℝ)),
        ℱ_pos.Nontrivial ∧ ℱ_neg.Nontrivial ∧ (∀ f ∈ ℱ_pos, Measurable f) ∧
        (∀ ε > 0, bracketingNumber P ε ℱ_pos < ⊤) ∧ IsGlivenkoCantelli P ℱ_pos ∧
        (∀ f ∈ ℱ_neg, Measurable f ∧ ∫ a, f a ∂P = 0) ∧
        (∀ (x : ℕ → ℝ) (n : ℕ),
          empiricalSupDiscrepancy P ℱ_neg (fun k : Fin (n + 1) ↦ x k) = 1) ∧
        ¬ IsGlivenkoCantelli P ℱ_neg ∧ ∀ ε < 1, bracketingNumber P ε ℱ_neg = ⊤ := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP_atom : NullSingletonClass P := inferInstance
  let clamp : ℝ → ℝ := fun a ↦ max 0 (min 1 a)
  have hclamp_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hclamp_nonneg : ∀ a, 0 ≤ clamp a := fun _ ↦ le_max_left 0 _
  have hclamp_int : Integrable clamp P :=
    (integrable_const (1 : ℝ)).mono' hclamp_meas.aestronglyMeasurable
      (ae_of_all P fun a ↦ (Real.norm_of_nonneg (hclamp_nonneg a)).trans_le
        (max_le zero_le_one (min_le_left 1 a)))
  let φ : ℝ → ℝ → ℝ := fun θ a ↦ θ * clamp a
  let ℱ_pos : Set (ℝ → ℝ) := φ '' Set.Icc (0 : ℝ) 1
  have hpos_meas : ∀ f ∈ ℱ_pos, Measurable f := by
    rintro _ ⟨θ, _, rfl⟩; exact measurable_const.mul hclamp_meas
  have hpos_br : ∀ ε > 0, bracketingNumber P ε ℱ_pos < ⊤ := fun _ hε ↦
    bracketingNumber_image_lt_top_of_lipschitz hclamp_int hclamp_nonneg
      isCompact_Icc.totallyBounded (fun θ _ ↦ hclamp_int.const_mul θ) (fun _ _ _ _ a ↦ by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hclamp_nonneg a), Real.dist_eq, mul_comm]) hε
  have hpos_nt : ℱ_pos.Nontrivial :=
    ⟨φ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, φ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun h ↦
      have h1 := congrFun h (1 : ℝ); by norm_num [φ, clamp] at h1⟩
  have hneg_nt : (finiteIndicatorClass ℝ).Nontrivial :=
    ⟨((∅ : Finset ℝ) : Set ℝ).indicator 1, indicator_mem_finiteIndicatorClass ∅,
      (({(0 : ℝ)} : Finset ℝ) : Set ℝ).indicator 1, indicator_mem_finiteIndicatorClass {0},
      fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩
  exact ⟨inferInstance, inferInstance, hP_atom, ℱ_pos, finiteIndicatorClass ℝ, hpos_nt, hneg_nt,
    hpos_meas, hpos_br,
    isGlivenkoCantelli_of_bracketingNumber_lt_top P
      (fun f hf ↦ (hpos_meas f hf).aemeasurable) hpos_br,
    fun f hf ↦ ⟨measurable_of_mem_finiteIndicatorClass hf,
      integral_eq_zero_of_mem_finiteIndicatorClass P hf⟩,
    empiricalSupDiscrepancy_prefix_finiteIndicatorClass P,
    not_isGlivenkoCantelli_finiteIndicatorClass P,
    fun _ hε ↦ bracketingNumber_finiteIndicatorClass_eq_top P hε⟩

/-- Concrete `[Nontrivial]` separation witness for `IsL1Bracket` and `IsBracketingCover` on
`(ℝ, volume.restrict (Set.Icc 0 1))`: at scale $\varepsilon = 1/2$, the pair `(0, 1/2)` is an
$L^1(P)$ bracket forming a valid singleton cover of `{0, 1/2}`, whereas `(0, 1)` fails
`IsL1Bracket` and `finiteIndicatorClass ℝ` admits no finite `(1/2)`-bracketing cover. -/
theorem exists_nontrivial_isL1Bracket_separation :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      IsL1Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) ∧
      ¬ IsL1Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) ∧
      (∃ B, IsBracketingCover P (1 / 2) {(fun _ : ℝ ↦ (0 : ℝ)), (fun _ : ℝ ↦ (1 / 2 : ℝ))} B) ∧
      (∀ B, ¬ IsBracketingCover P (1 / 2) (finiteIndicatorClass ℝ) B) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hbr_pos : IsL1Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) := by
    refine ⟨integrable_const 0, integrable_const (1 / 2), fun _ ↦ by norm_num, ?_⟩
    simp
  have hbr_neg : ¬ IsL1Bracket P (1 / 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    intro h
    have hle := h.integral_sub_le
    simp only [sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    norm_num at hle
  refine ⟨inferInstance, hP, hbr_pos, hbr_neg,
    ⟨{(fun _ ↦ (0 : ℝ), fun _ ↦ (1 / 2 : ℝ))}, fun p hp ↦ ?_, fun f hf ↦ ?_⟩,
    not_isBracketingCover_finiteIndicatorClass P (by norm_num)⟩
  · rcases Finset.mem_singleton.mp hp with rfl; exact hbr_pos
  · refine ⟨(fun _ ↦ (0 : ℝ), fun _ ↦ (1 / 2 : ℝ)), Finset.mem_singleton_self _, ?_⟩
    rcases hf with rfl | rfl <;> intro a <;> norm_num

/-- Concrete `[Nontrivial]` separation witness for `IsGlivenkoCantelliAlong` on the canonical
i.i.d. coordinate process over `(ℝ, volume.restrict (Set.Icc 0 1))`. -/
theorem exists_nontrivial_isGlivenkoCantelliAlong_separation :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      ∃ (ℱ_pos ℱ_neg : Set (ℝ → ℝ)),
        ℱ_pos.Nontrivial ∧ ℱ_neg.Nontrivial ∧
        IsGlivenkoCantelliAlong P ℱ_pos μ X ∧ ¬ IsGlivenkoCantelliAlong P ℱ_neg μ X := by
  obtain ⟨hnt, hP, _, ℱ_pos, ℱ_neg, hpos_nt, hneg_nt, _, _, hpos_gc, _, _, hneg_gc, _⟩ :=
    exists_nontrivial_glivenkoCantelli_separation
  exact ⟨hnt, hP, ℱ_pos, ℱ_neg, hpos_nt, hneg_nt, hpos_gc, hneg_gc⟩
end BlumDeHardt

end ProbabilityTheory
