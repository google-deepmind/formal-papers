module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Uniform Bracketing Entropy and Convergence Rates for Sieve Extremum Estimators

Uniform $L^\infty(\Omega)$ brackets and bracketing numbers, centered uniform bracketing numbers,
internal supremum-norm covering numbers, two-sided covering-bracketing equivalences, interval and
multi-component Lipschitz product covering bounds, Bernstein/Bennett empirical process tail bounds
under uniform bracketing entropy, and the Shen–Wong (1994, Theorem 1) convergence rate theorem for
sieve extremum and maximum likelihood estimators via dyadic shell peeling.

## Main declarations

- `IsUniformBracket`, `IsUniformBracketingCover`, `uniformBracketingNumber`,
  `IsCenteredUniformBracketingCover`, `centeredUniformBracketingNumber`, `IsInternalSupNet`,
  `internalSupCoveringNumber`: uniform brackets, centered covers, and internal supremum nets.
- `uniformBracketingNumber_image_sub`, `supCoveringNumber_le_internalSupCoveringNumber`,
  `internalSupCoveringNumber_le_supCoveringNumber_half`,
  `uniformBracketingNumber_le_centeredUniformBracketingNumber`,
  `centeredUniformBracketingNumber_le_uniformBracketingNumber_half`,
  `centeredUniformBracketingNumber_eq_internalSupCoveringNumber_half`,
  `uniformBracketingNumber_two_mul_le_supCoveringNumber`,
  `supCoveringNumber_half_le_uniformBracketingNumber`, `metric_coveringNumber_Icc_le`,
  `internalSupCoveringNumber_image2_le_of_lipschitz`,
  `uniformBracketingNumber_image2_le_of_lipschitz`,
  `internalSupCoveringNumber_image3_le_of_lipschitz`,
  `uniformBracketingNumber_image3_le_of_lipschitz`: bracketing equivalences and Lipschitz bounds.
- `measureReal_exists_mem_empiricalExpectation_sub_ge_le`,
  `measureReal_exists_mem_empiricalExpectation_sub_ge_le_pi`: Bernstein empirical process tail.
- `measureReal_dist_sieveMaximizer_ge_le`, `isBigOInProbability_sieveMaximizer`,
  `isBigOInProbability_sieveMaximizer_of_log_bracketing`: Shen–Wong sieve convergence rates.
- `not_exists_strict_centered_uniformBracket`, `exists_nontrivial_sieveMLE_witness`: sharpness and
  `[Nontrivial]` parametric sieve convergence witness.

## References

* Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu, Ming Zheng, et al., *Neural Frailty Machine:
  Beyond proportional hazard assumption in neural survival regressions*, arXiv:2303.10358 (2023)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma toNat_pos_of_pos_lt_top {x : ℕ∞} (hpos : 0 < x) (hlt : x < ⊤) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' (by rw [← ENat.natCast_toNat hlt.ne, h0]; rfl)

/-! ### 1. Uniform Brackets, Centered Brackets, and Internal Supremum Nets -/

section UniformBrackets

variable {α : Type*}

/-- An $\Omega$-uniform $\varepsilon$-bracket $(l, u)$: $l(x) \le u(x)$ and $u(x) - l(x) \le
\varepsilon$ on $\Omega$. -/
def IsUniformBracket (Ω : Set α) (ε : ℝ) (l u : α → ℝ) : Prop :=
  (∀ x ∈ Ω, l x ≤ u x) ∧ ∀ x ∈ Ω, u x - l x ≤ ε

lemma isUniformBracket_def (Ω : Set α) (ε : ℝ) (l u : α → ℝ) :
    IsUniformBracket Ω ε l u = ((∀ x ∈ Ω, l x ≤ u x) ∧ ∀ x ∈ Ω, u x - l x ≤ ε) := by rfl

section BracketAPI
variable {Ω Ω₁ Ω₂ : Set α} {ε ε₁ ε₂ : ℝ} {l u : α → ℝ} {ℱ 𝒢 : Set (α → ℝ)}
  {B B₁ B₂ : Finset ((α → ℝ) × (α → ℝ))} {G : Finset (α → ℝ)}

@[simp, grind =] theorem isUniformBracket_iff :
    IsUniformBracket Ω ε l u ↔ (∀ x ∈ Ω, l x ≤ u x) ∧ ∀ x ∈ Ω, u x - l x ≤ ε := by rfl

theorem IsUniformBracket.le (h : IsUniformBracket Ω ε l u) {x : α} (hx : x ∈ Ω) : l x ≤ u x := by
  exact h.1 x hx

theorem IsUniformBracket.sub_le (h : IsUniformBracket Ω ε l u) {x : α} (hx : x ∈ Ω) :
    u x - l x ≤ ε := by exact h.2 x hx

/-- On a nonempty domain $\Omega$, any $\Omega$-uniform $\varepsilon$-bracket forces
$\varepsilon \ge 0$. -/
theorem IsUniformBracket.eps_nonneg_of_nonempty (h : IsUniformBracket Ω ε l u)
    (hne : Ω.Nonempty) : 0 ≤ ε := by
  obtain ⟨_, hx⟩ := hne; exact (sub_nonneg.mpr (h.le hx)).trans (h.sub_le hx)

theorem IsUniformBracket.mono_eps (h : IsUniformBracket Ω ε₁ l u) (hε : ε₁ ≤ ε₂) :
    IsUniformBracket Ω ε₂ l u := by exact ⟨h.1, fun x hx ↦ (h.2 x hx).trans hε⟩

theorem IsUniformBracket.mono_set (h : IsUniformBracket Ω₂ ε l u) (hsub : Ω₁ ⊆ Ω₂) :
    IsUniformBracket Ω₁ ε l u := by
  exact ⟨fun x hx ↦ h.1 x (hsub hx), fun x hx ↦ h.2 x (hsub hx)⟩

theorem isUniformBracket_self (Ω : Set α) (hε : 0 ≤ ε) (f : α → ℝ) :
    IsUniformBracket Ω ε f f := by exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by simpa using hε⟩

theorem isUniformBracket_sub_iff (g₀ : α → ℝ) :
    IsUniformBracket Ω ε (fun x ↦ l x - g₀ x) (fun x ↦ u x - g₀ x) ↔
      IsUniformBracket Ω ε l u := by
  simp only [isUniformBracket_iff, sub_le_sub_iff_right, sub_sub_sub_cancel_right]

/-- Finite $\Omega$-uniform $\varepsilon$-bracketing cover $B$ of $\mathcal{F}$. -/
def IsUniformBracketingCover (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (B : Finset ((α → ℝ) × (α → ℝ))) : Prop :=
  (∀ p ∈ B, IsUniformBracket Ω ε p.1 p.2) ∧
    ∀ f ∈ ℱ, ∃ p ∈ B, ∀ x ∈ Ω, p.1 x ≤ f x ∧ f x ≤ p.2 x

lemma isUniformBracketingCover_def (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (B : Finset ((α → ℝ) × (α → ℝ))) : IsUniformBracketingCover Ω ε ℱ B =
      ((∀ p ∈ B, IsUniformBracket Ω ε p.1 p.2) ∧
        ∀ f ∈ ℱ, ∃ p ∈ B, ∀ x ∈ Ω, p.1 x ≤ f x ∧ f x ≤ p.2 x) := by rfl

@[simp, grind =] theorem isUniformBracketingCover_iff : IsUniformBracketingCover Ω ε ℱ B ↔
    (∀ p ∈ B, IsUniformBracket Ω ε p.1 p.2) ∧
      ∀ f ∈ ℱ, ∃ p ∈ B, ∀ x ∈ Ω, p.1 x ≤ f x ∧ f x ≤ p.2 x := by rfl

theorem isUniformBracketingCover_empty_both (Ω : Set α) (ε : ℝ) :
    IsUniformBracketingCover Ω ε (∅ : Set (α → ℝ)) ∅ := by simp

theorem isUniformBracketingCover_empty_right : IsUniformBracketingCover Ω ε ℱ ∅ ↔ ℱ = ∅ := by
  exact ⟨fun ⟨_, hcov⟩ ↦ eq_empty_iff_forall_notMem.mpr fun f hf ↦
    let ⟨_, hp, _⟩ := hcov f hf; Finset.notMem_empty _ hp, fun h ↦ by simp [h]⟩

theorem IsUniformBracketingCover.nonempty_of_nonempty (hB : IsUniformBracketingCover Ω ε ℱ B)
    (hℱ : ℱ.Nonempty) : B.Nonempty := by
  obtain ⟨f, hf⟩ := hℱ; obtain ⟨p, hp, _⟩ := hB.2 f hf; exact ⟨p, hp⟩

theorem IsUniformBracketingCover.mono_eps (hB : IsUniformBracketingCover Ω ε₁ ℱ B)
    (hε : ε₁ ≤ ε₂) : IsUniformBracketingCover Ω ε₂ ℱ B := by
  exact ⟨fun p hp ↦ (hB.1 p hp).mono_eps hε, hB.2⟩

theorem IsUniformBracketingCover.mono_set (hB : IsUniformBracketingCover Ω ε 𝒢 B)
    (hsub : ℱ ⊆ 𝒢) : IsUniformBracketingCover Ω ε ℱ B := by
  exact ⟨hB.1, fun f hf ↦ hB.2 f (hsub hf)⟩

theorem IsUniformBracketingCover.mono_domain (hB : IsUniformBracketingCover Ω₂ ε ℱ B)
    (hsub : Ω₁ ⊆ Ω₂) : IsUniformBracketingCover Ω₁ ε ℱ B := by
  exact ⟨fun p hp ↦ (hB.1 p hp).mono_set hsub, fun f hf ↦
    let ⟨p, hp, hpf⟩ := hB.2 f hf; ⟨p, hp, fun x hx ↦ hpf x (hsub hx)⟩⟩

theorem IsUniformBracketingCover.union [DecidableEq ((α → ℝ) × (α → ℝ))]
    (h₁ : IsUniformBracketingCover Ω ε ℱ B₁) (h₂ : IsUniformBracketingCover Ω ε 𝒢 B₂) :
    IsUniformBracketingCover Ω ε (ℱ ∪ 𝒢) (B₁ ∪ B₂) := by
  exact ⟨fun p hp ↦ (Finset.mem_union.mp hp).elim (h₁.1 p) (h₂.1 p), fun f hf ↦ hf.elim
    (fun hf₁ ↦ let ⟨p, hp, hpf⟩ := h₁.2 f hf₁; ⟨p, Finset.mem_union_left B₂ hp, hpf⟩)
    (fun hf₂ ↦ let ⟨p, hp, hpf⟩ := h₂.2 f hf₂; ⟨p, Finset.mem_union_right B₁ hp, hpf⟩)⟩

/-- The $\Omega$-uniform $\varepsilon$-bracketing number
$N_{[\,]}(\varepsilon, \mathcal{F}, L^\infty(\Omega)) \in \mathbb{N} \cup \{\infty\}$. -/
def uniformBracketingNumber (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sInf ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
    {B | IsUniformBracketingCover Ω ε ℱ B})

lemma uniformBracketingNumber_def (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    uniformBracketingNumber Ω ε ℱ = sInf ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsUniformBracketingCover Ω ε ℱ B}) := by rfl

theorem uniformBracketingNumber_le_card (hB : IsUniformBracketingCover Ω ε ℱ B) :
    uniformBracketingNumber Ω ε ℱ ≤ B.card := by exact csInf_le (OrderBot.bddBelow _) ⟨B, hB, rfl⟩

@[simp, grind =] theorem uniformBracketingNumber_empty (Ω : Set α) (ε : ℝ) :
    uniformBracketingNumber Ω ε (∅ : Set (α → ℝ)) = 0 := by
  simpa using uniformBracketingNumber_le_card (isUniformBracketingCover_empty_both Ω ε)

@[simp] theorem uniformBracketingNumber_eq_zero_iff :
    uniformBracketingNumber Ω ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ uniformBracketingNumber_empty Ω ε⟩; by_contra hne
  have hone : (1 : ℕ∞) ≤ uniformBracketingNumber Ω ε ℱ := le_sInf fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸
    Nat.cast_le.mpr
      (Nat.succ_le_of_lt (hB.nonempty_of_nonempty (ne_empty_iff_nonempty.mp hne)).card_pos)
  exact absurd (hone.trans_eq h0) (by simp)

theorem uniformBracketingNumber_pos_iff : 0 < uniformBracketingNumber Ω ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, uniformBracketingNumber_eq_zero_iff, ← ne_empty_iff_nonempty]

theorem uniformBracketingNumber_ne_top_iff :
    uniformBracketingNumber Ω ε ℱ ≠ ⊤ ↔ ∃ B, IsUniformBracketingCover Ω ε ℱ B := by
  refine ⟨fun hne ↦ ?_, fun ⟨B, hB⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top B.card) (uniformBracketingNumber_le_card hB)⟩
  by_contra! hall
  have hemp : ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsUniformBracketingCover Ω ε ℱ B}) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨B, hB, _⟩ ↦ hall B hB
  exact hne (by rw [uniformBracketingNumber_def, hemp, sInf_empty])

theorem uniformBracketingNumber_lt_top_iff :
    uniformBracketingNumber Ω ε ℱ < ⊤ ↔ ∃ B, IsUniformBracketingCover Ω ε ℱ B := by
  exact lt_top_iff_ne_top.trans uniformBracketingNumber_ne_top_iff

theorem uniformBracketingNumber_eq_top_iff :
    uniformBracketingNumber Ω ε ℱ = ⊤ ↔ ∀ B, ¬ IsUniformBracketingCover Ω ε ℱ B := by
  rw [← not_iff_not, ← ne_eq, uniformBracketingNumber_ne_top_iff]; push Not; rfl

/-- Attainment of the minimum cardinality whenever `uniformBracketingNumber Ω ε ℱ < ⊤`. -/
theorem exists_isUniformBracketingCover_card_eq (h : uniformBracketingNumber Ω ε ℱ < ⊤) :
    ∃ B, IsUniformBracketingCover Ω ε ℱ B ∧ (B.card : ℕ∞) = uniformBracketingNumber Ω ε ℱ := by
  obtain ⟨B₀, hB₀⟩ := uniformBracketingNumber_lt_top_iff.mp h
  have hne : ((fun B : Finset ((α → ℝ) × (α → ℝ)) ↦ (B.card : ℕ∞)) ''
      {B | IsUniformBracketingCover Ω ε ℱ B}).Nonempty := ⟨(B₀.card : ℕ∞), B₀, hB₀, rfl⟩
  exact csInf_mem hne

@[simp] theorem uniformBracketingNumber_singleton (Ω : Set α) (hε : 0 ≤ ε) (f : α → ℝ) :
    uniformBracketingNumber Ω ε {f} = 1 := by
  classical
  have hcov : IsUniformBracketingCover Ω ε {f} {(f, f)} :=
    ⟨fun p hp ↦ (Finset.mem_singleton.mp hp).symm ▸ isUniformBracket_self Ω hε f,
     fun g hg ↦ ⟨(f, f), Finset.mem_singleton_self (f, f), fun _ _ ↦
       (mem_singleton_iff.mp hg) ▸ ⟨le_rfl, le_rfl⟩⟩⟩
  exact le_antisymm (by simpa using uniformBracketingNumber_le_card hcov)
    (Order.one_le_iff_pos.mpr (uniformBracketingNumber_pos_iff.mpr (singleton_nonempty f)))

theorem uniformBracketingNumber_anti_eps_mono_set (Ω : Set α) (hsub : ℱ ⊆ 𝒢) (hε : ε₁ ≤ ε₂) :
    uniformBracketingNumber Ω ε₂ ℱ ≤ uniformBracketingNumber Ω ε₁ 𝒢 := by
  rcases eq_top_or_lt_top (uniformBracketingNumber Ω ε₁ 𝒢) with htop | hlt; · simp [htop]
  obtain ⟨B, hB, hcard⟩ := exists_isUniformBracketingCover_card_eq hlt
  exact hcard ▸ uniformBracketingNumber_le_card ((hB.mono_set hsub).mono_eps hε)

theorem uniformBracketingNumber_mono_set (Ω : Set α) (ε : ℝ) (hsub : ℱ ⊆ 𝒢) :
    uniformBracketingNumber Ω ε ℱ ≤ uniformBracketingNumber Ω ε 𝒢 := by
  exact uniformBracketingNumber_anti_eps_mono_set Ω hsub le_rfl

theorem uniformBracketingNumber_anti_eps (Ω : Set α) (ℱ : Set (α → ℝ)) (hε : ε₁ ≤ ε₂) :
    uniformBracketingNumber Ω ε₂ ℱ ≤ uniformBracketingNumber Ω ε₁ ℱ := by
  exact uniformBracketingNumber_anti_eps_mono_set Ω Subset.rfl hε

theorem uniformBracketingNumber_mono_domain (hsub : Ω₁ ⊆ Ω₂) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    uniformBracketingNumber Ω₁ ε ℱ ≤ uniformBracketingNumber Ω₂ ε ℱ := by
  rcases eq_top_or_lt_top (uniformBracketingNumber Ω₂ ε ℱ) with htop | hlt; · simp [htop]
  obtain ⟨B, hB, hcard⟩ := exists_isUniformBracketingCover_card_eq hlt
  exact hcard ▸ uniformBracketingNumber_le_card (hB.mono_domain hsub)

theorem uniformBracketingNumber_union_le (Ω : Set α) (ε : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    uniformBracketingNumber Ω ε (ℱ ∪ 𝒢) ≤
      uniformBracketingNumber Ω ε ℱ + uniformBracketingNumber Ω ε 𝒢 := by
  classical
  rcases eq_top_or_lt_top (uniformBracketingNumber Ω ε ℱ) with h₁ | h₁; · simp [h₁]
  rcases eq_top_or_lt_top (uniformBracketingNumber Ω ε 𝒢) with h₂ | h₂; · simp [h₂]
  obtain ⟨B₁, hB₁, hcard₁⟩ := exists_isUniformBracketingCover_card_eq h₁
  obtain ⟨B₂, hB₂, hcard₂⟩ := exists_isUniformBracketingCover_card_eq h₂
  exact (uniformBracketingNumber_le_card (hB₁.union hB₂)).trans
    ((Nat.cast_le.mpr (Finset.card_union_le B₁ B₂)).trans_eq (by push_cast; rw [hcard₁, hcard₂]))

private lemma uniformBracketingNumber_image_sub_le (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (g₀ : α → ℝ) :
    uniformBracketingNumber Ω ε ((fun f x ↦ f x - g₀ x) '' ℱ) ≤
      uniformBracketingNumber Ω ε ℱ := by
  classical
  rcases eq_top_or_lt_top (uniformBracketingNumber Ω ε ℱ) with htop | hlt; · simp [htop]
  obtain ⟨B, hB, hcard⟩ := exists_isUniformBracketingCover_card_eq hlt
  have hcov' : IsUniformBracketingCover Ω ε ((fun f x ↦ f x - g₀ x) '' ℱ)
      (B.image fun p ↦ (fun x ↦ p.1 x - g₀ x, fun x ↦ p.2 x - g₀ x)) :=
    ⟨fun q hq ↦ let ⟨p, hp, hEq⟩ := Finset.mem_image.mp hq
      hEq ▸ (isUniformBracket_sub_iff g₀).mpr (hB.1 p hp),
     by rintro _ ⟨f, hf, rfl⟩; obtain ⟨p, hp, hpf⟩ := hB.2 f hf
        exact ⟨_, Finset.mem_image_of_mem _ hp, fun x hx ↦
          ⟨sub_le_sub_right (hpf x hx).1 _, sub_le_sub_right (hpf x hx).2 _⟩⟩⟩
  exact (uniformBracketingNumber_le_card hcov').trans
    ((Nat.cast_le.mpr Finset.card_image_le).trans_eq hcard)

/-- Translation invariance of `uniformBracketingNumber` under subtracting $g_0$. -/
@[simp] theorem uniformBracketingNumber_image_sub (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (g₀ : α → ℝ) :
    uniformBracketingNumber Ω ε ((fun f x ↦ f x - g₀ x) '' ℱ) =
      uniformBracketingNumber Ω ε ℱ := by
  refine le_antisymm (uniformBracketingNumber_image_sub_le Ω ε ℱ g₀) ?_
  have hback : ((fun f x ↦ f x - (-g₀ x)) '' ((fun f x ↦ f x - g₀ x) '' ℱ)) = ℱ := by ext f; simp
  conv_lhs => rw [← hback]
  exact uniformBracketingNumber_image_sub_le Ω ε _ (fun x ↦ -g₀ x)

@[simp] theorem uniformBracketingNumber_image_add (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (g₀ : α → ℝ) : uniformBracketingNumber Ω ε ((fun f x ↦ f x + g₀ x) '' ℱ) =
      uniformBracketingNumber Ω ε ℱ := by
  rw [show ((fun f x ↦ f x + g₀ x) '' ℱ) = ((fun f x ↦ f x - (-g₀ x)) '' ℱ) by
    ext f; simp [sub_eq_add_neg], uniformBracketingNumber_image_sub]

/-- Finite centered $\Omega$-uniform $\varepsilon$-bracketing cover $G \subseteq \mathcal{F}$. -/
def IsCenteredUniformBracketingCover (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (G : Finset (α → ℝ)) : Prop :=
  (∀ g ∈ G, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, g x - ε / 2 ≤ f x ∧ f x ≤ g x + ε / 2

lemma isCenteredUniformBracketingCover_def (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (G : Finset (α → ℝ)) : IsCenteredUniformBracketingCover Ω ε ℱ G = ((∀ g ∈ G, g ∈ ℱ) ∧
      ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, g x - ε / 2 ≤ f x ∧ f x ≤ g x + ε / 2) := by rfl

@[simp, grind =] theorem isCenteredUniformBracketingCover_iff :
    IsCenteredUniformBracketingCover Ω ε ℱ G ↔ (∀ g ∈ G, g ∈ ℱ) ∧
      ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, g x - ε / 2 ≤ f x ∧ f x ≤ g x + ε / 2 := by rfl

/-- Centered $\Omega$-uniform $\varepsilon$-bracketing number
$\widetilde{N}_{[\,]}(\varepsilon, \mathcal{F}, L^\infty(\Omega))$. -/
def centeredUniformBracketingNumber (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sInf ((fun G : Finset (α → ℝ) ↦ (G.card : ℕ∞)) ''
    {G | IsCenteredUniformBracketingCover Ω ε ℱ G})

lemma centeredUniformBracketingNumber_def (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    centeredUniformBracketingNumber Ω ε ℱ = sInf ((fun G : Finset (α → ℝ) ↦ (G.card : ℕ∞)) ''
      {G | IsCenteredUniformBracketingCover Ω ε ℱ G}) := by rfl

/-- Finite internal $\Omega$-uniform $\varepsilon$-net $G \subseteq \mathcal{F}$. -/
def IsInternalSupNet (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) (G : Finset (α → ℝ)) : Prop :=
  (∀ g ∈ G, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, |f x - g x| ≤ ε

lemma isInternalSupNet_def (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) (G : Finset (α → ℝ)) :
    IsInternalSupNet Ω ε ℱ G =
      ((∀ g ∈ G, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, |f x - g x| ≤ ε) := by rfl

@[simp, grind =] theorem isInternalSupNet_iff : IsInternalSupNet Ω ε ℱ G ↔
    (∀ g ∈ G, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, |f x - g x| ≤ ε := by rfl

/-- Internal $\Omega$-uniform $\varepsilon$-covering number
$\widetilde{N}(\varepsilon, \mathcal{F}, L^\infty(\Omega))$. -/
def internalSupCoveringNumber (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sInf ((fun G : Finset (α → ℝ) ↦ (G.card : ℕ∞)) '' {G | IsInternalSupNet Ω ε ℱ G})

lemma internalSupCoveringNumber_def (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    internalSupCoveringNumber Ω ε ℱ =
      sInf ((fun G : Finset (α → ℝ) ↦ (G.card : ℕ∞)) '' {G | IsInternalSupNet Ω ε ℱ G}) := by rfl

theorem IsInternalSupNet.internalSupCoveringNumber_le_card (hG : IsInternalSupNet Ω ε ℱ G) :
    internalSupCoveringNumber Ω ε ℱ ≤ G.card := by
  exact csInf_le (OrderBot.bddBelow _) ⟨G, hG, rfl⟩

@[simp, grind =] theorem internalSupCoveringNumber_empty (Ω : Set α) (ε : ℝ) :
    internalSupCoveringNumber Ω ε (∅ : Set (α → ℝ)) = 0 := by
  simpa using IsInternalSupNet.internalSupCoveringNumber_le_card (G := ∅) (by simp)

/-- Centered uniform $\varepsilon$-bracketing covers coincide with internal uniform
$(\varepsilon / 2)$-nets. -/
theorem isCenteredUniformBracketingCover_iff_isInternalSupNet_half :
    IsCenteredUniformBracketingCover Ω ε ℱ G ↔ IsInternalSupNet Ω (ε / 2) ℱ G := by
  simp only [isCenteredUniformBracketingCover_iff, isInternalSupNet_iff, abs_sub_le_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun f hf ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun f hf ↦ ?_⟩⟩
  · obtain ⟨g, hg, hfg⟩ := h2 f hf
    exact ⟨g, hg, fun x hx ↦ ⟨by linarith [(hfg x hx).2], by linarith [(hfg x hx).1]⟩⟩
  · obtain ⟨g, hg, hfg⟩ := h2 f hf
    exact ⟨g, hg, fun x hx ↦ ⟨by linarith [(hfg x hx).2], by linarith [(hfg x hx).1]⟩⟩

theorem centeredUniformBracketingNumber_eq_internalSupCoveringNumber_half (Ω : Set α) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    centeredUniformBracketingNumber Ω ε ℱ = internalSupCoveringNumber Ω (ε / 2) ℱ := by
  simp only [centeredUniformBracketingNumber_def, internalSupCoveringNumber_def,
    isCenteredUniformBracketingCover_iff_isInternalSupNet_half]

end BracketAPI

/-! ### 2. Two-Sided Covering-Bracketing Equivalences and Lipschitz Bounds -/

theorem supCoveringNumber_le_internalSupCoveringNumber (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    supCoveringNumber Ω ε ℱ ≤ internalSupCoveringNumber Ω ε ℱ := by
  exact le_sInf fun _ ⟨_, hG, hEq⟩ ↦ hEq ▸ IsSupNet.supCoveringNumber_le_card hG.2

theorem internalSupCoveringNumber_le_supCoveringNumber_half (Ω : Set α) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    internalSupCoveringNumber Ω ε ℱ ≤ supCoveringNumber Ω (ε / 2) ℱ := by
  classical
  rw [supCoveringNumber_def]; refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  let 𝒩' := 𝒩.filter fun g ↦ ∃ f ∈ ℱ, ∀ x ∈ Ω, |f x - g x| ≤ ε / 2
  choose φ hφ_mem hφ_dist using fun g : 𝒩' ↦ (Finset.mem_filter.mp g.property).2
  have hG : IsInternalSupNet Ω ε ℱ (𝒩'.attach.image φ) :=
    ⟨fun h hh ↦ let ⟨g, _, hEq⟩ := Finset.mem_image.mp hh; hEq ▸ hφ_mem g, fun f hf ↦ by
      obtain ⟨g, hg𝒩, hfg⟩ := h𝒩 f hf
      have hg' : g ∈ 𝒩' := Finset.mem_filter.mpr ⟨hg𝒩, f, hf, hfg⟩
      refine ⟨φ ⟨g, hg'⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun x hx ↦ ?_⟩
      calc |f x - φ ⟨g, hg'⟩ x| ≤ |f x - g x| + |φ ⟨g, hg'⟩ x - g x| := by
            simpa [abs_sub_comm] using abs_sub_le (f x) (g x) (φ ⟨g, hg'⟩ x)
        _ ≤ ε / 2 + ε / 2 := add_le_add (hfg x hx) (hφ_dist ⟨g, hg'⟩ x hx)
        _ = ε := add_halves ε⟩
  exact hG.internalSupCoveringNumber_le_card.trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simpa [𝒩'] using Finset.card_filter_le 𝒩 _)))

theorem uniformBracketingNumber_le_centeredUniformBracketingNumber (Ω : Set α) {ε : ℝ}
    (hε : 0 ≤ ε) (ℱ : Set (α → ℝ)) :
    uniformBracketingNumber Ω ε ℱ ≤ centeredUniformBracketingNumber Ω ε ℱ := by
  classical
  refine le_sInf fun _ ⟨G, hG, hEq⟩ ↦ hEq ▸ ?_
  have hB : IsUniformBracketingCover Ω ε ℱ
      (G.image fun g ↦ (fun x ↦ g x - ε / 2, fun x ↦ g x + ε / 2)) :=
    ⟨fun p hp ↦ let ⟨_, _, hEq⟩ := Finset.mem_image.mp hp
      hEq ▸ ⟨fun _ _ ↦ by linarith, fun _ _ ↦ by linarith⟩,
     fun f hf ↦ let ⟨g, hgG, hfg⟩ := hG.2 f hf; ⟨_, Finset.mem_image_of_mem _ hgG, hfg⟩⟩
  exact (uniformBracketingNumber_le_card hB).trans (Nat.cast_le.mpr Finset.card_image_le)

private lemma occupied_bracket_rep_net {Ω : Set α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {B : Finset ((α → ℝ) × (α → ℝ))} (hB : IsUniformBracketingCover Ω ε ℱ B) :
    ∃ G : Finset (α → ℝ), IsInternalSupNet Ω ε ℱ G ∧ G.card ≤ B.card := by
  classical
  let B' := B.filter fun p ↦ ∃ f ∈ ℱ, ∀ x ∈ Ω, p.1 x ≤ f x ∧ f x ≤ p.2 x
  choose ψ hψ_mem hψ_br using fun p : B' ↦ (Finset.mem_filter.mp p.property).2
  refine ⟨B'.attach.image ψ, ⟨fun g hg ↦ let ⟨p, _, hEq⟩ := Finset.mem_image.mp hg
    hEq ▸ hψ_mem p, fun f hf ↦ ?_⟩,
    Finset.card_image_le.trans (by simpa [B'] using Finset.card_filter_le B _)⟩
  obtain ⟨p, hpB, hpf⟩ := hB.2 f hf; have hp' : p ∈ B' := Finset.mem_filter.mpr ⟨hpB, f, hf, hpf⟩
  refine ⟨ψ ⟨p, hp'⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun x hx ↦ ?_⟩
  have := (hB.1 p hpB).sub_le hx; have := hpf x hx; have := hψ_br ⟨p, hp'⟩ x hx
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem centeredUniformBracketingNumber_le_uniformBracketingNumber_half (Ω : Set α) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    centeredUniformBracketingNumber Ω ε ℱ ≤ uniformBracketingNumber Ω (ε / 2) ℱ := by
  rw [centeredUniformBracketingNumber_eq_internalSupCoveringNumber_half]
  refine le_sInf fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ ?_
  obtain ⟨G, hG, hcard⟩ := occupied_bracket_rep_net hB
  exact hG.internalSupCoveringNumber_le_card.trans (Nat.cast_le.mpr hcard)

theorem uniformBracketingNumber_two_mul_le_supCoveringNumber (Ω : Set α) {ε : ℝ} (hε : 0 ≤ ε)
    (ℱ : Set (α → ℝ)) :
    uniformBracketingNumber Ω (2 * ε) ℱ ≤ supCoveringNumber Ω ε ℱ := by
  classical
  rw [supCoveringNumber_def]; refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  have hB : IsUniformBracketingCover Ω (2 * ε) ℱ
      (𝒩.image fun g ↦ (fun x ↦ g x - ε, fun x ↦ g x + ε)) :=
    ⟨fun p hp ↦ let ⟨_, _, hEq⟩ := Finset.mem_image.mp hp
      hEq ▸ ⟨fun _ _ ↦ by linarith, fun _ _ ↦ by linarith⟩,
     fun f hf ↦ let ⟨g, hg𝒩, hfg⟩ := h𝒩 f hf
      ⟨_, Finset.mem_image_of_mem _ hg𝒩, fun x hx ↦ by
        have := abs_sub_le_iff.mp (hfg x hx); exact ⟨by linarith, by linarith⟩⟩⟩
  exact (uniformBracketingNumber_le_card hB).trans (Nat.cast_le.mpr Finset.card_image_le)

theorem supCoveringNumber_half_le_uniformBracketingNumber (Ω : Set α) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    supCoveringNumber Ω (ε / 2) ℱ ≤ uniformBracketingNumber Ω ε ℱ := by
  classical
  refine le_sInf fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ ?_
  have h𝒩 : IsSupNet Ω (ε / 2) ℱ (B.image fun p x ↦ (p.1 x + p.2 x) / 2) := fun f hf ↦ by
    obtain ⟨p, hpB, hpf⟩ := hB.2 f hf
    refine ⟨_, Finset.mem_image_of_mem _ hpB, fun x hx ↦ ?_⟩
    have := (hB.1 p hpB).sub_le hx; have := hpf x hx
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact h𝒩.supCoveringNumber_le_card.trans (Nat.cast_le.mpr Finset.card_image_le)

/-- Over `Ω = Set.univ`, $L^1(P)$ $(2\varepsilon)$-bracketing number on a probability space is
bounded above by uniform $\varepsilon$-bracketing number. -/
theorem bracketingNumber_two_mul_le_uniformBracketingNumber_univ [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ε : ℝ} (ℱ : Set (α → ℝ))
    (hint : ∀ f ∈ ℱ, Integrable f P) :
    bracketingNumber P (2 * ε) ℱ ≤ uniformBracketingNumber Set.univ ε ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
  · rw [bracketingNumber_empty]; exact bot_le
  have : Nonempty α := nonempty_of_isProbabilityMeasure P
  refine le_sInf fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ ?_
  obtain ⟨G, hG, hcard⟩ := occupied_bracket_rep_net hB; obtain ⟨p, hpB, _⟩ := hB.2 f hf
  exact (bracketingNumber_two_mul_le_card_of_uniformBall P
    ((hB.1 p hpB).eps_nonneg_of_nonempty Set.univ_nonempty) (fun g hg ↦ hint g (hG.1 g hg))
    (fun g hg ↦ let ⟨c, hc, hd⟩ := hG.2 g hg; ⟨c, hc, fun a ↦ hd a trivial⟩)).trans
    (Nat.cast_le.mpr hcard)

/-! ### 3. Compact Interval and Multi-Component Lipschitz Covering Bounds -/

/-- Internal metric covering number bound for a compact interval `[a, b] ⊂ ℝ` at radius
$\varepsilon > 0$. -/
theorem metric_coveringNumber_Icc_le {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) (Set.Icc a b) ≤
      (⌈(b - a) / (2 * ε)⌉₊ + 1 : ℕ) := by
  classical
  let N : ℕ := ⌈(b - a) / (2 * ε)⌉₊
  let G : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ min b (a + (2 * (k : ℝ) + 1) * ε)
  have hG_sub : (G : Set ℝ) ⊆ Set.Icc a b := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have : 0 ≤ (2 * (k : ℝ) + 1) * ε := by positivity
    exact ⟨le_min hab (by linarith), min_le_left _ _⟩
  have hG_cov : Metric.IsCover (Real.toNNReal ε) (Set.Icc a b) (G : Set ℝ) :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr fun s hs ↦ by
      let k : ℕ := ⌊(s - a) / (2 * ε)⌋₊
      have hq_nn : 0 ≤ (s - a) / (2 * ε) := div_nonneg (sub_nonneg.mpr hs.1) (by positivity)
      have hk_le_N : k ≤ N := (Nat.floor_le_ceil _).trans (Nat.ceil_mono
        (div_le_div_of_nonneg_right (sub_le_sub_right hs.2 a) (by positivity)))
      refine Set.mem_iUnion₂.mpr ⟨min b (a + (2 * (k : ℝ) + 1) * ε), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_N))), ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, Real.coe_toNNReal ε hε.le]
      have hs_ge : a + 2 * (k : ℝ) * ε ≤ s := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * ε)).mp (Nat.floor_le hq_nn); linarith
      have hs_lt : s < a + (2 * (k : ℝ) + 2) * ε := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp
          (Nat.lt_floor_add_one ((s - a) / (2 * ε))); linarith
      rcases le_total (a + (2 * (k : ℝ) + 1) * ε) b with hmin | hmin
      · rw [min_eq_right hmin]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · rw [min_eq_left hmin, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]; linarith [hs.2]
  have hle : Metric.coveringNumber (Real.toNNReal ε) (Set.Icc a b) ≤ (G : Set ℝ).encard :=
    iInf₂_le_of_le (G : Set ℝ) hG_sub (iInf_le _ hG_cov)
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  exact hle.trans (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range (N + 1))))

private lemma exists_metric_isCover_finset_card_eq {P : Type*} [PseudoMetricSpace P] {A : Set P}
    {δ : ℝ≥0} (hlt : Metric.coveringNumber δ A < ⊤) :
    ∃ J : Finset P, (∀ a ∈ J, a ∈ A) ∧ (∀ a ∈ A, ∃ a' ∈ J, dist a a' ≤ δ) ∧
      (J.card : ℕ∞) = Metric.coveringNumber δ A := by
  classical
  have hex : ∃ C, C ⊆ A ∧ Metric.IsCover δ A C := by
    by_contra hnone; push Not at hnone
    exact hlt.ne (by
      rw [Metric.coveringNumber]
      exact iInf_eq_top.mpr fun C ↦ iInf_eq_top.mpr fun h1 ↦
        iInf_eq_top.mpr fun h2 ↦ False.elim (hnone C h1 h2))
  obtain ⟨C₀, hC₀_sub, hC₀_cov⟩ := hex
  have : Nonempty {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C} := ⟨⟨C₀, hC₀_sub, hC₀_cov⟩⟩
  obtain ⟨⟨C, hC_sub, hC_cov⟩, hmin⟩ := ENat.exists_eq_iInf
    (fun p : {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C} ↦ p.val.encard)
  have hcard : C.encard = Metric.coveringNumber δ A := le_antisymm
    (by
      have h1 : C.encard = ⨅ p : {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C}, p.val.encard := hmin
      rw [h1, Metric.coveringNumber]
      exact le_iInf₂ fun C' hC'A ↦ le_iInf fun hC'cov ↦
        iInf_le (fun p : {C : Set P // C ⊆ A ∧ Metric.IsCover δ A C} ↦ p.val.encard)
          ⟨C', hC'A, hC'cov⟩)
    (by rw [Metric.coveringNumber]; exact iInf₂_le_of_le C hC_sub (iInf_le _ hC_cov))
  have hfin := Set.encard_lt_top_iff.mp (hcard.symm ▸ hlt)
  refine ⟨hfin.toFinset, fun a ha ↦ hC_sub (hfin.mem_toFinset.mp ha), fun a ha ↦ ?_,
    hfin.encard_eq_coe_toFinset_card.symm.trans hcard⟩
  have hm := hC_cov.subset_iUnion_closedBall ha
  simp only [mem_iUnion, Metric.mem_closedBall] at hm
  obtain ⟨a', ha', hd⟩ := hm; exact ⟨a', hfin.mem_toFinset.mpr ha', hd⟩

private lemma uniformBracketingNumber_two_mul_le_internalSupCoveringNumber (Ω : Set α) {ε : ℝ}
    (hε : 0 ≤ ε) (ℱ : Set (α → ℝ)) :
    uniformBracketingNumber Ω (2 * ε) ℱ ≤ internalSupCoveringNumber Ω ε ℱ := by
  have h := uniformBracketingNumber_le_centeredUniformBracketingNumber Ω (ε := 2 * ε)
    (by positivity) ℱ
  rwa [centeredUniformBracketingNumber_eq_internalSupCoveringNumber_half,
    mul_div_cancel_left₀ _ two_ne_zero] at h

/-- One-component Lipschitz bound for `internalSupCoveringNumber`. -/
theorem internalSupCoveringNumber_image_le_of_lipschitz {P : Type*} [PseudoMetricSpace P]
    (Ω : Set α) {A : Set P} {Φ : P → α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ x ∈ Ω, |Φ a₁ x - Φ a₂ x| ≤ L * dist a₁ a₂) (δ : ℝ≥0) :
    internalSupCoveringNumber Ω (L * (δ : ℝ)) (Φ '' A) ≤ Metric.coveringNumber δ A := by
  classical
  rcases eq_top_or_lt_top (Metric.coveringNumber δ A) with htop | hlt; · rw [htop]; exact le_top
  obtain ⟨J, hJ_sub, hJ_cov, hJ_card⟩ := exists_metric_isCover_finset_card_eq hlt
  have hG : IsInternalSupNet Ω (L * (δ : ℝ)) (Φ '' A) (J.image Φ) :=
    ⟨fun g hg ↦ let ⟨a, haJ, hEq⟩ := Finset.mem_image.mp hg
      hEq ▸ mem_image_of_mem Φ (hJ_sub a haJ),
     by rintro _ ⟨a, haA, rfl⟩; obtain ⟨a', ha'J, hd⟩ := hJ_cov a haA
        exact ⟨Φ a', Finset.mem_image_of_mem _ ha'J, fun x hx ↦
          (hlip a haA a' (hJ_sub _ ha'J) x hx).trans (mul_le_mul_of_nonneg_left hd hL)⟩⟩
  exact hG.internalSupCoveringNumber_le_card.trans
    ((Nat.cast_le.mpr Finset.card_image_le).trans_eq hJ_card)

/-- One-component Lipschitz bound for `uniformBracketingNumber`. -/
theorem uniformBracketingNumber_image_le_of_lipschitz {P : Type*} [PseudoMetricSpace P]
    (Ω : Set α) {A : Set P} {Φ : P → α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ x ∈ Ω, |Φ a₁ x - Φ a₂ x| ≤ L * dist a₁ a₂) (δ : ℝ≥0) :
    uniformBracketingNumber Ω (2 * (L * (δ : ℝ))) (Φ '' A) ≤ Metric.coveringNumber δ A :=
  (uniformBracketingNumber_two_mul_le_internalSupCoveringNumber Ω (by positivity) _).trans
    (internalSupCoveringNumber_image_le_of_lipschitz Ω hL hlip δ)

/-- Internal uniform covering bound for a 1D Lipschitz family over `[a, b]`. -/
theorem internalSupCoveringNumber_Icc_le (Ω : Set α) {a b L ε : ℝ} (hab : a ≤ b)
    (hL : 0 < L) (hε : 0 < ε) {Φ : ℝ → α → ℝ}
    (hlip : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, ∀ x ∈ Ω, |Φ s₁ x - Φ s₂ x| ≤ L * |s₁ - s₂|) :
    internalSupCoveringNumber Ω ε (Φ '' Set.Icc a b) ≤
      (⌈L * (b - a) / (2 * ε)⌉₊ + 1 : ℕ) := by
  let r : ℝ := ε / L; have hr : 0 < r := div_pos hε hL; let δ : ℝ≥0 := Real.toNNReal r
  have hscale : L * (δ : ℝ) = ε := by
    rw [Real.coe_toNNReal r hr.le]; dsimp [r]; field_simp [hL.ne']
  have hquot : (b - a) / (2 * r) = L * (b - a) / (2 * ε) := by
    dsimp [r]; field_simp [hL.ne', hε.ne']
  calc internalSupCoveringNumber Ω ε (Φ '' Set.Icc a b)
      = internalSupCoveringNumber Ω (L * (δ : ℝ)) (Φ '' Set.Icc a b) := by rw [hscale]
    _ ≤ Metric.coveringNumber δ (Set.Icc a b) :=
        internalSupCoveringNumber_image_le_of_lipschitz Ω hL.le
          (fun s₁ hs₁ s₂ hs₂ x hx ↦ by simpa [Real.dist_eq] using hlip s₁ hs₁ s₂ hs₂ x hx) δ
    _ ≤ (⌈(b - a) / (2 * r)⌉₊ + 1 : ℕ) := metric_coveringNumber_Icc_le hab hr
    _ = (⌈L * (b - a) / (2 * ε)⌉₊ + 1 : ℕ) := by rw [hquot]

/-- Uniform bracketing number bound for a 1D Lipschitz family over `[a, b]`. -/
theorem uniformBracketingNumber_Icc_le (Ω : Set α) {a b L ε : ℝ} (hab : a ≤ b)
    (hL : 0 < L) (hε : 0 < ε) {Φ : ℝ → α → ℝ}
    (hlip : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, ∀ x ∈ Ω, |Φ s₁ x - Φ s₂ x| ≤ L * |s₁ - s₂|) :
    uniformBracketingNumber Ω ε (Φ '' Set.Icc a b) ≤
      (⌈L * (b - a) / ε⌉₊ + 1 : ℕ) := by
  rw [show ε = 2 * (ε / 2) by ring]
  refine (uniformBracketingNumber_two_mul_le_internalSupCoveringNumber Ω
    (half_pos hε).le _).trans ((internalSupCoveringNumber_Icc_le Ω hab hL (half_pos hε) hlip)
    |>.trans_eq (by rw [show 2 * (ε / 2) = ε by ring]))

/-- Two-component Lipschitz bound for `internalSupCoveringNumber`. -/
theorem internalSupCoveringNumber_image2_le_of_lipschitz {P₁ P₂ : Type*}
    [PseudoMetricSpace P₁] [PseudoMetricSpace P₂] (Ω : Set α)
    {A₁ : Set P₁} {A₂ : Set P₂} {Φ : P₁ → P₂ → α → ℝ} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hlip : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₂, ∀ b₂ ∈ A₂, ∀ x ∈ Ω,
      |Φ a₁ b₁ x - Φ a₂ b₂ x| ≤ L₁ * dist a₁ a₂ + L₂ * dist b₁ b₂)
    (δ₁ δ₂ : ℝ≥0) :
    internalSupCoveringNumber Ω (L₁ * (δ₁ : ℝ) + L₂ * (δ₂ : ℝ))
        {f | ∃ a ∈ A₁, ∃ b ∈ A₂, f = Φ a b} ≤
      Metric.coveringNumber δ₁ A₁ * Metric.coveringNumber δ₂ A₂ := by
  classical
  set ℱ : Set (α → ℝ) := {f | ∃ a ∈ A₁, ∃ b ∈ A₂, f = Φ a b}
  rcases A₁.eq_empty_or_nonempty with rfl | hA₁; · simp [ℱ]
  rcases A₂.eq_empty_or_nonempty with rfl | hA₂; · simp [ℱ]
  rcases eq_top_or_lt_top (Metric.coveringNumber δ₁ A₁) with htop₁ | hlt₁
  · rw [htop₁, ENat.top_mul (Metric.coveringNumber_pos_iff.mpr hA₂).ne']; exact le_top
  rcases eq_top_or_lt_top (Metric.coveringNumber δ₂ A₂) with htop₂ | hlt₂
  · rw [htop₂, ENat.mul_top (Metric.coveringNumber_pos_iff.mpr hA₁).ne']; exact le_top
  obtain ⟨J₁, hJ₁_sub, hJ₁_cov, hJ₁_card⟩ := exists_metric_isCover_finset_card_eq hlt₁
  obtain ⟨J₂, hJ₂_sub, hJ₂_cov, hJ₂_card⟩ := exists_metric_isCover_finset_card_eq hlt₂
  have hG : IsInternalSupNet Ω (L₁ * (δ₁ : ℝ) + L₂ * (δ₂ : ℝ)) ℱ
      ((J₁ ×ˢ J₂).image fun p ↦ Φ p.1 p.2) :=
    ⟨fun g hg ↦ let ⟨p, hp, hEq⟩ := Finset.mem_image.mp hg
      let ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      hEq ▸ ⟨p.1, hJ₁_sub _ hp1, p.2, hJ₂_sub _ hp2, rfl⟩,
     by rintro _ ⟨a, haA₁, b, hbA₂, rfl⟩
        obtain ⟨a', ha'J, hd₁⟩ := hJ₁_cov a haA₁; obtain ⟨b', hb'J, hd₂⟩ := hJ₂_cov b hbA₂
        exact ⟨Φ a' b', Finset.mem_image.mpr ⟨(a', b'), Finset.mem_product.mpr ⟨ha'J, hb'J⟩, rfl⟩,
          fun x hx ↦ (hlip a haA₁ a' (hJ₁_sub _ ha'J) b hbA₂ b' (hJ₂_sub _ hb'J) x hx).trans
            (add_le_add (mul_le_mul_of_nonneg_left hd₁ hL₁) (mul_le_mul_of_nonneg_left hd₂ hL₂))⟩⟩
  refine hG.internalSupCoveringNumber_le_card.trans ?_
  rw [← hJ₁_card, ← hJ₂_card]
  exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product J₁ J₂))

/-- Two-component Lipschitz bound for `uniformBracketingNumber`. -/
theorem uniformBracketingNumber_image2_le_of_lipschitz {P₁ P₂ : Type*}
    [PseudoMetricSpace P₁] [PseudoMetricSpace P₂] (Ω : Set α)
    {A₁ : Set P₁} {A₂ : Set P₂} {Φ : P₁ → P₂ → α → ℝ} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hlip : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₂, ∀ b₂ ∈ A₂, ∀ x ∈ Ω,
      |Φ a₁ b₁ x - Φ a₂ b₂ x| ≤ L₁ * dist a₁ a₂ + L₂ * dist b₁ b₂)
    (δ₁ δ₂ : ℝ≥0) :
    uniformBracketingNumber Ω (2 * (L₁ * (δ₁ : ℝ) + L₂ * (δ₂ : ℝ)))
        {f | ∃ a ∈ A₁, ∃ b ∈ A₂, f = Φ a b} ≤
      Metric.coveringNumber δ₁ A₁ * Metric.coveringNumber δ₂ A₂ :=
  (uniformBracketingNumber_two_mul_le_internalSupCoveringNumber Ω (by positivity) _).trans
    (internalSupCoveringNumber_image2_le_of_lipschitz Ω hL₁ hL₂ hlip δ₁ δ₂)

/-- Three-component Lipschitz bound for `internalSupCoveringNumber`. -/
theorem internalSupCoveringNumber_image3_le_of_lipschitz {P₁ P₂ P₃ : Type*}
    [PseudoMetricSpace P₁] [PseudoMetricSpace P₂] [PseudoMetricSpace P₃] (Ω : Set α)
    {A₁ : Set P₁} {A₂ : Set P₂} {A₃ : Set P₃} {Φ : P₁ → P₂ → P₃ → α → ℝ}
    {L₁ L₂ L₃ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hlip : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₂, ∀ b₂ ∈ A₂, ∀ c₁ ∈ A₃, ∀ c₂ ∈ A₃, ∀ x ∈ Ω,
      |Φ a₁ b₁ c₁ x - Φ a₂ b₂ c₂ x| ≤ L₁ * dist a₁ a₂ + L₂ * dist b₁ b₂ + L₃ * dist c₁ c₂)
    (δ₁ δ₂ δ₃ : ℝ≥0) :
    internalSupCoveringNumber Ω (L₁ * (δ₁ : ℝ) + L₂ * (δ₂ : ℝ) + L₃ * (δ₃ : ℝ))
        {f | ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ c ∈ A₃, f = Φ a b c} ≤
      Metric.coveringNumber δ₁ A₁ * Metric.coveringNumber δ₂ A₂ *
        Metric.coveringNumber δ₃ A₃ := by
  classical
  set ℱ : Set (α → ℝ) := {f | ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ c ∈ A₃, f = Φ a b c}
  rcases A₁.eq_empty_or_nonempty with rfl | hA₁; · simp [ℱ]
  rcases A₂.eq_empty_or_nonempty with rfl | hA₂; · simp [ℱ]
  rcases A₃.eq_empty_or_nonempty with rfl | hA₃; · simp [ℱ]
  rcases eq_top_or_lt_top (Metric.coveringNumber δ₁ A₁) with htop₁ | hlt₁
  · rw [htop₁, ENat.top_mul (Metric.coveringNumber_pos_iff.mpr hA₂).ne',
      ENat.top_mul (Metric.coveringNumber_pos_iff.mpr hA₃).ne']; exact le_top
  rcases eq_top_or_lt_top (Metric.coveringNumber δ₂ A₂) with htop₂ | hlt₂
  · rw [htop₂, ENat.mul_top (Metric.coveringNumber_pos_iff.mpr hA₁).ne',
      ENat.top_mul (Metric.coveringNumber_pos_iff.mpr hA₃).ne']; exact le_top
  rcases eq_top_or_lt_top (Metric.coveringNumber δ₃ A₃) with htop₃ | hlt₃
  · rw [htop₃, ENat.mul_top (mul_ne_zero (Metric.coveringNumber_pos_iff.mpr hA₁).ne'
      (Metric.coveringNumber_pos_iff.mpr hA₂).ne')]; exact le_top
  obtain ⟨J₁, hJ₁_sub, hJ₁_cov, hJ₁_card⟩ := exists_metric_isCover_finset_card_eq hlt₁
  obtain ⟨J₂, hJ₂_sub, hJ₂_cov, hJ₂_card⟩ := exists_metric_isCover_finset_card_eq hlt₂
  obtain ⟨J₃, hJ₃_sub, hJ₃_cov, hJ₃_card⟩ := exists_metric_isCover_finset_card_eq hlt₃
  have hG : IsInternalSupNet Ω (L₁ * (δ₁ : ℝ) + L₂ * (δ₂ : ℝ) + L₃ * (δ₃ : ℝ)) ℱ
      (((J₁ ×ˢ J₂) ×ˢ J₃).image fun p ↦ Φ p.1.1 p.1.2 p.2) :=
    ⟨fun g hg ↦ let ⟨p, hp, hEq⟩ := Finset.mem_image.mp hg
      let ⟨hp12, hp3⟩ := Finset.mem_product.mp hp; let ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
      hEq ▸ ⟨p.1.1, hJ₁_sub _ hp1, p.1.2, hJ₂_sub _ hp2, p.2, hJ₃_sub _ hp3, rfl⟩,
     by rintro _ ⟨a, haA₁, b, hbA₂, c, hcA₃, rfl⟩
        obtain ⟨a', ha'J, hd₁⟩ := hJ₁_cov a haA₁; obtain ⟨b', hb'J, hd₂⟩ := hJ₂_cov b hbA₂
        obtain ⟨c', hc'J, hd₃⟩ := hJ₃_cov c hcA₃
        exact ⟨Φ a' b' c', Finset.mem_image.mpr ⟨((a', b'), c'), Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ha'J, hb'J⟩, hc'J⟩, rfl⟩, fun x hx ↦
            (hlip a haA₁ a' (hJ₁_sub _ ha'J) b hbA₂ b' (hJ₂_sub _ hb'J) c hcA₃ c'
              (hJ₃_sub _ hc'J) x hx).trans (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hd₁ hL₁) (mul_le_mul_of_nonneg_left hd₂ hL₂))
              (mul_le_mul_of_nonneg_left hd₃ hL₃))⟩⟩
  refine hG.internalSupCoveringNumber_le_card.trans ?_
  rw [← hJ₁_card, ← hJ₂_card, ← hJ₃_card]
  exact_mod_cast (Finset.card_image_le.trans_eq
    (by rw [Finset.card_product, Finset.card_product]))

/-- Three-component Lipschitz bound for `uniformBracketingNumber`. -/
theorem uniformBracketingNumber_image3_le_of_lipschitz {P₁ P₂ P₃ : Type*}
    [PseudoMetricSpace P₁] [PseudoMetricSpace P₂] [PseudoMetricSpace P₃] (Ω : Set α)
    {A₁ : Set P₁} {A₂ : Set P₂} {A₃ : Set P₃} {Φ : P₁ → P₂ → P₃ → α → ℝ}
    {L₁ L₂ L₃ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hlip : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, ∀ b₁ ∈ A₂, ∀ b₂ ∈ A₂, ∀ c₁ ∈ A₃, ∀ c₂ ∈ A₃, ∀ x ∈ Ω,
      |Φ a₁ b₁ c₁ x - Φ a₂ b₂ c₂ x| ≤ L₁ * dist a₁ a₂ + L₂ * dist b₁ b₂ + L₃ * dist c₁ c₂)
    (δ₁ δ₂ δ₃ : ℝ≥0) :
    uniformBracketingNumber Ω (2 * (L₁ * (δ₁ : ℝ) + L₂ * (δ₂ : ℝ) + L₃ * (δ₃ : ℝ)))
        {f | ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ c ∈ A₃, f = Φ a b c} ≤
      Metric.coveringNumber δ₁ A₁ * Metric.coveringNumber δ₂ A₂ *
        Metric.coveringNumber δ₃ A₃ :=
  (uniformBracketingNumber_two_mul_le_internalSupCoveringNumber Ω (by positivity) _).trans
    (internalSupCoveringNumber_image3_le_of_lipschitz Ω hL₁ hL₂ hL₃ hlip δ₁ δ₂ δ₃)

end UniformBrackets

/-! ### 4. Bernstein Empirical Process Tail Bound under Uniform Bracketing -/

section BracketingBernstein

private lemma isProbabilityMeasure_of_map {α Ω_prob : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω_prob] {P : Measure α} {μ : Measure Ω_prob} [IsProbabilityMeasure μ]
    {X : Ω_prob → α} (hX : Measurable X) (h_law : μ.map X = P) : IsProbabilityMeasure P := by
  rw [← h_law]
  exact ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma ae_mem_of_compl_null {α Ω_prob : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω_prob] {P : Measure α} {μ : Measure Ω_prob} {X : Ω_prob → α}
    (hX : Measurable X) (h_law : μ.map X = P) {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0) :
    ∀ᵐ ω ∂μ, X ω ∈ Ω_supp := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null h_supp
  exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ hN_sub hω)
    (by rw [← Measure.map_apply hX hN_meas, h_law]; exact hN_null))

private lemma ae_abs_le_of_mem_supp {α : Type*} [MeasurableSpace α] {P : Measure α}
    {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0) {g : α → ℝ} {M : ℝ}
    (hg : ∀ x ∈ Ω_supp, |g x| ≤ M) : ∀ᵐ x ∂P, |g x| ≤ M :=
  ae_iff.mpr (measure_mono_null
    (show {x | ¬ |g x| ≤ M} ⊆ Ω_suppᶜ from fun x hx hmem ↦ hx (hg x hmem)) h_supp)

private lemma integrable_of_bdd_on_supp {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0) {g : α → ℝ}
    (hmeas : Measurable g) {M : ℝ} (hg : ∀ x ∈ Ω_supp, |g x| ≤ M) : Integrable g P :=
  (integrable_const M).mono' hmeas.aestronglyMeasurable
    ((ae_abs_le_of_mem_supp h_supp hg).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

private lemma integrable_sq_of_bdd_on_supp {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0) {g : α → ℝ}
    (hmeas : Measurable g) {M : ℝ} (hg : ∀ x ∈ Ω_supp, |g x| ≤ M) :
    Integrable (fun x ↦ (g x) ^ 2) P :=
  (integrable_const (M ^ 2)).mono' (hmeas.pow_const 2).aestronglyMeasurable
    ((ae_abs_le_of_mem_supp h_supp hg).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_abs (g x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx 2))

private lemma measureReal_single_empiricalExpectation_sub_ge_le {α Ω_prob : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω_prob] {P : Measure α} {μ : Measure Ω_prob}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω_prob → α} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (h_law : ∀ i, μ.map (X i) = P)
    {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0) {g : α → ℝ} (hg_meas : Measurable g)
    {M v_sq u : ℝ} (hM : 0 < M) (hv_sq : 0 < v_sq) (hu : 0 < u)
    (hg_bdd : ∀ x ∈ Ω_supp, |g x| ≤ M) (hg_var : ∫ x, (g x) ^ 2 ∂P ≤ v_sq) :
    μ.real {ω | u ≤ empiricalExpectation (fun i ↦ X i ω) g - ∫ x, g x ∂P} ≤
      Real.exp (-(n : ℝ) * u ^ 2 / (2 * (v_sq + (2 * M) * u / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hP_prob := isProbabilityMeasure_of_map (hX_meas ⟨0, hn⟩) (h_law ⟨0, hn⟩)
  have hg_int := integrable_of_bdd_on_supp h_supp hg_meas hg_bdd
  have hg_sq_int := integrable_sq_of_bdd_on_supp h_supp hg_meas hg_bdd
  let μ₀ : ℝ := ∫ x, g x ∂P
  have hμ₀_abs : |μ₀| ≤ M := abs_integral_le_integral_abs.trans
    ((integral_mono_ae hg_int.abs (integrable_const M)
      (ae_abs_le_of_mem_supp h_supp hg_bdd)).trans_eq (by simp))
  let Y : Fin n → Ω_prob → ℝ := fun i ω ↦ g (X i ω) - μ₀
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hg_meas.sub measurable_const).comp (hX_meas i)
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ g x - μ₀) (fun _ ↦ hg_meas.sub measurable_const)
  have hY_bdd : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ 2 * M := fun i ↦
    (ae_mem_of_compl_null (hX_meas i) (h_law i) h_supp).mono fun _ hω ↦
      (abs_sub _ _).trans ((add_le_add (hg_bdd _ hω) hμ₀_abs).trans_eq (two_mul M).symm)
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable (2 * M) (by simpa using hY_bdd i)
  have hY_mean : ∀ i, μ[Y i] = 0 := fun i ↦ by
    change ∫ ω, (g (X i ω) - μ₀) ∂μ = 0
    have hmap : ∫ ω, g (X i ω) ∂μ = μ₀ := by
      rw [← integral_map (hX_meas i).aemeasurable hg_meas.aestronglyMeasurable, h_law i]
    have hgX_int : Integrable (fun ω ↦ g (X i ω)) μ :=
      ((hY_L2 i).integrable one_le_two).add (integrable_const μ₀) |>.congr
        (Eventually.of_forall fun ω ↦ by simp [Y])
    rw [integral_sub hgX_int (integrable_const μ₀), hmap]; simp [integral_const]
  have hY_var_i : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ v_sq := fun i ↦ by
    have hmsq : Measurable (fun x ↦ (g x - μ₀) ^ 2) := (hg_meas.sub measurable_const).pow_const 2
    have hmap : ∫ ω, (Y i ω) ^ 2 ∂μ = ∫ x, (g x - μ₀) ^ 2 ∂P := by
      change ∫ ω, (fun x ↦ (g x - μ₀) ^ 2) (X i ω) ∂μ = _
      rw [← integral_map (hX_meas i).aemeasurable hmsq.aestronglyMeasurable, h_law i]
    have hexp : ∫ x, (g x - μ₀) ^ 2 ∂P = ∫ x, (g x) ^ 2 ∂P - μ₀ ^ 2 := by
      have hint1 : Integrable (fun x ↦ (g x) ^ 2 - 2 * μ₀ * g x) P :=
        hg_sq_int.sub (hg_int.const_mul (2 * μ₀))
      rw [show (fun x ↦ (g x - μ₀) ^ 2) = fun x ↦ ((g x) ^ 2 - 2 * μ₀ * g x) + μ₀ ^ 2 by
          ext; ring, integral_add hint1 (integrable_const _),
        integral_sub hg_sq_int (hg_int.const_mul (2 * μ₀)), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      change ∫ x, (g x) ^ 2 ∂P - 2 * μ₀ * μ₀ + μ₀ ^ 2 = _; ring
    rw [hmap, hexp]; linarith [sq_nonneg μ₀, hg_var]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hev_eq : {ω | u ≤ empiricalExpectation (fun i ↦ X i ω) g - μ₀} =
      {ω | (n : ℝ) * u ≤ ∑ i : Fin n, Y i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, empiricalExpectation_def, Fintype.card_fin]
    have hsum : ∑ i : Fin n, Y i ω = (∑ i : Fin n, g (X i ω)) - (n : ℝ) * μ₀ := by
      simp [Y, Finset.sum_sub_distrib]
    rw [hsum, le_sub_iff_add_le, ← div_eq_inv_mul, le_div_iff₀' hn_pos]
    constructor <;> intro h <;> linarith
  rw [hev_eq]; set V_sum : ℝ := ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μ
  have hV_nn : 0 ≤ V_sum := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hV_le : V_sum ≤ (n : ℝ) * v_sq :=
    (Finset.sum_le_sum fun i _ ↦ hY_var_i i).trans_eq (by simp)
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · rw [hY_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero (s := Finset.univ)
      (fun i _ ↦ hY_L2 i) hV0.symm (mul_pos hn_pos hu)]; positivity
  · have hbern := (hY_indep.measureReal_sum_ge_le_exp_bennettRate (s := Finset.univ)
      (b := 2 * M) (ε := (n : ℝ) * u) (fun i _ ↦ hY_L2 i) (fun i _ ↦ hY_mean i)
      (fun i _ ↦ (hY_bdd i).mono fun _ hω ↦ (le_abs_self _).trans hω)
      (by positivity) hV_pos (mul_nonneg hn_pos.le hu.le)).trans
      (exp_neg_bennettRate_le_exp_neg_bernstein (by positivity)
        hV_pos (mul_nonneg hn_pos.le hu.le))
    refine hbern.trans (Real.exp_le_exp.mpr ?_)
    have hden1 : 0 < 2 * (V_sum + 2 * M * ((n : ℝ) * u) / 3) := by positivity
    have hden2 : 0 < 2 * (v_sq + 2 * M * u / 3) := by positivity
    have hquot := div_le_div_of_nonneg_left (sq_nonneg ((n : ℝ) * u)) hden1
      (show 2 * (V_sum + 2 * M * ((n : ℝ) * u) / 3) ≤
        (n : ℝ) * (2 * (v_sq + 2 * M * u / 3)) by linarith)
    rw [show ((n : ℝ) * u) ^ 2 / ((n : ℝ) * (2 * (v_sq + 2 * M * u / 3))) =
        (n : ℝ) * u ^ 2 / (2 * (v_sq + 2 * M * u / 3)) by
          field_simp [hn_pos.ne', hden2.ne']] at hquot
    simpa [neg_div, neg_mul] using neg_le_neg hquot

/-- **Bernstein/Bennett empirical process tail inequality under uniform bracketing**. -/
theorem measureReal_exists_mem_empiricalExpectation_sub_ge_le {α Ω_prob : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω_prob] {P : Measure α} {μ : Measure Ω_prob}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω_prob → α} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (h_law : ∀ i, μ.map (X i) = P)
    {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0) {𝒢 : Set (α → ℝ)}
    (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g) {M v_sq t : ℝ} (hM : 0 < M) (hv_sq : 0 < v_sq) (ht : 0 < t)
    (h𝒢_bdd : ∀ g ∈ 𝒢, ∀ x ∈ Ω_supp, |g x| ≤ M)
    (h𝒢_var : ∀ g ∈ 𝒢, ∫ x, (g x) ^ 2 ∂P ≤ v_sq)
    (h_cov_lt : uniformBracketingNumber Ω_supp (t / 4) 𝒢 < ⊤) :
    μ.real {ω | ∃ g ∈ 𝒢, t ≤ empiricalExpectation (fun i ↦ X i ω) g - ∫ x, g x ∂P} ≤
      ((uniformBracketingNumber Ω_supp (t / 4) 𝒢).toNat : ℝ) *
        Real.exp (-(n : ℝ) * (t / 2) ^ 2 / (2 * (v_sq + (2 * M) * (t / 2) / 3))) := by
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hP_prob := isProbabilityMeasure_of_map (hX_meas ⟨0, hn⟩) (h_law ⟨0, hn⟩)
  obtain ⟨B, hB, hB_card⟩ := exists_isUniformBracketingCover_card_eq h_cov_lt
  have hB_toNat : B.card = (uniformBracketingNumber Ω_supp (t / 4) 𝒢).toNat := by
    rw [← hB_card, ENat.toNat_natCast]
  let B' := B.filter fun p ↦ ∃ g ∈ 𝒢, ∀ x ∈ Ω_supp, p.1 x ≤ g x ∧ g x ≤ p.2 x
  choose rep hrep_mem hrep_br using fun p : B' ↦ (Finset.mem_filter.mp p.property).2
  let E_null : Set Ω_prob := ⋃ i : Fin n, {ω | X i ω ∉ Ω_supp}
  have hE_null : μ E_null = 0 :=
    measure_iUnion_null fun i ↦ ae_iff.mp (ae_mem_of_compl_null (hX_meas i) (h_law i) h_supp)
  have hsub : {ω | ∃ g ∈ 𝒢, t ≤ empiricalExpectation (fun i ↦ X i ω) g - ∫ x, g x ∂P} ⊆
      E_null ∪ ⋃ p : B',
        {ω | t / 2 ≤ empiricalExpectation (fun i ↦ X i ω) (rep p) - ∫ x, rep p x ∂P} := by
    intro ω hω
    by_cases hω_supp : ∀ i, X i ω ∈ Ω_supp
    · refine Or.inr ?_
      obtain ⟨g, hg𝒢, hge⟩ := hω; obtain ⟨p, hpB, hpg⟩ := hB.2 g hg𝒢
      have hpB' : p ∈ B' := Finset.mem_filter.mpr ⟨hpB, g, hg𝒢, hpg⟩
      refine Set.mem_iUnion.mpr ⟨⟨p, hpB'⟩, ?_⟩
      have hgap : ∀ x ∈ Ω_supp, |g x - rep ⟨p, hpB'⟩ x| ≤ t / 4 := fun x hx ↦ by
        have := (hB.1 p hpB).sub_le hx; have := hpg x hx; have := hrep_br ⟨p, hpB'⟩ x hx
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hemp_diff : empiricalExpectation (fun i ↦ X i ω) g -
          empiricalExpectation (fun i ↦ X i ω) (rep ⟨p, hpB'⟩) ≤ t / 4 := by
        rw [← empiricalExpectation_sub]
        refine (empiricalExpectation_mono (g := fun _ ↦ t / 4) fun i ↦
          (le_abs_self _).trans (hgap (X i ω) (hω_supp i))).trans_eq ?_
        rw [empiricalExpectation_def]
        simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') (t / 4)
      have hint_g := integrable_of_bdd_on_supp h_supp (h𝒢_meas g hg𝒢) (h𝒢_bdd g hg𝒢)
      have hint_r := integrable_of_bdd_on_supp h_supp
        (h𝒢_meas _ (hrep_mem ⟨p, hpB'⟩)) (h𝒢_bdd _ (hrep_mem ⟨p, hpB'⟩))
      have hint_diff : ∫ x, rep ⟨p, hpB'⟩ x ∂P - ∫ x, g x ∂P ≤ t / 4 := by
        rw [← integral_sub hint_r hint_g]
        refine (integral_mono_ae (hint_r.sub hint_g) (integrable_const (t / 4)) ?_).trans_eq
          (by simp)
        filter_upwards [ae_mem_of_compl_null measurable_id Measure.map_id h_supp] with x hx
        exact (le_abs_self _).trans (by simpa [abs_sub_comm] using hgap x hx)
      change t / 2 ≤
        empiricalExpectation (fun i ↦ X i ω) (rep ⟨p, hpB'⟩) - ∫ x, rep ⟨p, hpB'⟩ x ∂P
      linarith
    · push Not at hω_supp; obtain ⟨i, hi⟩ := hω_supp; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
  calc μ.real {ω | ∃ g ∈ 𝒢, t ≤ empiricalExpectation (fun i ↦ X i ω) g - ∫ x, g x ∂P}
      ≤ μ.real E_null + μ.real (⋃ p : B',
          {ω | t / 2 ≤ empiricalExpectation (fun i ↦ X i ω) (rep p) - ∫ x, rep p x ∂P}) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ ∑ p : B', μ.real
          {ω | t / 2 ≤ empiricalExpectation (fun i ↦ X i ω) (rep p) - ∫ x, rep p x ∂P} := by
        rw [measureReal_def, hE_null, ENNReal.toReal_zero, zero_add]
        rw [show (⋃ p : B', {ω | t / 2 ≤ empiricalExpectation (fun i ↦ X i ω) (rep p) -
            ∫ x, rep p x ∂P}) = ⋃ p ∈ (Finset.univ : Finset B'),
            {ω | t / 2 ≤ empiricalExpectation (fun i ↦ X i ω) (rep p) - ∫ x, rep p x ∂P} by simp]
        exact measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _p : B', Real.exp (-(n : ℝ) * (t / 2) ^ 2 / (2 * (v_sq + (2 * M) * (t / 2) / 3))) :=
        Finset.sum_le_sum fun p _ ↦
          measureReal_single_empiricalExpectation_sub_ge_le hn hX_meas h_indep h_law h_supp
            (h𝒢_meas _ (hrep_mem p)) hM hv_sq (by positivity)
            (h𝒢_bdd _ (hrep_mem p)) (h𝒢_var _ (hrep_mem p))
    _ ≤ ((uniformBracketingNumber Ω_supp (t / 4) 𝒢).toNat : ℝ) *
          Real.exp (-(n : ℝ) * (t / 2) ^ 2 / (2 * (v_sq + (2 * M) * (t / 2) / 3))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← hB_toNat]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le B _)
          (Real.exp_nonneg _)

/-- Product-measure specialization of `measureReal_exists_mem_empiricalExpectation_sub_ge_le`
on `(Fin n → α, Measure.pi (fun _ : Fin n ↦ P))`. -/
theorem measureReal_exists_mem_empiricalExpectation_sub_ge_le_pi {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Ω_supp : Set α}
    (h_supp : P Ω_suppᶜ = 0) {𝒢 : Set (α → ℝ)} (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    {M v_sq t : ℝ} (hM : 0 < M) (hv_sq : 0 < v_sq) (ht : 0 < t)
    (h𝒢_bdd : ∀ g ∈ 𝒢, ∀ x ∈ Ω_supp, |g x| ≤ M)
    (h𝒢_var : ∀ g ∈ 𝒢, ∫ x, (g x) ^ 2 ∂P ≤ v_sq)
    (h_cov_lt : uniformBracketingNumber Ω_supp (t / 4) 𝒢 < ⊤) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | ∃ g ∈ 𝒢, t ≤ empiricalExpectation x g - ∫ z, g z ∂P} ≤
      ((uniformBracketingNumber Ω_supp (t / 4) 𝒢).toNat : ℝ) *
        Real.exp (-(n : ℝ) * (t / 2) ^ 2 / (2 * (v_sq + (2 * M) * (t / 2) / 3))) :=
  measureReal_exists_mem_empiricalExpectation_sub_ge_le hn (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq)
    h_supp h𝒢_meas hM hv_sq ht h𝒢_bdd h𝒢_var h_cov_lt

end BracketingBernstein

/-! ### 5. Shen–Wong Convergence Rate Theorem for Sieve Extremum Estimators -/

section SieveMLE

/-- **Finite-sample dyadic-shell peeling bound for sieve extremum / maximum likelihood
estimators** (Shen & Wong, 1994, Theorem 1). -/
theorem measureReal_dist_sieveMaximizer_ge_le {α Ω_prob Θ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω_prob] {P : Measure α} {μ : Measure Ω_prob}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω_prob → α} (hX_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (h_law : ∀ i, μ.map (X i) = P)
    {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0)
    (d : Θ → Θ → ℝ) (θ₀ : Θ) (Θ_n : Set Θ) (hd_nonneg : ∀ θ ∈ Θ_n, 0 ≤ d θ θ₀)
    {l : Θ → α → ℝ} (hl_meas₀ : Measurable (l θ₀)) (hl_meas : ∀ θ ∈ Θ_n, Measurable (l θ))
    {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hl_bdd : ∀ θ ∈ Θ_n, ∀ x ∈ Ω_supp, |l θ x - l θ₀ x| ≤ B)
    (h_sep : ∀ θ ∈ Θ_n, c₁ * (d θ θ₀) ^ 2 ≤ ∫ x, (l θ₀ x - l θ x) ∂P)
    (h_var : ∀ θ ∈ Θ_n, ∫ x, (l θ₀ x - l θ x) ^ 2 ∂P ≤ c₂ * (d θ θ₀) ^ 2)
    {π_n : Θ} (hπ_mem : π_n ∈ Θ_n) {η_sq η_d τ_sq : ℝ}
    (hπ_bias : ∫ x, (l θ₀ x - l π_n x) ∂P ≤ η_sq) (hπ_dist : d π_n θ₀ ≤ η_d)
    {θ_hat : Ω_prob → Θ} (hθ_mem : ∀ ω, θ_hat ω ∈ Θ_n)
    (hθ_max : ∀ ω, empiricalExpectation (fun i ↦ X i ω) (l π_n) ≤
      empiricalExpectation (fun i ↦ X i ω) (l (θ_hat ω)) + τ_sq)
    {R : ℝ} (hR : 0 < R) (hR_bias : η_sq + τ_sq ≤ (c₁ / 8) * R ^ 2) (hR_dist : η_d ≤ R)
    (h_cov_lt : ∀ j : ℕ, uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * R) ^ 2)
      ((fun θ ↦ l θ) '' Θ_n) < ⊤)
    {S_tail : ℝ}
    (h_summable : Summable fun j : ℕ ↦
      ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * R) ^ 2)
        ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) *
      Real.exp (-((c₁ / 16) ^ 2 / (2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3))) *
        (n : ℝ) * (2 ^ (j + 1) * R) ^ 2))
    (h_sum_le : (∑' j : ℕ,
      ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * R) ^ 2)
        ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) *
      Real.exp (-((c₁ / 16) ^ 2 / (2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3))) *
        (n : ℝ) * (2 ^ (j + 1) * R) ^ 2)) ≤ S_tail) :
    μ.real {ω | R ≤ d (θ_hat ω) θ₀} ≤ S_tail := by
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hP_prob := isProbabilityMeasure_of_map (hX_meas ⟨0, hn⟩) (h_law ⟨0, hn⟩)
  let S_shell : ℕ → Set Θ := fun j ↦ {θ ∈ Θ_n | 2 ^ j * R ≤ d θ θ₀ ∧ d θ θ₀ < 2 ^ (j + 1) * R}
  have h_part : {ω | R ≤ d (θ_hat ω) θ₀} ⊆ ⋃ j : ℕ, {ω | θ_hat ω ∈ S_shell j} := fun ω hω ↦ by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * R) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const hR
    obtain ⟨m₀, hm₀⟩ := (tendsto_atTop.mp hpow (d (θ_hat ω) θ₀ + 1)).exists
    have hex : ∃ m : ℕ, d (θ_hat ω) θ₀ < (2 : ℝ) ^ (m + 1) * R := ⟨m₀, by linarith⟩
    let j := Nat.find hex
    have hj_ge : (2 : ℝ) ^ j * R ≤ d (θ_hat ω) θ₀ := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos; · simpa [hj0] using hω
      have hmin := not_lt.mp (Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one))
      rwa [show j - 1 + 1 = j by omega] at hmin
    exact Set.mem_iUnion.mpr ⟨j, hθ_mem ω, hj_ge, Nat.find_spec hex⟩
  let c₃ : ℝ := (c₁ / 16) ^ 2 / (2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3))
  let term : ℕ → ℝ := fun j ↦
    ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * R) ^ 2)
      ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) *
    Real.exp (-c₃ * (n : ℝ) * (2 ^ (j + 1) * R) ^ 2)
  have h_shell_le : ∀ j : ℕ, μ.real {ω | θ_hat ω ∈ S_shell j} ≤ term j := fun j ↦ by
    let r_j : ℝ := 2 ^ (j + 1) * R; have hr_j : 0 < r_j := by dsimp [r_j]; positivity
    have hR_le_rj : R ≤ r_j := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num); dsimp [r_j]; nlinarith
    let g : Θ → α → ℝ := fun θ x ↦ l θ x - l π_n x; let 𝒢_j : Set (α → ℝ) := g '' S_shell j
    let t_j : ℝ := (c₁ / 8) * r_j ^ 2; have ht_j : 0 < t_j := by dsimp [t_j]; positivity
    have h_shell_sub : {ω | θ_hat ω ∈ S_shell j} ⊆
        {ω | ∃ f ∈ 𝒢_j, t_j ≤ empiricalExpectation (fun i ↦ X i ω) f - ∫ x, f x ∂P} := by
      intro ω ⟨hω_Θ, hω_ge, hω_lt⟩
      refine ⟨g (θ_hat ω), mem_image_of_mem g ⟨hω_Θ, hω_ge, hω_lt⟩, ?_⟩
      have h_int1 : Integrable (fun x ↦ l (θ_hat ω) x - l θ₀ x) P :=
        integrable_of_bdd_on_supp h_supp ((hl_meas _ hω_Θ).sub hl_meas₀) (hl_bdd _ hω_Θ)
      have h_int2 : Integrable (fun x ↦ l θ₀ x - l π_n x) P :=
        integrable_of_bdd_on_supp h_supp (hl_meas₀.sub (hl_meas _ hπ_mem))
          fun x hx ↦ by simpa [abs_sub_comm] using hl_bdd π_n hπ_mem x hx
      have hg_int_eq : ∫ x, g (θ_hat ω) x ∂P =
          -∫ x, (l θ₀ x - l (θ_hat ω) x) ∂P + ∫ x, (l θ₀ x - l π_n x) ∂P := by
        rw [show g (θ_hat ω) = fun x ↦ (l (θ_hat ω) x - l θ₀ x) + (l θ₀ x - l π_n x) by
          ext; dsimp [g]; ring, integral_add h_int1 h_int2,
          show (fun x ↦ l (θ_hat ω) x - l θ₀ x) = fun x ↦ -(l θ₀ x - l (θ_hat ω) x) by
            ext; ring, integral_neg]
      have hd_sq_ge : (r_j / 2) ^ 2 ≤ (d (θ_hat ω) θ₀) ^ 2 := by
        rw [show r_j / 2 = 2 ^ j * R by dsimp [r_j]; rw [pow_succ]; ring]
        exact sq_le_sq' (by linarith [show 0 ≤ (2 : ℝ) ^ j * R by positivity]) hω_ge
      have hpop_le : ∫ x, g (θ_hat ω) x ∂P ≤ -(c₁ / 4) * r_j ^ 2 + η_sq := by
        rw [hg_int_eq]; have := h_sep _ hω_Θ
        have : (c₁ / 4) * r_j ^ 2 ≤ c₁ * (d (θ_hat ω) θ₀) ^ 2 :=
          (show (c₁ / 4) * r_j ^ 2 = c₁ * (r_j / 2) ^ 2 by ring) ▸
            mul_le_mul_of_nonneg_left hd_sq_ge hc₁.le
        linarith [hπ_bias]
      have hemp_ge : -τ_sq ≤ empiricalExpectation (fun i ↦ X i ω) (g (θ_hat ω)) := by
        rw [empiricalExpectation_sub]; linarith [hθ_max ω]
      have hbias_rj : η_sq + τ_sq ≤ (c₁ / 8) * r_j ^ 2 := hR_bias.trans
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hR_le_rj) (by positivity))
      change t_j ≤ empiricalExpectation (fun i ↦ X i ω) (g (θ_hat ω)) - ∫ x, g (θ_hat ω) x ∂P
      dsimp [t_j]; linarith
    have h𝒢_meas : ∀ f ∈ 𝒢_j, Measurable f := by
      rintro _ ⟨θ, hθS, rfl⟩; exact (hl_meas θ hθS.1).sub (hl_meas π_n hπ_mem)
    have h𝒢_bdd : ∀ f ∈ 𝒢_j, ∀ x ∈ Ω_supp, |f x| ≤ 2 * B := by
      rintro _ ⟨θ, hθS, rfl⟩ x hx
      calc |l θ x - l π_n x| = |(l θ x - l θ₀ x) - (l π_n x - l θ₀ x)| := by ring_nf
        _ ≤ |l θ x - l θ₀ x| + |l π_n x - l θ₀ x| := abs_sub _ _
        _ ≤ B + B := add_le_add (hl_bdd θ hθS.1 x hx) (hl_bdd π_n hπ_mem x hx)
        _ = 2 * B := (two_mul B).symm
    have h𝒢_var : ∀ f ∈ 𝒢_j, ∫ x, (f x) ^ 2 ∂P ≤ 4 * c₂ * r_j ^ 2 := by
      rintro _ ⟨θ, hθS, rfl⟩
      have h_int1 : Integrable (fun x ↦ (l θ₀ x - l θ x) ^ 2) P :=
        integrable_sq_of_bdd_on_supp h_supp (hl_meas₀.sub (hl_meas θ hθS.1))
          fun x hx ↦ by simpa [abs_sub_comm] using hl_bdd θ hθS.1 x hx
      have h_int2 : Integrable (fun x ↦ (l θ₀ x - l π_n x) ^ 2) P :=
        integrable_sq_of_bdd_on_supp h_supp (hl_meas₀.sub (hl_meas π_n hπ_mem))
          fun x hx ↦ by simpa [abs_sub_comm] using hl_bdd π_n hπ_mem x hx
      have h_int_g : Integrable (fun x ↦ (g θ x) ^ 2) P :=
        integrable_sq_of_bdd_on_supp h_supp ((hl_meas θ hθS.1).sub (hl_meas π_n hπ_mem))
          (h𝒢_bdd (g θ) (mem_image_of_mem g hθS))
      have hd_θ : (d θ θ₀) ^ 2 ≤ r_j ^ 2 :=
        sq_le_sq' (by linarith [hd_nonneg θ hθS.1, hr_j]) hθS.2.2.le
      have hd_π : (d π_n θ₀) ^ 2 ≤ r_j ^ 2 := sq_le_sq'
        (by linarith [hd_nonneg π_n hπ_mem, hr_j]) (hπ_dist.trans (hR_dist.trans hR_le_rj))
      calc ∫ x, (g θ x) ^ 2 ∂P
          ≤ ∫ x, (2 * (l θ₀ x - l θ x) ^ 2 + 2 * (l θ₀ x - l π_n x) ^ 2) ∂P :=
            integral_mono h_int_g ((h_int1.const_mul 2).add (h_int2.const_mul 2)) fun x ↦ by
              dsimp [g]; nlinarith [sq_nonneg ((l θ₀ x - l θ x) + (l θ₀ x - l π_n x))]
        _ = 2 * ∫ x, (l θ₀ x - l θ x) ^ 2 ∂P + 2 * ∫ x, (l θ₀ x - l π_n x) ^ 2 ∂P := by
            rw [integral_add (h_int1.const_mul 2) (h_int2.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (c₂ * (d θ θ₀) ^ 2) + 2 * (c₂ * (d π_n θ₀) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (h_var θ hθS.1) zero_le_two)
              (mul_le_mul_of_nonneg_left (h_var π_n hπ_mem) zero_le_two)
        _ ≤ 2 * (c₂ * r_j ^ 2) + 2 * (c₂ * r_j ^ 2) := by gcongr
        _ = 4 * c₂ * r_j ^ 2 := by ring
    have hcov_le : uniformBracketingNumber Ω_supp (t_j / 4) 𝒢_j ≤
        uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * R) ^ 2)
          ((fun θ ↦ l θ) '' Θ_n) := by
      rw [show t_j / 4 = (c₁ / 32) * (2 ^ (j + 1) * R) ^ 2 by dsimp [t_j, r_j]; ring]
      exact (uniformBracketingNumber_mono_set Ω_supp _
        (by rintro _ ⟨θ, hθS, rfl⟩; exact ⟨l θ, mem_image_of_mem _ hθS.1, rfl⟩)).trans_eq
        (uniformBracketingNumber_image_sub Ω_supp _ _ (l π_n))
    have htoNat_le : ((uniformBracketingNumber Ω_supp (t_j / 4) 𝒢_j).toNat : ℝ) ≤
        ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * R) ^ 2)
          ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) := by
      exact_mod_cast (ENat.toNat_le_toNat hcov_le (h_cov_lt j).ne)
    have hexp_eq :
        -(n : ℝ) * (t_j / 2) ^ 2 / (2 * (4 * c₂ * r_j ^ 2 + (2 * (2 * B)) * (t_j / 2) / 3)) =
          -c₃ * (n : ℝ) * (2 ^ (j + 1) * R) ^ 2 := by
      have hr2_ne : r_j ^ 2 ≠ 0 := (sq_pos_of_pos hr_j).ne'
      have hden_ne : 2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3) ≠ 0 := by positivity
      dsimp only [t_j, c₃, r_j]; field_simp [hr2_ne, hden_ne]; ring
    exact (measureReal_mono h_shell_sub).trans
      ((measureReal_exists_mem_empiricalExpectation_sub_ge_le hn hX_meas h_indep h_law h_supp
        h𝒢_meas (by positivity) (by positivity) ht_j h𝒢_bdd h𝒢_var
        (hcov_le.trans_lt (h_cov_lt j))).trans
        (by rw [hexp_eq]; exact mul_le_mul_of_nonneg_right htoNat_le (Real.exp_nonneg _)))
  have hterm_nn : ∀ j : ℕ, 0 ≤ term j := fun j ↦ by dsimp [term]; positivity
  have hmeas_union : μ {ω | R ≤ d (θ_hat ω) θ₀} ≤ ∑' j : ℕ, ENNReal.ofReal (term j) :=
    (measure_mono h_part).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (h_shell_le j)))
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn h_summable] at hmeas_union; rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmeas_union).trans
    ((ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)).le.trans h_sum_le)

/-- **Asymptotic $O_P(r_n)$ convergence rate theorem for sieve extremum estimators** (Shen &
Wong, 1994, Theorem 1, general bracketing form). -/
theorem isBigOInProbability_sieveMaximizer {ι : Type*} {α Θ : Type*} [MeasurableSpace α]
    {Ω_prob : ι → Type*} [∀ k, MeasurableSpace (Ω_prob k)]
    {P : Measure α} {μ : ∀ k, Measure (Ω_prob k)}
    {n : ι → ℕ} (hn : ∀ k, 0 < n k) {X : ∀ k, Fin (n k) → Ω_prob k → α}
    (hX_meas : ∀ k i, Measurable (X k i)) (h_indep : ∀ k, iIndepFun (X k) (μ k))
    (h_law : ∀ k i, (μ k).map (X k i) = P)
    {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0)
    (d : Θ → Θ → ℝ) (θ₀ : Θ) (Θ_n : ι → Set Θ) (hd_nonneg : ∀ k, ∀ θ ∈ Θ_n k, 0 ≤ d θ θ₀)
    {l : ι → Θ → α → ℝ} (hl_meas₀ : ∀ k, Measurable (l k θ₀))
    (hl_meas : ∀ k, ∀ θ ∈ Θ_n k, Measurable (l k θ))
    {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hl_bdd : ∀ k, ∀ θ ∈ Θ_n k, ∀ x ∈ Ω_supp, |l k θ x - l k θ₀ x| ≤ B)
    (h_sep : ∀ k, ∀ θ ∈ Θ_n k, c₁ * (d θ θ₀) ^ 2 ≤ ∫ x, (l k θ₀ x - l k θ x) ∂P)
    (h_var : ∀ k, ∀ θ ∈ Θ_n k, ∫ x, (l k θ₀ x - l k θ x) ^ 2 ∂P ≤ c₂ * (d θ θ₀) ^ 2)
    {π_n : ι → Θ} (hπ_mem : ∀ k, π_n k ∈ Θ_n k) {η_sq η_d τ_sq : ι → ℝ}
    (hπ_bias : ∀ k, ∫ x, (l k θ₀ x - l k (π_n k) x) ∂P ≤ η_sq k)
    (hπ_dist : ∀ k, d (π_n k) θ₀ ≤ η_d k)
    {θ_hat : ∀ k, Ω_prob k → Θ} (hθ_mem : ∀ k ω, θ_hat k ω ∈ Θ_n k)
    (hθ_max : ∀ k ω, empiricalExpectation (fun i ↦ X k i ω) (l k (π_n k)) ≤
      empiricalExpectation (fun i ↦ X k i ω) (l k (θ_hat k ω)) + τ_sq k)
    {r : ι → ℝ} (hr : ∀ k, 0 < r k)
    (hr_bias : ∀ k, η_sq k + τ_sq k ≤ (r k) ^ 2) (hr_dist : ∀ k, η_d k ≤ r k)
    (h_tail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ 1 ≤ (c₁ / 8) * M ^ 2 ∧
      (∀ (k : ι) (j : ℕ),
        uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * (M * r k)) ^ 2)
          ((fun θ ↦ l k θ) '' Θ_n k) < ⊤) ∧
      ∀ k, ∃ S_tail : ℝ,
        (Summable fun j : ℕ ↦
          ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * (M * r k)) ^ 2)
            ((fun θ ↦ l k θ) '' Θ_n k)).toNat : ℝ) *
          Real.exp (-((c₁ / 16) ^ 2 / (2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3))) *
            (n k : ℝ) * (2 ^ (j + 1) * (M * r k)) ^ 2)) ∧
        (∑' j : ℕ,
          ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * (M * r k)) ^ 2)
            ((fun θ ↦ l k θ) '' Θ_n k)).toNat : ℝ) *
          Real.exp (-((c₁ / 16) ^ 2 / (2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3))) *
            (n k : ℝ) * (2 ^ (j + 1) * (M * r k)) ^ 2)) ≤ S_tail ∧ S_tail ≤ ε) :
    IsBigOInProbability μ (fun k ω ↦ d (θ_hat k ω) θ₀) r := by
  have : ∀ k, IsFiniteMeasure (μ k) := fun k ↦
    have := (h_indep k).isProbabilityMeasure; inferInstance
  refine isBigOInProbability_of_tail_le fun ε hε ↦ ?_
  obtain ⟨M, hM1, hMc1, hcov, hsum⟩ := h_tail ε hε; refine ⟨M, by linarith, fun k ↦ ?_⟩
  obtain ⟨S_tail, h_summable, h_sum_le, hS_ε⟩ := hsum k
  have hR_bias : η_sq k + τ_sq k ≤ (c₁ / 8) * (M * r k) ^ 2 :=
    (hr_bias k).trans ((one_mul _).symm.le.trans
      ((mul_le_mul_of_nonneg_right hMc1 (sq_nonneg _)).trans_eq (by ring)))
  have hR_dist : η_d k ≤ M * r k :=
    (hr_dist k).trans ((one_mul (r k)).symm.le.trans (mul_le_mul_of_nonneg_right hM1 (hr k).le))
  rw [show {ω | M * |r k| ≤ |d (θ_hat k ω) θ₀|} = {ω | M * r k ≤ d (θ_hat k ω) θ₀} by
    ext ω; simp only [Set.mem_ofPred_eq, abs_of_pos (hr k),
      abs_of_nonneg (hd_nonneg k (θ_hat k ω) (hθ_mem k ω))]]
  exact (measureReal_dist_sieveMaximizer_ge_le (hn k) (hX_meas k) (h_indep k) (h_law k)
    h_supp d θ₀ (Θ_n k) (hd_nonneg k) (hl_meas₀ k) (hl_meas k) hB hc₁ hc₂ (hl_bdd k)
    (h_sep k) (h_var k) (hπ_mem k) (hπ_bias k) (hπ_dist k)
    (hθ_mem k) (hθ_max k) (mul_pos (by linarith) (hr k)) hR_bias hR_dist
    (hcov k) h_summable h_sum_le).trans hS_ε

private lemma four_pow_succ_ge (j : ℕ) : 4 * ((j : ℝ) + 1) ≤ (4 : ℝ) ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ' 4 (j + 1)]; push_cast at ih ⊢; linarith

private lemma exp_arg_shell_le (j : ℕ) {c₃ C_log M x : ℝ} (hc₃ : 0 < c₃)
    (hMc3 : 2 * C_log ≤ c₃ * M ^ 2) (hx : 2 / 3 ≤ x) :
    Real.exp (C_log * x) * Real.exp (-c₃ * x * (2 ^ (j + 1) * M) ^ 2) ≤
      (Real.exp (-((2 * c₃ * M ^ 2) * (2 / 3)))) ^ (j + 1) := by
  have h4pow : ((2 : ℝ) ^ (j + 1)) ^ 2 = (4 : ℝ) ^ (j + 1) := by
    rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
  have hc3M2_nn : 0 ≤ c₃ * M ^ 2 := mul_nonneg hc₃.le (sq_nonneg M)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 : 4 * ((j : ℝ) + 1) * (c₃ * M ^ 2) ≤ c₃ * (4 : ℝ) ^ (j + 1) * M ^ 2 :=
    (mul_le_mul_of_nonneg_right (four_pow_succ_ge j) hc3M2_nn).trans_eq (by ring)
  have hcoef : 2 * ((j : ℝ) + 1) * (c₃ * M ^ 2) ≤ c₃ * (4 : ℝ) ^ (j + 1) * M ^ 2 - C_log := by
    nlinarith
  have hcoef_nn : 0 ≤ c₃ * (4 : ℝ) ^ (j + 1) * M ^ 2 - C_log := by
    have : 0 ≤ 2 * ((j : ℝ) + 1) * (c₃ * M ^ 2) := mul_nonneg (by positivity) hc3M2_nn; linarith
  rw [← Real.exp_add, ← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
  have hlhs : C_log * x + -c₃ * x * ((2 : ℝ) ^ (j + 1) * M) ^ 2 =
      -((c₃ * (4 : ℝ) ^ (j + 1) * M ^ 2 - C_log) * x) := by
    calc C_log * x + -c₃ * x * ((2 : ℝ) ^ (j + 1) * M) ^ 2
        = C_log * x - c₃ * x * (((2 : ℝ) ^ (j + 1)) ^ 2 * M ^ 2) := by ring
      _ = -((c₃ * (4 : ℝ) ^ (j + 1) * M ^ 2 - C_log) * x) := by rw [h4pow]; ring
  rw [hlhs, show ((j + 1 : ℕ) : ℝ) * -((2 * c₃ * M ^ 2) * (2 / 3)) =
    -(2 * ((j : ℝ) + 1) * (c₃ * M ^ 2) * (2 / 3)) by push_cast; ring]; nlinarith

/-- **Logarithmic $L^\infty$-bracketing entropy convergence rate theorem for sieve extremum
estimators** (Shen & Wong, 1994, Theorem 1). -/
theorem isBigOInProbability_sieveMaximizer_of_log_bracketing {ι : Type*} {α Θ : Type*}
    [MeasurableSpace α] {Ω_prob : ι → Type*} [∀ k, MeasurableSpace (Ω_prob k)]
    {P : Measure α} {μ : ∀ k, Measure (Ω_prob k)}
    {n : ι → ℕ} (hn : ∀ k, 0 < n k) {X : ∀ k, Fin (n k) → Ω_prob k → α}
    (hX_meas : ∀ k i, Measurable (X k i)) (h_indep : ∀ k, iIndepFun (X k) (μ k))
    (h_law : ∀ k i, (μ k).map (X k i) = P)
    {Ω_supp : Set α} (h_supp : P Ω_suppᶜ = 0)
    (d : Θ → Θ → ℝ) (θ₀ : Θ) (Θ_n : ι → Set Θ) (hd_nonneg : ∀ k, ∀ θ ∈ Θ_n k, 0 ≤ d θ θ₀)
    {l : ι → Θ → α → ℝ} (hl_meas₀ : ∀ k, Measurable (l k θ₀))
    (hl_meas : ∀ k, ∀ θ ∈ Θ_n k, Measurable (l k θ))
    {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hl_bdd : ∀ k, ∀ θ ∈ Θ_n k, ∀ x ∈ Ω_supp, |l k θ x - l k θ₀ x| ≤ B)
    (h_sep : ∀ k, ∀ θ ∈ Θ_n k, c₁ * (d θ θ₀) ^ 2 ≤ ∫ x, (l k θ₀ x - l k θ x) ∂P)
    (h_var : ∀ k, ∀ θ ∈ Θ_n k, ∫ x, (l k θ₀ x - l k θ x) ^ 2 ∂P ≤ c₂ * (d θ θ₀) ^ 2)
    {π_n : ι → Θ} (hπ_mem : ∀ k, π_n k ∈ Θ_n k)
    {η_sq η_d τ_sq : ι → ℝ} (hη_sq : ∀ k, 0 ≤ η_sq k) (hτ_sq : ∀ k, 0 ≤ τ_sq k)
    (hπ_bias : ∀ k, ∫ x, (l k θ₀ x - l k (π_n k) x) ∂P ≤ η_sq k)
    (hπ_dist : ∀ k, d (π_n k) θ₀ ≤ η_d k)
    {θ_hat : ∀ k, Ω_prob k → Θ} (hθ_mem : ∀ k ω, θ_hat k ω ∈ Θ_n k)
    (hθ_max : ∀ k ω, empiricalExpectation (fun i ↦ X k i ω) (l k (π_n k)) ≤
      empiricalExpectation (fun i ↦ X k i ω) (l k (θ_hat k ω)) + τ_sq k)
    {V : ι → ℝ} (hV : ∀ k, 1 ≤ V k) {C_ent K : ℝ} (hC_ent : 0 < C_ent) (hK : 0 < K)
    (h_cov_lt : ∀ k, ∀ δ > 0,
      uniformBracketingNumber Ω_supp δ ((fun θ ↦ l k θ) '' Θ_n k) < ⊤)
    (h_ent : ∀ k, ∀ δ > 0,
      Real.log ((uniformBracketingNumber Ω_supp δ ((fun θ ↦ l k θ) '' Θ_n k)).toNat : ℝ) ≤
        V k * Real.log (C_ent / δ + 2))
    (hr_poly : ∀ k, ((n k : ℝ) + 2) ^ (-K) ≤
      max (Real.sqrt (η_sq k + τ_sq k))
        (max (η_d k) (Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ))))) :
    IsBigOInProbability μ (fun k ω ↦ d (θ_hat k ω) θ₀)
      (fun k ↦ max (Real.sqrt (η_sq k + τ_sq k))
        (max (η_d k) (Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ))))) := by
  let r : ι → ℝ := fun k ↦ max (Real.sqrt (η_sq k + τ_sq k))
    (max (η_d k) (Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ))))
  have hlog_ge : ∀ k, (2 : ℝ) / 3 ≤ Real.log ((n k : ℝ) + 2) := fun k ↦
    (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)] :
      (2 : ℝ) / 3 ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by linarith [Nat.one_le_cast (α := ℝ).mpr (hn k)]))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn k)
    have hV_pos : 0 < V k := by linarith [hV k]
    have hlog_pos : 0 < Real.log ((n k : ℝ) + 2) := by linarith [hlog_ge k]
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hr_bias : ∀ k, η_sq k + τ_sq k ≤ (r k) ^ 2 := fun k ↦
    (Real.sq_sqrt (add_nonneg (hη_sq k) (hτ_sq k))).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (η_sq k + τ_sq k), hr_pos k]) (le_max_left _ _))
  have hr_dist : ∀ k, η_d k ≤ r k := fun k ↦ (le_max_left _ _).trans (le_max_right _ _)
  have hr_ent : ∀ k, V k * Real.log ((n k : ℝ) + 2) ≤ (n k : ℝ) * (r k) ^ 2 := fun k ↦ by
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn k)
    have hV_pos : 0 < V k := by linarith [hV k]
    have hlog_pos : 0 < Real.log ((n k : ℝ) + 2) := by linarith [hlog_ge k]
    have hsq_nn := Real.sqrt_nonneg (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ))
    exact ((div_le_iff₀ hn_pos).mp ((Real.sq_sqrt (by positivity)).symm.trans_le
      (sq_le_sq' (by linarith [hsq_nn, hr_pos k])
        ((le_max_right _ _).trans (le_max_right _ _))))).trans_eq (mul_comm _ _)
  let c₃ : ℝ := (c₁ / 16) ^ 2 / (2 * (4 * c₂ + 4 * B * (c₁ / 16) / 3))
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  let A : ℝ := max (32 * C_ent / c₁ + 2) 1; have hA1 : 1 ≤ A := le_max_right _ _
  let C_log : ℝ := (3 / 2) * (Real.log A + 2 * K)
  have hC_log : 0 < C_log :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (Real.log_nonneg hA1) (mul_pos two_pos hK))
  refine isBigOInProbability_sieveMaximizer hn hX_meas h_indep h_law h_supp d θ₀ Θ_n hd_nonneg
    hl_meas₀ hl_meas hB hc₁ hc₂ hl_bdd h_sep h_var hπ_mem hπ_bias hπ_dist
    hθ_mem hθ_max hr_pos hr_bias hr_dist fun ε hε ↦ ?_
  let M : ℝ := max 1 (max (Real.sqrt (8 / c₁))
    (max (Real.sqrt (2 * C_log / c₃)) (Real.sqrt (3 * Real.log (2 / ε + 2) / (4 * c₃)))))
  have hM1 : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMc1 : 1 ≤ (c₁ / 8) * M ^ 2 := (by field_simp [hc₁.ne'] : (1 : ℝ) = (c₁ / 8) * (8 / c₁))
    |>.trans_le (mul_le_mul_of_nonneg_left ((Real.sq_sqrt (by positivity)).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (8 / c₁)])
        ((le_max_left _ _).trans (le_max_right _ _)))) (by positivity))
  have hMc3_log : 2 * C_log ≤ c₃ * M ^ 2 := (div_le_iff₀' hc₃).mp
    ((Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le hC_log.le) hc₃.le)).symm.trans_le
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * C_log / c₃)])
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))
  have hMc3_eps : 3 * Real.log (2 / ε + 2) ≤ 4 * c₃ * M ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (2 / ε + 2) := Real.log_nonneg (by linarith [div_pos two_pos hε])
    have hc3_4 : 0 < 4 * c₃ := mul_pos (by norm_num) hc₃
    exact (div_le_iff₀' hc3_4).mp
      ((Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hlog_nn) hc3_4.le)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (3 * Real.log (2 / ε + 2) / (4 * c₃))])
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))
  refine ⟨M, hM1, hMc1, fun k j ↦ h_cov_lt k _ (mul_pos (by positivity)
    (sq_pos_of_pos (mul_pos (by positivity) (mul_pos hM_pos (hr_pos k))))), fun k ↦ ?_⟩
  let q : ℝ := Real.exp (-((2 * c₃ * M ^ 2) * (2 / 3))); have hq_nn : 0 ≤ q := Real.exp_nonneg _
  have hq_half : q ≤ 1 / 2 := (Real.exp_le_exp.mpr (neg_le_neg (show Real.log 2 ≤
    (2 * c₃ * M ^ 2) * (2 / 3) by
      have := Real.log_le_log (by norm_num)
        (by linarith [div_pos two_pos hε] : (2 : ℝ) ≤ 2 / ε + 2)
      linarith [hMc3_eps]))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div])
  have hq_lt_one : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  have hterm_le : ∀ j : ℕ,
      ((uniformBracketingNumber Ω_supp ((c₁ / 32) * (2 ^ (j + 1) * (M * r k)) ^ 2)
        ((fun θ ↦ l k θ) '' Θ_n k)).toNat : ℝ) *
      Real.exp (-c₃ * (n k : ℝ) * (2 ^ (j + 1) * (M * r k)) ^ 2) ≤ q ^ (j + 1) := fun j ↦ by
    let δ_j : ℝ := (c₁ / 32) * (2 ^ (j + 1) * (M * r k)) ^ 2
    have hδ_pos : 0 < δ_j := mul_pos (by positivity)
      (sq_pos_of_pos (mul_pos (by positivity) (mul_pos hM_pos (hr_pos k))))
    have h4pow : ((2 : ℝ) ^ (j + 1)) ^ 2 = (4 : ℝ) ^ (j + 1) := by
      rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have hM2_ge : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
    have hδ_ge : (c₁ / 32) * (r k) ^ 2 ≤ δ_j :=
      calc (c₁ / 32) * (r k) ^ 2 = (c₁ / 32) * 1 * 1 * (r k) ^ 2 := by ring
        _ ≤ (c₁ / 32) * (4 : ℝ) ^ (j + 1) * M ^ 2 * (r k) ^ 2 := by gcongr
        _ = δ_j := by dsimp [δ_j]; rw [← h4pow]; ring
    let u_k : ℝ := (n k : ℝ) + 2
    have hu_ge : (3 : ℝ) ≤ u_k := by
      have : (1 : ℝ) ≤ (n k : ℝ) := Nat.one_le_cast.mpr (hn k); dsimp [u_k]; linarith
    have hu_pos : 0 < u_k := by linarith
    have hr2_ge : u_k ^ (-2 * K) ≤ (r k) ^ 2 := by
      rw [show u_k ^ (-2 * K) = (u_k ^ (-K)) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; congr 1; ring]
      exact sq_le_sq' (by linarith [Real.rpow_nonneg hu_pos.le (-K), hr_pos k]) (hr_poly k)
    have harg_le : C_ent / δ_j + 2 ≤ A * u_k ^ (2 * K) := by
      have hdiv1 := div_le_div_of_nonneg_left hC_ent.le
        (mul_pos (by positivity) (sq_pos_of_pos (hr_pos k))) hδ_ge
      have hdiv2 : C_ent / ((c₁ / 32) * (r k) ^ 2) ≤ (32 * C_ent / c₁) * u_k ^ (2 * K) := by
        refine (div_le_div_of_nonneg_left hC_ent.le
          (mul_pos (by positivity) (Real.rpow_pos_of_pos hu_pos _))
          (mul_le_mul_of_nonneg_left hr2_ge (by positivity))).trans_eq ?_
        rw [show -2 * K = -(2 * K) by ring, Real.rpow_neg hu_pos.le]
        field_simp [hc₁.ne', (Real.rpow_pos_of_pos hu_pos (2 * K)).ne']
      have hu2K_ge : (1 : ℝ) ≤ u_k ^ (2 * K) := Real.one_le_rpow (by linarith) (by positivity)
      calc C_ent / δ_j + 2 ≤ (32 * C_ent / c₁) * u_k ^ (2 * K) + 2 * u_k ^ (2 * K) := by nlinarith
        _ = (32 * C_ent / c₁ + 2) * u_k ^ (2 * K) := by ring
        _ ≤ A * u_k ^ (2 * K) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _)
    have hlog_bound : Real.log (C_ent / δ_j + 2) ≤ C_log * Real.log u_k := by
      have h1 := Real.log_le_log (add_pos (div_pos hC_ent hδ_pos) two_pos) harg_le
      rw [Real.log_mul (by linarith : A ≠ 0) (Real.rpow_pos_of_pos hu_pos _).ne',
        Real.log_rpow hu_pos] at h1
      have hlu := hlog_ge k; have hlogA_nn := Real.log_nonneg hA1; dsimp only [C_log]; nlinarith
    have htoNat_le_exp : ((uniformBracketingNumber Ω_supp δ_j
        ((fun θ ↦ l k θ) '' Θ_n k)).toNat : ℝ) ≤ Real.exp (C_log * (n k : ℝ) * (r k) ^ 2) := by
      have h_pos_br : 0 < ((uniformBracketingNumber Ω_supp δ_j
          ((fun θ ↦ l k θ) '' Θ_n k)).toNat : ℝ) := Nat.cast_pos.mpr
        (toNat_pos_of_pos_lt_top (uniformBracketingNumber_pos_iff.mpr
          ⟨l k (π_n k), mem_image_of_mem _ (hπ_mem k)⟩) (h_cov_lt k δ_j hδ_pos))
      exact (Real.exp_log h_pos_br).symm.trans_le
        (Real.exp_le_exp.mpr ((h_ent k δ_j hδ_pos).trans
          ((mul_le_mul_of_nonneg_left hlog_bound (by linarith [hV k])).trans
            (by have := hr_ent k; nlinarith [hC_log]))))
    have hexp_comb := exp_arg_shell_le j hc₃ hMc3_log
      (by have := hr_ent k; nlinarith [hV k, hlog_ge k] : (2 : ℝ) / 3 ≤ (n k : ℝ) * (r k) ^ 2)
    rw [show C_log * ((n k : ℝ) * (r k) ^ 2) = C_log * (n k : ℝ) * (r k) ^ 2 by ring,
      show -c₃ * ((n k : ℝ) * (r k) ^ 2) * ((2 : ℝ) ^ (j + 1) * M) ^ 2 =
        -c₃ * (n k : ℝ) * ((2 : ℝ) ^ (j + 1) * (M * r k)) ^ 2 by ring] at hexp_comb
    exact (mul_le_mul_of_nonneg_right htoNat_le_exp (Real.exp_nonneg _)).trans hexp_comb
  have hgeom_summable : Summable fun j : ℕ ↦ q ^ (j + 1) :=
    (summable_geometric_of_lt_one hq_nn hq_lt_one).mul_left q |>.congr fun j ↦ by rw [pow_succ']
  have h_summable := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) hterm_le hgeom_summable
  have hgeom_tsum : (∑' j : ℕ, q ^ (j + 1)) ≤ ε := by
    have htsum_eq : (∑' j : ℕ, q ^ (j + 1)) = q * (1 - q)⁻¹ := by
      rw [show (fun j : ℕ ↦ q ^ (j + 1)) = fun j : ℕ ↦ q * q ^ j by ext j; rw [pow_succ'],
        tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt_one]
    have hinv : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    have hexp_eps : q ≤ ε / 2 := (Real.exp_le_exp.mpr (neg_le_neg (show Real.log (2 / ε) ≤
      (2 * c₃ * M ^ 2) * (2 / 3) by
        have := Real.log_le_log (div_pos two_pos hε) (by linarith : 2 / ε ≤ 2 / ε + 2)
        linarith [hMc3_eps]))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hε)]; field_simp [hε.ne'])
    nlinarith
  exact ⟨∑' j : ℕ, q ^ (j + 1), h_summable,
    h_summable.tsum_le_tsum hterm_le hgeom_summable, hgeom_tsum⟩

end SieveMLE

/-! ### 6. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Sharpness of closed vs. strict centered uniform brackets**: on any nonempty domain $\Omega$
and nonempty class $\mathcal{F}$, requiring strict inequality $(g(x) + \varepsilon / 2) -
(g(x) - \varepsilon / 2) < \varepsilon$ is unsatisfiable. -/
theorem not_exists_strict_centered_uniformBracket {α : Type*} {Ω : Set α} (hΩ : Ω.Nonempty)
    {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (ε : ℝ) (G : Finset (α → ℝ)) :
    ¬ (∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, (g x + ε / 2) - (g x - ε / 2) < ε) := fun h ↦ by
  obtain ⟨f, hf⟩ := hℱ; obtain ⟨x, hx⟩ := hΩ; obtain ⟨g, _, hlt⟩ := h f hf; linarith [hlt x hx]

/-- **Concrete `[Nontrivial]` parametric sieve convergence witness**: for i.i.d. symmetric
Rademacher observations $X_1, \dots, X_{k+1}$ on $\{-1, 1\}$ with $\ell_\theta(x) = -(x -
\theta)^2$ on $[-1/2, 1/2]$ and $\theta_0 = 0$, the clamped empirical mean achieves
$|\widehat{\theta}_k - \theta_0| = O_P(\sqrt{\log(k + 3) / (k + 1)})$. -/
theorem exists_nontrivial_sieveMLE_witness :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let Ω_supp : Set ℝ := {(-1 : ℝ), 1}; let Θ_n : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)
    let l : ℝ → ℝ → ℝ := fun θ x ↦ -(x - θ) ^ 2
    let θ_hat : ∀ k : ℕ, (Fin (k + 1) → ℝ) → ℝ := fun _ ω ↦
      max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) (empiricalExpectation (fun i ↦ ω i) id))
    Nontrivial ℝ ∧ Θ_n.Nontrivial ∧ IsProbabilityMeasure P ∧ P Ω_suppᶜ = 0 ∧
      (∀ k : ℕ, ∀ ω : Fin (k + 1) → ℝ, θ_hat k ω ∈ Θ_n) ∧
      (∀ k : ℕ, ∀ ω : Fin (k + 1) → ℝ,
        empiricalExpectation (fun i ↦ ω i) (l 0) ≤
          empiricalExpectation (fun i ↦ ω i) (l (θ_hat k ω))) ∧
      IsBigOInProbability (fun k : ℕ ↦ Measure.pi fun _ : Fin (k + 1) ↦ P)
        (fun k ω ↦ |θ_hat k ω - 0|)
        (fun k ↦ Real.sqrt (Real.log (((k + 1 : ℕ) : ℝ) + 2) / ((k + 1 : ℕ) : ℝ))) := by
  intro P Ω_supp Θ_n l θ_hat
  have h_supp : P Ω_suppᶜ = 0 := measure_mono_null
    (show Ω_suppᶜ ⊆ {x | ¬ (x = 1 ∨ x = -1)} from fun _ hx h ↦ hx (h.elim Or.inr Or.inl))
    (ae_iff.mp (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := P) Measure.map_id))
  have hΘ_nt : Θ_n.Nontrivial :=
    ⟨-1 / 2, ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  have hl_meas : ∀ θ : ℝ, Measurable (l θ) := fun _ ↦
    ((measurable_id.sub measurable_const).pow_const 2).neg
  have hl_bdd : ∀ θ ∈ Θ_n, ∀ x ∈ Ω_supp, |l θ x - l 0 x| ≤ 2 := fun θ hθ x hx ↦ by
    have hθ_abs : |θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hx_abs : |x| = 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [show l θ x - l 0 x = 2 * θ * x - θ ^ 2 by dsimp [l]; ring]
    calc |2 * θ * x - θ ^ 2| ≤ |2 * θ * x| + |θ ^ 2| := abs_sub _ _
      _ = 2 * |θ| * |x| + |θ| ^ 2 := by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      _ ≤ 2 := by rw [hx_abs]; nlinarith [abs_nonneg θ]
  have h_sep : ∀ θ ∈ Θ_n, 1 * |θ - 0| ^ 2 ≤ ∫ x, (l 0 x - l θ x) ∂P := fun θ _ ↦ by
    rw [show ∫ x, (l 0 x - l θ x) ∂P = θ ^ 2 by
      rw [TauCeti.Probability.integral_rademacherMeasure]; dsimp [l]; norm_num; ring]
    simp [sq_abs]
  have h_var : ∀ θ ∈ Θ_n, ∫ x, (l 0 x - l θ x) ^ 2 ∂P ≤ 5 * |θ - 0| ^ 2 := fun θ hθ ↦ by
    have : θ ^ 2 ≤ 1 / 4 := by nlinarith [hθ.1, hθ.2]
    rw [show ∫ x, (l 0 x - l θ x) ^ 2 ∂P = θ ^ 4 + 4 * θ ^ 2 by
      rw [TauCeti.Probability.integral_rademacherMeasure]; dsimp [l]; norm_num; ring]
    simp only [sub_zero, sq_abs]; nlinarith [sq_nonneg θ]
  have hlip_l : ∀ θ₁ ∈ Θ_n, ∀ θ₂ ∈ Θ_n, ∀ x ∈ Ω_supp, |l θ₁ x - l θ₂ x| ≤ 3 * |θ₁ - θ₂| := by
    intro θ₁ hθ₁ θ₂ hθ₂ x hx
    have hx_abs : |x| = 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [show l θ₁ x - l θ₂ x = (θ₁ - θ₂) * (2 * x - (θ₁ + θ₂)) by dsimp [l]; ring,
      abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |2 * x - (θ₁ + θ₂)| ≤ |2 * x| + |θ₁ + θ₂| := abs_sub _ _
      _ ≤ 2 * |x| + (|θ₁| + |θ₂|) := by
          rw [abs_mul, abs_of_pos two_pos]; exact add_le_add le_rfl (abs_add_le _ _)
      _ ≤ 3 := by rw [hx_abs]; linarith [abs_le.mpr ⟨by linarith [hθ₁.1], hθ₁.2⟩,
          abs_le.mpr ⟨by linarith [hθ₂.1], hθ₂.2⟩]
  have h_cov_lt : ∀ δ > 0, uniformBracketingNumber Ω_supp δ ((fun θ ↦ l θ) '' Θ_n) < ⊤ :=
    fun δ hδ ↦ (uniformBracketingNumber_Icc_le Ω_supp (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 3) hδ hlip_l).trans_lt (ENat.natCast_lt_top _)
  have h_ent : ∀ δ > 0,
      Real.log ((uniformBracketingNumber Ω_supp δ ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) ≤
        1 * Real.log (3 / δ + 2) := fun δ hδ ↦ by
    have h0 : (uniformBracketingNumber Ω_supp δ ((fun θ ↦ l θ) '' Θ_n)).toNat ≤
        ⌈(3 : ℝ) * (1 / 2 - (-1 / 2)) / δ⌉₊ + 1 := ENat.toNat_le_toNat
      (uniformBracketingNumber_Icc_le Ω_supp (by norm_num) (by norm_num) hδ hlip_l)
      (ENat.natCast_ne_top _)
    have h1 : ((uniformBracketingNumber Ω_supp δ ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) ≤
        (⌈(3 : ℝ) * (1 / 2 - (-1 / 2)) / δ⌉₊ : ℝ) + 1 := by exact_mod_cast h0
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 : ℝ) * (1 / 2 - (-1 / 2)) / δ)
    have hpos : 0 < ((uniformBracketingNumber Ω_supp δ ((fun θ ↦ l θ) '' Θ_n)).toNat : ℝ) :=
      Nat.cast_pos.mpr (toNat_pos_of_pos_lt_top (uniformBracketingNumber_pos_iff.mpr
        ⟨l 0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩) (h_cov_lt δ hδ))
    rw [one_mul]; exact Real.log_le_log hpos
      (by linarith [show (3 : ℝ) * (1 / 2 - (-1 / 2)) / δ = 3 / δ by ring])
  have hθ_mem : ∀ k : ℕ, ∀ ω : Fin (k + 1) → ℝ, θ_hat k ω ∈ Θ_n := fun _ _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hθ_max : ∀ k : ℕ, ∀ ω : Fin (k + 1) → ℝ,
      empiricalExpectation (fun i ↦ ω i) (l 0) ≤
        empiricalExpectation (fun i ↦ ω i) (l (θ_hat k ω)) := fun k ω ↦ by
    let m : ℝ := empiricalExpectation (fun i ↦ ω i) id
    have hdiff : ∀ θ : ℝ, empiricalExpectation (fun i ↦ ω i) (l θ) -
        empiricalExpectation (fun i ↦ ω i) (l 0) = 2 * θ * m - θ ^ 2 := fun θ ↦ by
      simp only [empiricalExpectation_def, Fintype.card_fin, l, m, id_eq]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsum : ∑ i : Fin (k + 1), (-(ω i - θ) ^ 2 - -(ω i - 0) ^ 2) =
          2 * θ * (∑ i : Fin (k + 1), ω i) - ((k + 1 : ℕ) : ℝ) * θ ^ 2 := by
        simp_rw [show ∀ i : Fin (k + 1), -(ω i - θ) ^ 2 - -(ω i - 0) ^ 2 =
          2 * θ * ω i - θ ^ 2 by intro; ring, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
    have hval : 0 ≤ 2 * (θ_hat k ω) * m - (θ_hat k ω) ^ 2 := by
      dsimp only [θ_hat, m]; rcases le_total m (1 / 2 : ℝ) with hm_le | hm_gt
      · rw [min_eq_right hm_le]; rcases le_total (-1 / 2 : ℝ) m with hm_ge | hm_lt
        · rw [max_eq_right hm_ge]; nlinarith [sq_nonneg m]
        · rw [max_eq_left hm_lt]; linarith
      · rw [min_eq_left hm_gt, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]; linarith
    linarith [hdiff (θ_hat k ω)]
  have hrate := isBigOInProbability_sieveMaximizer_of_log_bracketing
    (n := fun k : ℕ ↦ k + 1) (fun k ↦ Nat.succ_pos k) (fun _ i ↦ measurable_pi_apply i)
    (fun k ↦ iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ P) fun _ ↦ aemeasurable_id)
    (fun k i ↦ (measurePreserving_eval (fun _ : Fin (k + 1) ↦ P) i).map_eq)
    h_supp (fun a b ↦ |a - b|) 0 (fun _ ↦ Θ_n) (fun _ _ _ ↦ abs_nonneg _)
    (fun _ ↦ hl_meas 0) (fun _ θ _ ↦ hl_meas θ)
    (B := 2) (c₁ := 1) (c₂ := 5) zero_lt_two zero_lt_one (by norm_num)
    (fun _ ↦ hl_bdd) (fun _ ↦ h_sep) (fun _ ↦ h_var)
    (π_n := fun _ ↦ 0) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (η_sq := fun _ ↦ 0) (η_d := fun _ ↦ 0) (τ_sq := fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    hθ_mem (fun k ω ↦ by simpa using hθ_max k ω)
    (V := fun _ ↦ 1) (fun _ ↦ le_rfl) (C_ent := 3) (K := 2) (by norm_num) (by norm_num)
    (fun _ ↦ h_cov_lt) (fun _ ↦ h_ent) (fun k ↦ by
      let u : ℝ := ((k + 1 : ℕ) : ℝ) + 2
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      have hu3 : (3 : ℝ) ≤ u := by dsimp [u]; linarith
      have hlogu : (2 : ℝ) / 3 ≤ Real.log u :=
        (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)] :
          (2 : ℝ) / 3 ≤ Real.log 3).trans (Real.log_le_log (by norm_num) hu3)
      have hsq_le : (u⁻¹) ^ 2 ≤ 1 * Real.log u / ((k + 1 : ℕ) : ℝ) := by
        rw [one_mul, inv_pow, ← one_div,
          div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < u)) (by linarith)]
        have : 3 * ((k + 1 : ℕ) : ℝ) ≤ 2 * u ^ 2 := by dsimp [u]; nlinarith
        nlinarith
      have hsqrt_ge : u ^ (-2 : ℝ) ≤ Real.sqrt (1 * Real.log u / ((k + 1 : ℕ) : ℝ)) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, ← inv_pow]
        have huinv_nn : 0 ≤ u⁻¹ := inv_nonneg.mpr (by linarith)
        have huinv_le1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h4_le_2 : ((u⁻¹) ^ 2) ^ 2 ≤ (u⁻¹) ^ 2 := by
          rw [sq]; exact (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans_eq
            (one_mul _)
        exact (Real.sqrt_sq (sq_nonneg (u⁻¹))).symm.trans_le
          (Real.sqrt_le_sqrt (h4_le_2.trans hsq_le))
      exact hsqrt_ge.trans ((le_max_right _ _).trans (le_max_right _ _)))
  rw [show (fun k : ℕ ↦ max (Real.sqrt (0 + 0))
      (max (0 : ℝ) (Real.sqrt (1 * Real.log (((k + 1 : ℕ) : ℝ) + 2) / ((k + 1 : ℕ) : ℝ))))) =
      fun k : ℕ ↦ Real.sqrt (Real.log (((k + 1 : ℕ) : ℝ) + 2) / ((k + 1 : ℕ) : ℝ)) by
    ext k; simp] at hrate
  exact ⟨inferInstance, hΘ_nt, inferInstance, h_supp, hθ_mem, hθ_max, hrate⟩

end Witnesses

end ProbabilityTheory
