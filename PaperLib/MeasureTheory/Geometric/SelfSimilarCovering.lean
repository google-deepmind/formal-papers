module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.KonigLemma

/-!
# Self-Similar Coverings and Hausdorff Dimension Bounds

Set-to-set infimum distance, self-similar coverings, strictly nested self-similar structures, and
weighted, unweighted, and Cartesian-product Hausdorff measure and Hausdorff dimension bounds in
general metric spaces.

Given an index type $J$, a transition map $\sigma : J \to \mathcal{P}(J)$, and a family of subsets
$B : J \to \mathcal{P}(X)$ in a metric space $X$:
- **Upper bound**: When $J$ is countable, $(B, \sigma)$ forms a self-similar covering of $S$, and
  finite extended weights $r : J \to [0, \infty]$ satisfy $\mathrm{ediam}(B(\alpha)) \le r(\alpha)$
  and $\sum_{\beta \in \sigma(\alpha)} r(\beta)^s \le r(\alpha)^s$ for $s > 0$, prefix-free
  stopping cuts along minimal small-diameter paths yield $\dim_{\mathrm{H}}(S) \le s$.
- **Weighted and unweighted lower bounds**: When $(B, \sigma)$ is strictly nested with compact
  nonempty pieces, every admissible sequence eventually enters a good index set $J_0$, and on $J_0$
  each child $\beta \in \sigma(\alpha)$ has at most $c$ distinct siblings within distance
  $\rho(\alpha)\,\mathrm{diam}(B(\alpha))$ while
  $(c + 1)(\rho(\alpha)\,\mathrm{diam}(B(\alpha)))^s \le
  \sum_{\beta \in \sigma(\alpha)} (\rho(\beta)\,\mathrm{diam}(B(\beta)))^s$,
  distributing probability mass proportionally to $(\rho(\beta)\,\mathrm{diam}(B(\beta)))^s$ over a
  good subtree produces a compact subset $K \subseteq S$ with $\mu_{\mathrm{H}}^s(K) > 0$, hence
  $s \le \dim_{\mathrm{H}}(S)$.
- **Product lower bound**: Given two weighted strictly nested self-similar structures covering
  subsets of $S_1 \subseteq X_1$ and $S_2 \subseteq X_2$ with exponents $s_1, s_2$, factoring the
  product tree mass $\mu_1(p_1)\mu_2(p_2)$ yields compact subsets $K_1 \subseteq S_1$ and
  $K_2 \subseteq S_2$ with $\mu_{\mathrm{H}}^{s_1 + s_2}(K_1 \times K_2) > 0$, hence
  $s_1 + s_2 \le \dim_{\mathrm{H}}(S_1 \times S_2)$.

## Main declarations

- `Metric.setInfDist`, `Metric.le_setInfDist_iff`, `Metric.exists_mem_dist_eq_setInfDist`,
  `Metric.setInfDist_le_iff_exists`
- `MeasureTheory.IsAdmissibleSeq`, `MeasureTheory.IsSelfSimilarCovering`,
  `MeasureTheory.IsStrictlyNestedSelfSimilar`, `MeasureTheory.nestedLimitSet`,
  `MeasureTheory.diam_pos_of_isStrictlyNestedSelfSimilar`,
  `MeasureTheory.existsUnique_mem_iInter_of_isStrictlyNestedSelfSimilar`,
  `MeasureTheory.isSelfSimilarCovering_nestedLimitSet`
- `MeasureTheory.dimH_le_of_isSelfSimilarCovering_weight`,
  `MeasureTheory.dimH_le_of_isSelfSimilarCovering`
- `MeasureTheory.hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar_weighted`,
  `MeasureTheory.le_dimH_of_isStrictlyNestedSelfSimilar_weighted`,
  `MeasureTheory.hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar`,
  `MeasureTheory.le_dimH_of_isStrictlyNestedSelfSimilar`
- `MeasureTheory.hausdorffMeasure_prod_pos_of_isStrictlyNestedSelfSimilar_weighted`,
  `MeasureTheory.le_dimH_prod_of_isStrictlyNestedSelfSimilar_weighted`
- `MeasureTheory.adicChildren`, `MeasureTheory.adicInterval`,
  `MeasureTheory.not_isStrictlyNestedSelfSimilar_singleton`,
  `MeasureTheory.dimH_Icc_zero_one_via_selfSimilarCovering`

## References

* Noy Soffer Aranov, Taehyeong Kim, *Hausdorff dimension of singular vectors in function
  fields*, arXiv:2405.11274 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Metric

section SetInfDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The infimum distance $\inf_{x \in A, y \in B} d(x, y)$ between two subsets $A, B \subseteq X$,
defined via extended distance so that empty arguments evaluate to $0$. -/
noncomputable def setInfDist (A B : Set X) : ℝ :=
  (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal

theorem setInfDist_def (A B : Set X) :
    setInfDist A B = (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal := rfl

@[simp, grind =]
theorem setInfDist_empty_left (B : Set X) : setInfDist (∅ : Set X) B = 0 := by
  simp [setInfDist_def]

@[simp, grind =]
theorem setInfDist_empty_right (A : Set X) : setInfDist A (∅ : Set X) = 0 := by
  simp [setInfDist_def]

/-- The set-to-set infimum distance is always nonnegative. -/
theorem setInfDist_nonneg (A B : Set X) : 0 ≤ setInfDist A B := ENNReal.toReal_nonneg

/-- Symmetry of the set-to-set infimum distance. -/
theorem setInfDist_comm (A B : Set X) : setInfDist A B = setInfDist B A := by
  rw [setInfDist_def, setInfDist_def]; congr 1
  exact le_antisymm
    (le_iInf₂ fun y hy ↦ le_iInf₂ fun x hx ↦
      iInf₂_le_of_le x hx <| iInf₂_le_of_le y hy (edist_comm x y).le)
    (le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦
      iInf₂_le_of_le y hy <| iInf₂_le_of_le x hx (edist_comm y x).le)

@[simp, grind =]
theorem setInfDist_singleton_left (x : X) (B : Set X) : setInfDist {x} B = infDist x B := by
  simp [setInfDist_def, infDist, infEDist]

@[simp, grind =]
theorem setInfDist_singleton_right (A : Set X) (y : X) : setInfDist A {y} = infDist y A := by
  rw [setInfDist_comm, setInfDist_singleton_left]

/-- For any points $x \in A$ and $y \in B$, $\mathrm{setInfDist}(A, B) \le d(x, y)$. -/
theorem setInfDist_le_dist {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setInfDist A B ≤ dist x y := by
  rw [setInfDist_def, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top x y) (iInf₂_le_of_le x hx (iInf₂_le y hy))

/-- Lower-bound characterization of `Metric.setInfDist` for nonempty sets. -/
theorem le_setInfDist_iff {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    r ≤ setInfDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y := by
  obtain ⟨x₀, hx₀⟩ := hA; obtain ⟨y₀, hy₀⟩ := hB
  have hne_top : (⨅ x ∈ A, ⨅ y ∈ B, edist x y) ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top x₀ y₀) (iInf₂_le_of_le x₀ hx₀ (iInf₂_le y₀ hy₀))
  rw [setInfDist_def, ← ENNReal.ofReal_le_iff_le_toReal hne_top]
  simp only [le_iInf_iff, edist_dist]
  exact forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ENNReal.ofReal_le_ofReal_iff dist_nonneg

/-- Strict upper-bound characterization of `Metric.setInfDist` for nonempty sets. -/
theorem setInfDist_lt_iff {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    setInfDist A B < r ↔ ∃ x ∈ A, ∃ y ∈ B, dist x y < r := by
  simpa [not_le] using (le_setInfDist_iff hA hB (r := r)).not

/-- Nonempty compact sets attain their set-to-set infimum distance. -/
theorem exists_mem_dist_eq_setInfDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : IsCompact A) (hBc : IsCompact B) : ∃ x ∈ A, ∃ y ∈ B, dist x y = setInfDist A B := by
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
    (hAc.prod hBc).exists_isMinOn (hA.prod hB) continuous_dist.continuousOn
  refine ⟨x₀, hx₀, y₀, hy₀, le_antisymm ?_ (setInfDist_le_dist hx₀ hy₀)⟩
  exact (le_setInfDist_iff hA hB).mpr fun x hx y hy ↦ isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩

/-- For nonempty compact sets $A, B \subseteq X$, $\mathrm{setInfDist}(A, B) \le r$ holds if and
only if some $x \in A$ and $y \in B$ satisfy $d(x, y) \le r$. -/
theorem setInfDist_le_iff_exists {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : IsCompact A) (hBc : IsCompact B) {r : ℝ} :
    setInfDist A B ≤ r ↔ ∃ x ∈ A, ∃ y ∈ B, dist x y ≤ r := by
  refine ⟨fun hle ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ (setInfDist_le_dist hx hy).trans hxy⟩
  obtain ⟨x, hx, y, hy, heq⟩ := exists_mem_dist_eq_setInfDist hA hB hAc hBc
  exact ⟨x, hx, y, hy, heq.trans_le hle⟩

end SetInfDist

end Metric

namespace MeasureTheory

section Definitions

/-- An infinite index sequence $\alpha : \mathbb{N} \to J$ is $\sigma$-admissible if
$\alpha(k + 1) \in \sigma(\alpha(k))$ for every $k \in \mathbb{N}$. -/
def IsAdmissibleSeq {J : Type*} (σ : J → Set J) (α : ℕ → J) : Prop :=
  ∀ k, α (k + 1) ∈ σ (α k)

theorem isAdmissibleSeq_def {J : Type*} (σ : J → Set J) (α : ℕ → J) :
    IsAdmissibleSeq σ α = ∀ k, α (k + 1) ∈ σ (α k) := rfl

@[simp, grind =]
theorem isAdmissibleSeq_iff {J : Type*} {σ : J → Set J} {α : ℕ → J} :
    IsAdmissibleSeq σ α ↔ ∀ k, α (k + 1) ∈ σ (α k) := .rfl

/-- Shifting a $\sigma$-admissible sequence by $n$ steps preserves $\sigma$-admissibility. -/
theorem IsAdmissibleSeq.shift {J : Type*} {σ : J → Set J} {α : ℕ → J}
    (hα : IsAdmissibleSeq σ α) (n : ℕ) : IsAdmissibleSeq σ (fun k ↦ α (n + k)) :=
  fun k ↦ by simpa [Nat.add_assoc] using hα (n + k)

variable {J X : Type*} [MetricSpace X]

/-- A pair $(\sigma, B)$ is a self-similar covering of $S \subseteq X$ if every $\theta \in S$ is
the unique intersection point $\bigcap_{k=0}^\infty B(\alpha_k) = \{\theta\}$ of a
$\sigma$-admissible sequence $\alpha : \mathbb{N} \to J$ with $\mathrm{diam}(B(\alpha_k)) \to 0$. -/
def IsSelfSimilarCovering (σ : J → Set J) (B : J → Set X) (S : Set X) : Prop :=
  ∀ θ ∈ S, ∃ α : ℕ → J, IsAdmissibleSeq σ α ∧
    Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0) ∧
    ⋂ k, B (α k) = {θ}

theorem isSelfSimilarCovering_def (σ : J → Set J) (B : J → Set X) (S : Set X) :
    IsSelfSimilarCovering σ B S = (∀ θ ∈ S, ∃ α : ℕ → J, IsAdmissibleSeq σ α ∧
      Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0) ∧
      ⋂ k, B (α k) = {θ}) := rfl

@[simp, grind =]
theorem isSelfSimilarCovering_iff {σ : J → Set J} {B : J → Set X} {S : Set X} :
    IsSelfSimilarCovering σ B S ↔ ∀ θ ∈ S, ∃ α : ℕ → J, IsAdmissibleSeq σ α ∧
      Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0) ∧
      ⋂ k, B (α k) = {θ} := .rfl

/-- Subset monotonicity of `MeasureTheory.IsSelfSimilarCovering`. -/
theorem IsSelfSimilarCovering.mono {σ : J → Set J} {B : J → Set X} {S₁ S₂ : Set X}
    (hsub : S₁ ⊆ S₂) (hcov : IsSelfSimilarCovering σ B S₂) : IsSelfSimilarCovering σ B S₁ :=
  fun θ hθ ↦ hcov θ (hsub hθ)

/-- Any pair $(\sigma, B)$ trivially forms a self-similar covering of the empty set. -/
theorem isSelfSimilarCovering_empty (σ : J → Set J) (B : J → Set X) :
    IsSelfSimilarCovering σ B (∅ : Set X) := by simp [isSelfSimilarCovering_iff]

/-- A pair $(\sigma, B)$ is a strictly nested self-similar structure if each branching set
$\sigma(\alpha)$ is finite and nonempty, each piece $B(\alpha)$ is nonempty and compact, every
child $\beta \in \sigma(\alpha)$ satisfies $B(\beta) \subseteq B(\alpha)$ with strictly smaller
diameter, and $\mathrm{diam}(B(\alpha_k)) \to 0$ along every $\sigma$-admissible sequence. -/
def IsStrictlyNestedSelfSimilar (σ : J → Set J) (B : J → Set X) : Prop :=
  (∀ α, (σ α).Finite ∧ (σ α).Nonempty) ∧
    (∀ α, (B α).Nonempty ∧ IsCompact (B α)) ∧
    (∀ α, ∀ β ∈ σ α, B β ⊆ B α ∧ Metric.diam (B β) < Metric.diam (B α)) ∧
    (∀ α : ℕ → J, IsAdmissibleSeq σ α →
      Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0))

theorem isStrictlyNestedSelfSimilar_def (σ : J → Set J) (B : J → Set X) :
    IsStrictlyNestedSelfSimilar σ B =
      ((∀ α, (σ α).Finite ∧ (σ α).Nonempty) ∧
        (∀ α, (B α).Nonempty ∧ IsCompact (B α)) ∧
        (∀ α, ∀ β ∈ σ α, B β ⊆ B α ∧ Metric.diam (B β) < Metric.diam (B α)) ∧
        (∀ α : ℕ → J, IsAdmissibleSeq σ α →
          Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0))) := rfl

@[simp, grind =]
theorem isStrictlyNestedSelfSimilar_iff {σ : J → Set J} {B : J → Set X} :
    IsStrictlyNestedSelfSimilar σ B ↔
      (∀ α, (σ α).Finite ∧ (σ α).Nonempty) ∧
        (∀ α, (B α).Nonempty ∧ IsCompact (B α)) ∧
        (∀ α, ∀ β ∈ σ α, B β ⊆ B α ∧ Metric.diam (B β) < Metric.diam (B α)) ∧
        (∀ α : ℕ → J, IsAdmissibleSeq σ α →
          Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0)) := .rfl

private lemma IsStrictlyNestedSelfSimilar.finite_sigma {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) : (σ α).Finite := (hsn.1 α).1

private lemma IsStrictlyNestedSelfSimilar.nonempty_sigma {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) : (σ α).Nonempty := (hsn.1 α).2

private lemma IsStrictlyNestedSelfSimilar.nonempty_set {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) : (B α).Nonempty := (hsn.2.1 α).1

private lemma IsStrictlyNestedSelfSimilar.isCompact_set {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) : IsCompact (B α) := (hsn.2.1 α).2

private lemma IsStrictlyNestedSelfSimilar.subset_of_mem {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) {α β : J} (hβ : β ∈ σ α) : B β ⊆ B α :=
  (hsn.2.2.1 α β hβ).1

private lemma IsStrictlyNestedSelfSimilar.diam_lt_of_mem {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) {α β : J} (hβ : β ∈ σ α) :
    Metric.diam (B β) < Metric.diam (B α) := (hsn.2.2.1 α β hβ).2

private lemma IsStrictlyNestedSelfSimilar.tendsto_diam {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) {α : ℕ → J} (hα : IsAdmissibleSeq σ α) :
    Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0) := hsn.2.2.2 α hα

/-- Every piece $B(\alpha)$ in a strictly nested self-similar structure has strictly positive
diameter, witnessed by any child $\beta \in \sigma(\alpha)$. -/
theorem diam_pos_of_isStrictlyNestedSelfSimilar {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) : 0 < Metric.diam (B α) := by
  obtain ⟨β, hβ⟩ := hsn.nonempty_sigma α; exact Metric.diam_nonneg.trans_lt (hsn.diam_lt_of_mem hβ)

/-- Along any $\sigma$-admissible sequence $\alpha$ in a strictly nested self-similar structure,
the intersection $\bigcap_{k=0}^\infty B(\alpha_k)$ contains a unique point. -/
theorem existsUnique_mem_iInter_of_isStrictlyNestedSelfSimilar {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) {α : ℕ → J} (hα : IsAdmissibleSeq σ α) :
    ∃! θ, θ ∈ ⋂ k, B (α k) := by
  obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ B (α k)) (fun k ↦ hsn.subset_of_mem (hα k)) (fun k ↦ hsn.nonempty_set (α k))
    (hsn.isCompact_set (α 0)) (fun k ↦ (hsn.isCompact_set (α k)).isClosed)
  refine ⟨θ, hθ, fun θ' hθ' ↦ dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hsn.tendsto_diam hα) fun k ↦
    Metric.dist_le_diam_of_mem (hsn.isCompact_set (α k)).isBounded
      (mem_iInter.mp hθ' k) (mem_iInter.mp hθ k)

/-- Along any $\sigma$-admissible sequence $\alpha$ in a strictly nested self-similar structure,
$\bigcap_{k=0}^\infty B(\alpha_k)$ is a singleton. -/
theorem exists_iInter_eq_singleton_of_isStrictlyNestedSelfSimilar {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) {α : ℕ → J} (hα : IsAdmissibleSeq σ α) :
    ∃ θ, ⋂ k, B (α k) = {θ} := by
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_mem_iInter_of_isStrictlyNestedSelfSimilar hsn hα
  exact ⟨θ, Set.ext fun x ↦
    ⟨fun hx ↦ mem_singleton_iff.mpr (huniq x hx), fun hx ↦ (mem_singleton_iff.mp hx) ▸ hθ⟩⟩

/-- Equivalence between existential point-pair separation and `Metric.setInfDist` for sibling
pieces in a strictly nested self-similar structure. -/
theorem ncard_sep_eq_ncard_setInfDist {σ : J → Set J} {B : J → Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (α β : J) (r : ℝ) :
    {γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ r}.ncard =
      {γ ∈ σ α | γ ≠ β ∧ Metric.setInfDist (B β) (B γ) ≤ r}.ncard := by
  congr 1; ext γ; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ (Metric.setInfDist_le_iff_exists
    (hsn.nonempty_set β) (hsn.nonempty_set γ) (hsn.isCompact_set β) (hsn.isCompact_set γ)).symm

end Definitions

section NestedLimitSet

/-- The nested limit set of $(\sigma, B)$, consisting of all points $\theta \in X$ represented as
$\bigcap_{k=0}^\infty B(\alpha_k) = \{\theta\}$ for some $\sigma$-admissible sequence $\alpha$. -/
def nestedLimitSet {J X : Type*} (σ : J → Set J) (B : J → Set X) : Set X :=
  {θ | ∃ α : ℕ → J, IsAdmissibleSeq σ α ∧ ⋂ k, B (α k) = {θ}}

theorem nestedLimitSet_def {J X : Type*} (σ : J → Set J) (B : J → Set X) :
    nestedLimitSet σ B = {θ | ∃ α : ℕ → J, IsAdmissibleSeq σ α ∧ ⋂ k, B (α k) = {θ}} := rfl

@[simp, grind =]
theorem mem_nestedLimitSet_iff {J X : Type*} {σ : J → Set J} {B : J → Set X} {θ : X} :
    θ ∈ nestedLimitSet σ B ↔ ∃ α : ℕ → J, IsAdmissibleSeq σ α ∧ ⋂ k, B (α k) = {θ} := .rfl

/-- Every strictly nested self-similar structure forms a self-similar covering of its nested limit
set. -/
theorem isSelfSimilarCovering_nestedLimitSet {J X : Type*} [MetricSpace X]
    {σ : J → Set J} {B : J → Set X} (hsn : IsStrictlyNestedSelfSimilar σ B) :
    IsSelfSimilarCovering σ B (nestedLimitSet σ B) :=
  fun _ ⟨α, hα, hI⟩ ↦ ⟨α, hα, hsn.tendsto_diam hα, hI⟩

/-- On any nonempty index type $J$, the nested limit set of a strictly nested self-similar
structure is nonempty. -/
theorem nonempty_nestedLimitSet_of_isStrictlyNestedSelfSimilar {J X : Type*} [MetricSpace X]
    [Nonempty J] {σ : J → Set J} {B : J → Set X} (hsn : IsStrictlyNestedSelfSimilar σ B) :
    (nestedLimitSet σ B).Nonempty := by
  let α : ℕ → J := Nat.rec (Classical.arbitrary J) fun _ β ↦ (hsn.nonempty_sigma β).some
  obtain ⟨θ, hθ⟩ := exists_iInter_eq_singleton_of_isStrictlyNestedSelfSimilar hsn
    (fun k ↦ (hsn.nonempty_sigma (α k)).some_mem)
  exact ⟨θ, α, fun k ↦ (hsn.nonempty_sigma (α k)).some_mem, hθ⟩

end NestedLimitSet

/-! ### Finite Admissible Paths and Hausdorff Dimension Upper Bounds -/

section UpperBound

private def pathEnd {J : Type*} (α₀ : J) : List J → J
  | [] => α₀
  | β :: w => pathEnd β w

private def IsAdmissiblePath {J : Type*} (σ : J → Set J) : J → List J → Prop
  | _, [] => True
  | α₀, β :: w => β ∈ σ α₀ ∧ IsAdmissiblePath σ β w

private def IsMinimalStop {J X : Type*} [PseudoEMetricSpace X] (B : J → Set X) (δ : ℝ≥0∞) :
    J → List J → Prop
  | α₀, [] => Metric.ediam (B α₀) ≤ δ
  | α₀, β :: w => ¬ Metric.ediam (B α₀) ≤ δ ∧ IsMinimalStop B δ β w

private lemma ediam_pathEnd_le_of_isMinimalStop {J X : Type*} [PseudoEMetricSpace X]
    {B : J → Set X} {δ : ℝ≥0∞} {α₀ : J} {w : List J} (hw : IsMinimalStop B δ α₀ w) :
    Metric.ediam (B (pathEnd α₀ w)) ≤ δ := by
  induction w generalizing α₀ with
  | nil => exact hw
  | cons β w ih => exact ih hw.2

private lemma exists_isMinimalStop_of_ediam_le {J X : Type*} [PseudoEMetricSpace X]
    {σ : J → Set J} {B : J → Set X} {δ : ℝ≥0∞} :
    ∀ (k : ℕ) (α₀ : J) (α : ℕ → J),
      α 0 = α₀ → IsAdmissibleSeq σ α → Metric.ediam (B (α k)) ≤ δ →
      ∃ m ≤ k, ∃ w : List J,
        IsAdmissiblePath σ α₀ w ∧ IsMinimalStop B δ α₀ w ∧ pathEnd α₀ w = α m
  | 0, α₀, α, h0, _, hle =>
    ⟨0, le_rfl, [], trivial, h0 ▸ hle, h0.symm⟩
  | k + 1, α₀, α, h0, hα, hle => by
    by_cases hstop : Metric.ediam (B α₀) ≤ δ
    · exact ⟨0, Nat.zero_le _, [], trivial, hstop, h0.symm⟩
    · have hα' : IsAdmissibleSeq σ (fun i ↦ α (i + 1)) := fun i ↦ hα (i + 1)
      obtain ⟨m, hm, w, hadm, hmin, hend⟩ :=
        exists_isMinimalStop_of_ediam_le k (α 1) (fun i ↦ α (i + 1)) rfl hα' hle
      refine ⟨m + 1, Nat.succ_le_succ hm, α 1 :: w, ⟨?_, hadm⟩, ⟨hstop, hmin⟩, hend⟩
      simpa [h0] using hα 0

private lemma sum_finset_isMinimalStop_rpow_le {J X : Type*} [PseudoEMetricSpace X]
    {σ : J → Set J} {B : J → Set X} {δ : ℝ≥0∞} {r : J → ℝ≥0∞} {s : ℝ}
    (hsum : ∀ α, ∑' β : σ α, r β.val ^ s ≤ r α ^ s) :
    ∀ (N : ℕ) (α₀ : J) (F : Finset (List J)),
      (∀ w ∈ F, w.length ≤ N ∧ IsAdmissiblePath σ α₀ w ∧ IsMinimalStop B δ α₀ w) →
      ∑ w ∈ F, r (pathEnd α₀ w) ^ s ≤ r α₀ ^ s := by
  classical
  intro N; induction N with
  | zero =>
    intro α₀ F hF
    have hsub : F ⊆ ({[]} : Finset (List J)) := fun w hw ↦ by
      rw [Finset.mem_singleton, List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hF w hw).1)]
    exact (Finset.sum_le_sum_of_subset hsub).trans_eq (by simp [pathEnd])
  | succ N ih =>
    intro α₀ F hF
    by_cases hnil : [] ∈ F
    · have hsub : F ⊆ ({[]} : Finset (List J)) := fun w hw ↦ by
        cases w with
        | nil => exact Finset.mem_singleton_self []
        | cons β w' => exact absurd (hF [] hnil).2.2 (hF (β :: w') hw).2.2.1
      exact (Finset.sum_le_sum_of_subset hsub).trans_eq (by simp [pathEnd])
    · let H : Finset J := F.image (fun w ↦ w.headD α₀)
      have hH_mem : ∀ β ∈ H, β ∈ σ α₀ := fun β hβ ↦ by
        obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp hβ
        cases w with
        | nil => exact absurd hwF hnil
        | cons γ w' => exact (hF (γ :: w') hwF).2.1.1
      have hstep : ∀ β ∈ H, ∑ w ∈ F with w.headD α₀ = β, r (pathEnd α₀ w) ^ s ≤ r β ^ s := by
        intro β _
        let Fβ : Finset (List J) := F.preimage (List.cons β) List.cons_injective.injOn
        have hmap_eq : F.filter (fun w ↦ w.headD α₀ = β) =
            Fβ.map ⟨List.cons β, List.cons_injective⟩ := by
          ext w; cases w with
          | nil => simp [hnil]
          | cons γ t =>
            simp only [Finset.mem_filter, List.headD_cons, Finset.mem_map, Finset.mem_preimage,
              Function.Embedding.coeFn_mk, List.cons.injEq, Fβ]
            exact ⟨fun ⟨h, heq⟩ ↦ ⟨t, heq ▸ h, heq.symm, rfl⟩,
              fun ⟨_, h, heq, ht⟩ ↦ ⟨heq ▸ ht ▸ h, heq.symm⟩⟩
        rw [hmap_eq, Finset.sum_map]
        refine ih β Fβ fun t ht ↦ ?_
        rcases hF (β :: t) (Finset.mem_preimage.mp ht) with ⟨hlen, hadm, hmin⟩
        exact ⟨Nat.le_of_succ_le_succ hlen, hadm.2, hmin.2⟩
      calc ∑ w ∈ F, r (pathEnd α₀ w) ^ s
          = ∑ β ∈ H, ∑ w ∈ F with w.headD α₀ = β, r (pathEnd α₀ w) ^ s :=
            (Finset.sum_fiberwise_of_maps_to (fun _ hw ↦ Finset.mem_image_of_mem _ hw) _).symm
        _ ≤ ∑ β ∈ H, r β ^ s := Finset.sum_le_sum hstep
        _ = ∑ b ∈ H.subtype (· ∈ σ α₀), r b.val ^ s :=
            (Finset.sum_subtype_of_mem (fun β ↦ r β ^ s) hH_mem).symm
        _ ≤ ∑' b : σ α₀, r b.val ^ s := sum_le_tsum (H.subtype (· ∈ σ α₀))
        _ ≤ r α₀ ^ s := hsum α₀

private abbrev StopCut {J X : Type*} [PseudoEMetricSpace X] (σ : J → Set J) (B : J → Set X)
    (δ : ℝ≥0∞) (α₀ : J) : Type _ :=
  {w : List J // IsAdmissiblePath σ α₀ w ∧ IsMinimalStop B δ α₀ w}

/-- **Weighted Hausdorff Dimension Upper Bound**: If $J$ is countable, $(\sigma, B)$ is a
self-similar covering of $S \subseteq X$, $s > 0$, and $r : J \to [0, \infty]$ satisfies
$\mathrm{ediam}(B(\alpha)) \le r(\alpha) < \infty$ and
$\sum_{\beta \in \sigma(\alpha)} r(\beta)^s \le r(\alpha)^s$ for every $\alpha \in J$, then
$\dim_{\mathrm{H}}(S) \le s$. -/
theorem dimH_le_of_isSelfSimilarCovering_weight {J X : Type*} [MetricSpace X] [Countable J]
    {σ : J → Set J} {B : J → Set X} {S : Set X} (hcov : IsSelfSimilarCovering σ B S) {s : ℝ≥0}
    (hs : 0 < s) {r : J → ℝ≥0∞} (hediam : ∀ α, Metric.ediam (B α) ≤ r α) (hr_top : ∀ α, r α ≠ ⊤)
    (hsum : ∀ α, ∑' β : σ α, r β.val ^ (s : ℝ) ≤ r α ^ (s : ℝ)) : dimH S ≤ s := by
  borelize X
  have hs_real : (0 : ℝ) < s := NNReal.coe_pos.mpr hs
  let S₀ : J → Set X := fun α₀ ↦
    {θ ∈ S | ∃ α : ℕ → J, α 0 = α₀ ∧ IsAdmissibleSeq σ α ∧
      Filter.Tendsto (fun k ↦ Metric.diam (B (α k))) Filter.atTop (𝓝 0) ∧ ⋂ k, B (α k) = {θ}}
  have hS_sub : S ⊆ ⋃ α₀ : J, S₀ α₀ := fun θ hθ ↦
    let ⟨α, hα, htend, hI⟩ := hcov θ hθ; mem_iUnion.mpr ⟨α 0, hθ, α, rfl, hα, htend, hI⟩
  refine (dimH_mono hS_sub).trans ?_; rw [dimH_iUnion]
  refine iSup_le fun α₀ ↦ dimH_le_of_hausdorffMeasure_ne_top <|
    ne_top_of_le_ne_top (ENNReal.rpow_lt_top_of_nonneg hs_real.le (hr_top α₀)).ne ?_
  let δ : ℕ → ℝ≥0∞ := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hδ_tend : Filter.Tendsto δ Filter.atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hcover : ∀ n : ℕ, S₀ α₀ ⊆ ⋃ p : StopCut σ B (δ n) α₀, B (pathEnd α₀ p.val) := by
    rintro n θ ⟨_, α, hα0, hα, htend, hI⟩
    have hediam_tend : Filter.Tendsto (fun k ↦ Metric.ediam (B (α k))) Filter.atTop (𝓝 0) := by
      have heq : (fun k ↦ Metric.ediam (B (α k))) =
          fun k ↦ ENNReal.ofReal (Metric.diam (B (α k))) :=
        funext fun k ↦ (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hr_top _) (hediam _))).symm
      rw [heq, ← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp htend
    obtain ⟨k, hk⟩ := (hediam_tend.eventually
      (ge_mem_nhds (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))))).exists
    obtain ⟨m, _, w, hadm, hmin, hend⟩ := exists_isMinimalStop_of_ediam_le k α₀ α hα0 hα hk
    have hθ_mem : θ ∈ B (α m) := mem_iInter.mp (hI.symm ▸ mem_singleton θ) m
    exact mem_iUnion.mpr ⟨⟨w, hadm, hmin⟩, hend.symm ▸ hθ_mem⟩
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) (S₀ α₀) δ hδ_tend
    (fun n (p : StopCut σ B (δ n) α₀) ↦ B (pathEnd α₀ p.val))
    (Eventually.of_forall fun _ p ↦ ediam_pathEnd_le_of_isMinimalStop p.property.2)
    (Eventually.of_forall hcover)
  have htsum_le : ∀ n : ℕ,
      (∑' p : StopCut σ B (δ n) α₀, Metric.ediam (B (pathEnd α₀ p.val)) ^ (s : ℝ)) ≤
        r α₀ ^ (s : ℝ) := fun n ↦ by
    refine (tsum_le_tsum fun p ↦ ENNReal.rpow_le_rpow (hediam _) hs_real.le).trans ?_
    rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
    let F' : Finset (List J) := F.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsum_map :
        (∑ a ∈ F, r (pathEnd α₀ a.val) ^ (s : ℝ)) = ∑ w ∈ F', r (pathEnd α₀ w) ^ (s : ℝ) := by
      simp [F']
    rw [hsum_map]
    refine sum_finset_isMinimalStop_rpow_le (B := B) (δ := δ n) hsum (F'.sup List.length) α₀ F'
      fun w hw ↦ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨Finset.le_sup hw, p.property.1, p.property.2⟩
  exact hle.trans ((liminf_le_liminf (Eventually.of_forall htsum_le)).trans_eq
    (liminf_const (r α₀ ^ (s : ℝ))))

/-- **Unweighted Hausdorff Dimension Upper Bound**: Specialization of
`MeasureTheory.dimH_le_of_isSelfSimilarCovering_weight` to $r(\alpha) = \mathrm{ediam}(B(\alpha))$
when every piece $B(\alpha)$ is metrically bounded. -/
theorem dimH_le_of_isSelfSimilarCovering {J X : Type*} [MetricSpace X] [Countable J]
    {σ : J → Set J} {B : J → Set X} {S : Set X}
    (hcov : IsSelfSimilarCovering σ B S) (hbd : ∀ α, Bornology.IsBounded (B α))
    {s : ℝ≥0} (hs : 0 < s)
    (hsum : ∀ α, ∑' β : σ α, Metric.ediam (B β.val) ^ (s : ℝ) ≤ Metric.ediam (B α) ^ (s : ℝ)) :
    dimH S ≤ s :=
  dimH_le_of_isSelfSimilarCovering_weight hcov hs (fun _ ↦ le_rfl)
    (fun α ↦ (hbd α).ediam_ne_top) hsum

end UpperBound

/-! ### Strictly Nested Subtrees, Tree Mass, and Hausdorff Dimension Lower Bounds -/

section LowerBound

private def Reachable {J : Type*} (σ : J → Set J) (α : J) : Set J :=
  {β | ∃ w : List J, IsAdmissiblePath σ α w ∧ pathEnd α w = β}

private lemma self_mem_reachable {J : Type*} (σ : J → Set J) (α : J) : α ∈ Reachable σ α :=
  ⟨[], trivial, rfl⟩

private lemma reachable_subset_of_mem {J : Type*} {σ : J → Set J} {α β : J} (hβ : β ∈ σ α) :
    Reachable σ β ⊆ Reachable σ α :=
  fun _ ⟨w, hw, he⟩ ↦ ⟨β :: w, ⟨hβ, hw⟩, he⟩

private lemma exists_root_reachable_subset {J : Type*} [Nonempty J] {σ : J → Set J}
    (hne : ∀ α, (σ α).Nonempty) {J₀ : Set J}
    (hJ₀ : ∀ α : ℕ → J, IsAdmissibleSeq σ α → ∃ N, ∀ k ≥ N, α k ∈ J₀) :
    ∃ α₀ ∈ J₀, Reachable σ α₀ ⊆ J₀ := by
  by_contra! hbad
  have hex : ∀ α : J, ∃ w : List J, IsAdmissiblePath σ α w ∧ pathEnd α w ∉ J₀ := fun α ↦ by
    by_cases hα : α ∈ J₀
    · obtain ⟨_, ⟨w, hw, rfl⟩, hnot⟩ := Set.not_subset.mp (hbad α hα); exact ⟨w, hw, hnot⟩
    · exact ⟨[], trivial, hα⟩
  let child : J → J := fun α ↦ (hne α).some
  let tailBad : J → List J := fun α ↦ (hex (child α)).choose
  let State := {p : J × List J // IsAdmissiblePath σ p.1 p.2 ∧ pathEnd p.1 p.2 ∉ J₀}
  let step : State → State
    | ⟨(cur, []), _⟩ => ⟨(child cur, tailBad cur), (hex (child cur)).choose_spec⟩
    | ⟨(_, γ :: w), ⟨⟨_, hadm⟩, hnot⟩⟩ => ⟨(γ, w), hadm, hnot⟩
  have hstep_mem : ∀ st : State, (step st).val.1 ∈ σ st.val.1 := by
    rintro ⟨⟨cur, rem⟩, hst⟩; cases rem with
    | nil => exact (hne cur).some_mem
    | cons _ _ => exact hst.1.1
  let root₀ : J := Classical.arbitrary J
  let stSeq : ℕ → State :=
    Nat.rec ⟨(child root₀, tailBad root₀), (hex (child root₀)).choose_spec⟩ fun _ ↦ step
  let α : ℕ → J := fun k ↦ (stSeq k).val.1
  have hbad_at : ∀ (r k : ℕ), (stSeq k).val.2.length = r → α (k + r) ∉ J₀ := fun r ↦ by
    induction r with
    | zero =>
      intro k hlen; have hnot := (stSeq k).property.2
      rw [List.length_eq_zero_iff.mp hlen] at hnot; simpa [α, pathEnd] using hnot
    | succ r ih =>
      intro k hlen; rcases st_eq : stSeq k with ⟨⟨_, rem⟩, hst⟩; cases rem with
      | nil => rw [st_eq] at hlen; exact absurd hlen (Nat.zero_ne_add_one r)
      | cons γ w =>
        have hnext : stSeq (k + 1) = ⟨(γ, w), hst.1.2, hst.2⟩ := by
          change step (stSeq k) = _; rw [st_eq]
        have hw_len : (stSeq (k + 1)).val.2.length = r := by
          rw [st_eq] at hlen; rw [hnext]; exact Nat.succ.inj hlen
        simpa [Nat.add_assoc, Nat.add_comm 1 r] using ih (k + 1) hw_len
  obtain ⟨N, hN⟩ := hJ₀ α fun k ↦ hstep_mem (stSeq k)
  exact hbad_at (stSeq N).val.2.length N rfl (hN (N +
    (stSeq N).val.2.length) (Nat.le_add_right _ _))

private lemma pathEnd_append {J : Type*} :
    ∀ (w₁ w₂ : List J) (α : J), pathEnd α (w₁ ++ w₂) = pathEnd (pathEnd α w₁) w₂
  | [], _, _ => rfl
  | β :: w₁, w₂, _ => pathEnd_append w₁ w₂ β

private lemma isAdmissiblePath_append {J : Type*} {σ : J → Set J} :
    ∀ (w₁ w₂ : List J) (α : J),
      IsAdmissiblePath σ α (w₁ ++ w₂) ↔
        IsAdmissiblePath σ α w₁ ∧ IsAdmissiblePath σ (pathEnd α w₁) w₂
  | [], _, _ => by simp [IsAdmissiblePath, pathEnd]
  | β :: w₁, w₂, _ => by
    simp only [List.cons_append, IsAdmissiblePath, pathEnd, isAdmissiblePath_append w₁ w₂ β,
      and_assoc]

private lemma isAdmissiblePath_hereditary {J : Type*} {σ : J → Set J} (P : J → Prop)
    (hP : ∀ γ β, β ∈ σ γ → P β → P γ) :
    ∀ (u : List J) (γ : J), IsAdmissiblePath σ γ u → P (pathEnd γ u) → P γ
  | [], _, _, hp => hp
  | β :: u, γ, ⟨hβ, hu⟩, hp => hP γ β hβ (isAdmissiblePath_hereditary P hP u β hu hp)

section SubtreeHelpers

variable {J X : Type*} [MetricSpace X] {σ : J → Set J} {B : J → Set X}

private lemma subset_of_isAdmissiblePath (hsn : IsStrictlyNestedSelfSimilar σ B) :
    ∀ (w : List J) (α : J), IsAdmissiblePath σ α w → B (pathEnd α w) ⊆ B α
  | [], _, _ => Subset.rfl
  | β :: w, _, ⟨hβ, hw⟩ => (subset_of_isAdmissiblePath hsn w β hw).trans (hsn.subset_of_mem hβ)

private noncomputable def nodeWeight (B : J → Set X) (ρ : J → ℝ) (s : ℝ≥0) (α : J) : ℝ :=
  (ρ α * Metric.diam (B α)) ^ (s : ℝ)

private noncomputable def childWeightSum (hsn : IsStrictlyNestedSelfSimilar σ B)
    (ρ : J → ℝ) (s : ℝ≥0) (α : J) : ℝ :=
  ∑ β ∈ (hsn.finite_sigma α).toFinset, nodeWeight B ρ s β

private lemma nodeWeight_pos (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) (s : ℝ≥0) (α : J) : 0 < nodeWeight B ρ s α :=
  Real.rpow_pos_of_pos (mul_pos (hρ α).1 (diam_pos_of_isStrictlyNestedSelfSimilar hsn α)) _

private lemma childWeightSum_pos (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) (s : ℝ≥0) (α : J) :
    0 < childWeightSum hsn ρ s α := by
  obtain ⟨β, hβ⟩ := hsn.nonempty_sigma α
  exact Finset.sum_pos (fun γ _ ↦ nodeWeight_pos hsn hρ s γ)
    ⟨β, (hsn.finite_sigma α).mem_toFinset.mpr hβ⟩

private noncomputable def treeMass (hsn : IsStrictlyNestedSelfSimilar σ B)
    (ρ : J → ℝ) (s : ℝ≥0) : J → List J → ℝ
  | _, [] => 1
  | α, β :: w => (nodeWeight B ρ s β / childWeightSum hsn ρ s α) * treeMass hsn ρ s β w

private lemma treeMass_nonneg (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) (s : ℝ≥0) :
    ∀ (w : List J) (α : J), 0 ≤ treeMass hsn ρ s α w
  | [], _ => zero_le_one
  | β :: w, α =>
    mul_nonneg (div_nonneg (nodeWeight_pos hsn hρ s β).le (childWeightSum_pos hsn hρ s α).le)
      (treeMass_nonneg hsn hρ s w β)

variable [DecidableEq J]

private noncomputable def levelPaths (hsn : IsStrictlyNestedSelfSimilar σ B) :
    J → ℕ → Finset (List J)
  | _, 0 => {[]}
  | α, n + 1 => (hsn.finite_sigma α).toFinset.biUnion fun β ↦
      (levelPaths hsn β n).map ⟨List.cons β, List.cons_injective⟩

private lemma mem_levelPaths_iff (hsn : IsStrictlyNestedSelfSimilar σ B) :
    ∀ (n : ℕ) (α : J) (w : List J),
      w ∈ levelPaths hsn α n ↔ w.length = n ∧ IsAdmissiblePath σ α w := fun n ↦ by
  induction n with
  | zero => intro α w; simp only [levelPaths, Finset.mem_singleton, List.length_eq_zero_iff]
            exact ⟨fun h ↦ ⟨h, h ▸ trivial⟩, fun h ↦ h.1⟩
  | succ n ih =>
    intro α w; simp only [levelPaths, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨β, hβ, u, hu, hwu⟩ ↦ ?_, fun ⟨hlen, hadm⟩ ↦ ?_⟩
    · subst hwu; rw [ih] at hu; exact ⟨by simp [hu.1], hβ, hu.2⟩
    · cases w with
      | nil => simp at hlen
      | cons β u => exact ⟨β, hadm.1, u, (ih β u).mpr ⟨Nat.succ.inj hlen, hadm.2⟩, rfl⟩

private lemma nonempty_levelPaths (hsn : IsStrictlyNestedSelfSimilar σ B) :
    ∀ (n : ℕ) (α : J), (levelPaths hsn α n).Nonempty := fun n ↦ by
  induction n with
  | zero => intro _; exact ⟨[], by simp [levelPaths]⟩
  | succ n ih =>
    intro α; obtain ⟨β, hβ⟩ := hsn.nonempty_sigma α; obtain ⟨u, hu⟩ := ih β
    rw [mem_levelPaths_iff] at hu
    exact ⟨β :: u, (mem_levelPaths_iff hsn (n + 1) α (β :: u)).mpr ⟨by simp [hu.1], hβ, hu.2⟩⟩

private lemma take_mem_levelPaths_and_hereditary (hsn : IsStrictlyNestedSelfSimilar σ B)
    (P : J → Prop) (hP : ∀ γ β, β ∈ σ γ → P β → P γ) {i j : ℕ} (hij : i ≤ j) {α : J}
    {w : List J} (hw : w ∈ levelPaths hsn α j) (hp : P (pathEnd α w)) :
    w.take i ∈ levelPaths hsn α i ∧ P (pathEnd α (w.take i)) := by
  rcases (mem_levelPaths_iff hsn j α w).mp hw with ⟨hlen, hadm⟩
  have hsplit : w.take i ++ w.drop i = w := List.take_append_drop i w
  rw [← hsplit, isAdmissiblePath_append] at hadm
  have hp' : P (pathEnd α (w.take i ++ w.drop i)) := hsplit.symm ▸ hp; rw [pathEnd_append] at hp'
  exact ⟨(mem_levelPaths_iff hsn i α _).mpr ⟨by simp [hlen, hij], hadm.1⟩,
    isAdmissiblePath_hereditary P hP (w.drop i) _ hadm.2 hp'⟩

private lemma exists_admissibleSeq_of_forall_levelPaths (hsn : IsStrictlyNestedSelfSimilar σ B)
    (P : J → Prop) (hP : ∀ γ β, β ∈ σ γ → P β → P γ) (α₀ : J)
    (hex : ∀ n : ℕ, ∃ w ∈ levelPaths hsn α₀ n, P (pathEnd α₀ w)) :
    ∃ α : ℕ → J, α 0 = α₀ ∧ IsAdmissibleSeq σ α ∧ ∀ n, P (α n) := by
  let Fiber : ℕ → Type _ := fun n ↦ {w : List J // w ∈ levelPaths hsn α₀ n ∧ P (pathEnd α₀ w)}
  have hfin_lvl : ∀ n, Finite (Fiber n) := fun n ↦
    Finite.of_injective (fun x : Fiber n ↦ (⟨x.val, x.property.1⟩ : {w // w ∈ levelPaths hsn α₀ n}))
      fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
  have hne_lvl : ∀ n, Nonempty (Fiber n) := fun n ↦ let ⟨w, hw, hp⟩ := hex n; ⟨⟨w, hw, hp⟩⟩
  let π : {i j : ℕ} → i ≤ j → Fiber j → Fiber i := fun {i _} hij x ↦
    ⟨x.val.take i, take_mem_levelPaths_and_hereditary hsn P hP hij x.property.1 x.property.2⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π
    (fun i x ↦ Subtype.ext (by simp [π, ((mem_levelPaths_iff hsn i α₀ x.val).mp x.property.1).1]))
    (fun i _ _ hij _ _ ↦ Subtype.ext (by simp [π, List.take_take, Nat.min_eq_left hij]))
    (fun _ _ ↦ Set.toFinite _)
  let α : ℕ → J := fun n ↦ pathEnd α₀ (f n).val
  have hα0 : α 0 = α₀ := by
    simp [α,
      List.length_eq_zero_iff.mp ((mem_levelPaths_iff hsn 0 α₀ (f 0).val).mp (f 0).property.1).1,
      pathEnd]
  have hα_adm : IsAdmissibleSeq σ α := fun n ↦ by
    have htake : (f (n + 1)).val.take n = (f n).val :=
      congrArg Subtype.val (hf (Nat.le_add_right n 1))
    rcases (mem_levelPaths_iff hsn (n + 1) α₀ (f (n + 1)).val).mp (f (n +
      1)).property.1 with ⟨hlen, hadm⟩
    have hsplit : (f n).val ++ (f (n + 1)).val.drop n = (f (n + 1)).val := by
      rw [← htake, List.take_append_drop]
    obtain ⟨β, hβ_eq⟩ := List.length_eq_one_iff.mp
      (show ((f (n + 1)).val.drop n).length = 1 by simp [hlen])
    rw [← hsplit, hβ_eq, isAdmissiblePath_append] at hadm
    have hend_eq : α (n + 1) = β := by
      change pathEnd α₀ (f (n + 1)).val = β; rw [← hsplit, hβ_eq, pathEnd_append]; rfl
    exact hend_eq ▸ hadm.2.1
  exact ⟨α, hα0, hα_adm, fun n ↦ (f n).property.2⟩

private noncomputable def levelUnion (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) (n : ℕ) :
    Set X := ⋃ w ∈ levelPaths hsn α n, B (pathEnd α w)

private lemma isCompact_levelUnion (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) (n : ℕ) :
    IsCompact (levelUnion hsn α n) :=
  (levelPaths hsn α n).isCompact_biUnion fun w _ ↦ hsn.isCompact_set (pathEnd α w)

private lemma levelUnion_succ_subset (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) (n : ℕ) :
    levelUnion hsn α (n + 1) ⊆ levelUnion hsn α n := fun θ hθ ↦ by
  rcases mem_iUnion₂.mp hθ with ⟨w, hw, hθw⟩
  obtain ⟨hm, hθ'⟩ := take_mem_levelPaths_and_hereditary hsn (fun γ ↦ θ ∈ B γ)
    (fun _ _ hβ hx ↦ hsn.subset_of_mem hβ hx) (Nat.le_succ n) hw hθw
  exact mem_iUnion₂.mpr ⟨w.take n, hm, hθ'⟩

private noncomputable def subtreeLimitSet (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) :
    Set X := ⋂ n : ℕ, levelUnion hsn α n

private lemma isCompact_subtreeLimitSet (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) :
    IsCompact (subtreeLimitSet hsn α) :=
  (isCompact_levelUnion hsn α 0).of_isClosed_subset
    (isClosed_iInter fun n ↦ (isCompact_levelUnion hsn α n).isClosed) (iInter_subset _ 0)

private lemma nonempty_subtreeLimitSet (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) :
    (subtreeLimitSet hsn α).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (levelUnion hsn α)
    (levelUnion_succ_subset hsn α) (fun n ↦ ?_) (isCompact_levelUnion hsn α 0)
    fun n ↦ (isCompact_levelUnion hsn α n).isClosed
  obtain ⟨w, hw⟩ := nonempty_levelPaths hsn n α; obtain ⟨x, hx⟩ := hsn.nonempty_set (pathEnd α w)
  exact ⟨x, mem_iUnion₂.mpr ⟨w, hw, hx⟩⟩

private lemma subtreeLimitSet_subset_nestedLimitSet (hsn : IsStrictlyNestedSelfSimilar σ B)
    (α₀ : J) : subtreeLimitSet hsn α₀ ⊆ nestedLimitSet σ B := fun θ hθ ↦ by
  obtain ⟨α, _, hα, hmem⟩ := exists_admissibleSeq_of_forall_levelPaths hsn (fun γ ↦ θ ∈ B γ)
    (fun _ _ hβ hx ↦ hsn.subset_of_mem hβ hx) α₀ fun n ↦
      let ⟨w, hw, hθw⟩ := mem_iUnion₂.mp (mem_iInter.mp hθ n); ⟨w, hw, hθw⟩
  obtain ⟨θ', hθ', huniq⟩ := existsUnique_mem_iInter_of_isStrictlyNestedSelfSimilar hsn hα
  rw [huniq θ (mem_iInter.mpr hmem)]
  exact mem_nestedLimitSet_iff.mpr ⟨α, hα, Set.ext fun x ↦
    ⟨fun hx ↦ mem_singleton_iff.mpr (huniq x hx), fun hx ↦ (mem_singleton_iff.mp hx) ▸ hθ'⟩⟩

private lemma exists_level_diam_le (hsn : IsStrictlyNestedSelfSimilar σ B) (α₀ : J)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ levelPaths hsn α₀ n, Metric.diam (B (pathEnd α₀ w)) ≤ η := by
  by_contra! hbad
  have hex : ∀ m : ℕ, ∃ w ∈ levelPaths hsn α₀ m, η < Metric.diam (B (pathEnd α₀ w)) := fun m ↦ by
    obtain ⟨_, hmn, w, hw, hgt⟩ := hbad m
    obtain ⟨hm, hgt'⟩ := take_mem_levelPaths_and_hereditary hsn (fun γ ↦ η < Metric.diam (B γ))
      (fun _ _ hβ hlt ↦ hlt.trans (hsn.diam_lt_of_mem hβ)) hmn hw hgt; exact ⟨w.take m, hm, hgt'⟩
  obtain ⟨α, _, hα, hgt⟩ := exists_admissibleSeq_of_forall_levelPaths hsn
    (fun γ ↦ η < Metric.diam (B γ)) (fun _ _ hβ hlt ↦ hlt.trans (hsn.diam_lt_of_mem hβ)) α₀ hex
  obtain ⟨k, hk⟩ := ((hsn.tendsto_diam hα).eventually (gt_mem_nhds hη)).exists; linarith [hgt k]

private lemma disjoint_levelPaths_map (hsn : IsStrictlyNestedSelfSimilar σ B) (α : J) (n : ℕ) :
    ((hsn.finite_sigma α).toFinset : Set J).PairwiseDisjoint
      (fun β ↦ (levelPaths hsn β n).map ⟨List.cons β, List.cons_injective⟩) := by
  intro β₁ _ β₂ _ hne; refine Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ ?_
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hw₁; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hw₂
  exact hne (List.cons.inj heq).1.symm

private lemma sum_levelPaths_treeMass (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) (s : ℝ≥0) :
    ∀ (n : ℕ) (α : J), ∑ w ∈ levelPaths hsn α n, treeMass hsn ρ s α w = 1 := fun n ↦ by
  induction n with
  | zero => intro _; simp [levelPaths, treeMass]
  | succ n ih =>
    intro α; simp only [levelPaths]; rw [Finset.sum_biUnion (disjoint_levelPaths_map hsn α n)]
    have hchild : ∀ β ∈ (hsn.finite_sigma α).toFinset,
        ∑ w ∈ (levelPaths hsn β n).map ⟨List.cons β, List.cons_injective⟩,
          treeMass hsn ρ s α w = nodeWeight B ρ s β / childWeightSum hsn ρ s α := fun β _ ↦ by
      rw [Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, treeMass, ← Finset.mul_sum, ih β,
        mul_one]
    rw [Finset.sum_congr rfl hchild, ← Finset.sum_div]
    exact div_self (childWeightSum_pos hsn hρ s α).ne'

private noncomputable def activeMass (hsn : IsStrictlyNestedSelfSimilar σ B)
    (ρ : J → ℝ) (s : ℝ≥0) (p : J → Prop) [DecidablePred p] (α : J) (m : ℕ) : ℝ :=
  ∑ w ∈ levelPaths hsn α m, if p (pathEnd α w) then treeMass hsn ρ s α w else 0

private lemma activeMass_nonneg (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) (s : ℝ≥0) (p : J → Prop) [DecidablePred p]
    (α : J) (m : ℕ) : 0 ≤ activeMass hsn ρ s p α m :=
  Finset.sum_nonneg fun w _ ↦ by split_ifs <;> [exact treeMass_nonneg hsn hρ s w α; exact le_rfl]

private lemma activeMass_le_one (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) (s : ℝ≥0) (p : J → Prop) [DecidablePred p]
    (α : J) (m : ℕ) : activeMass hsn ρ s p α m ≤ 1 :=
  (Finset.sum_le_sum fun w _ ↦ by
    split_ifs <;> [exact le_rfl; exact treeMass_nonneg hsn hρ s w α]).trans_eq
    (sum_levelPaths_treeMass hsn hρ s m α)

private lemma activeMass_le_of_isStrictlyNestedSelfSimilar (hsn : IsStrictlyNestedSelfSimilar σ B)
    {J₀ : Set J} {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) {c : ℝ} {s : ℝ≥0}
    (hsep : ∀ α ∈ J₀, ∀ β ∈ σ α,
      ({γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ ρ α * Metric.diam (B α)}.ncard : ℝ) ≤ c)
    (hbranch : ∀ α ∈ J₀, (c + 1) * (ρ α * Metric.diam (B α)) ^ (s : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, (ρ β * Metric.diam (B β)) ^ (s : ℝ))
    {U : Set X} [DecidablePred fun γ : J ↦ (U ∩ B γ).Nonempty]
    {u : ℝ} (hu_pos : 0 < u) (hU_dist : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ u) :
    ∀ (m : ℕ) (α : J), Reachable σ α ⊆ J₀ →
      (∀ w ∈ levelPaths hsn α m, ρ (pathEnd α w) * Metric.diam (B (pathEnd α w)) ≤ u) →
      u < ρ α * Metric.diam (B α) →
      activeMass hsn ρ s (fun γ ↦ (U ∩ B γ).Nonempty) α m ≤ u ^ (s : ℝ) / nodeWeight B ρ s α := by
  let p : J → Prop := fun γ ↦ (U ∩ B γ).Nonempty
  intro m; induction m with
  | zero =>
    intro α _ hleaf htop; exact absurd htop (not_lt.mpr (hleaf [] (by simp [levelPaths])))
  | succ m ih =>
    intro α hreach hleaf htop
    have hα_mem : α ∈ J₀ := hreach (self_mem_reachable σ α)
    let Cα : Finset J := (hsn.finite_sigma α).toFinset
    let Shit : Finset J := Cα.filter p
    have hsplit : activeMass hsn ρ s p α (m + 1) =
        ∑ β ∈ Shit, (nodeWeight B ρ s β / childWeightSum hsn ρ s α) *
          activeMass hsn ρ s p β m := by
      simp only [activeMass, levelPaths, Finset.sum_biUnion (disjoint_levelPaths_map hsn α m)]
      have hterm : ∀ β ∈ Cα,
          (∑ w ∈ (levelPaths hsn β m).map ⟨List.cons β, List.cons_injective⟩,
            if p (pathEnd α w) then treeMass hsn ρ s α w else 0) =
          if p β then (nodeWeight B ρ s β / childWeightSum hsn ρ s α) *
            activeMass hsn ρ s p β m else 0 := fun β _ ↦ by
        rw [Finset.sum_map]; by_cases hpβ : p β
        · simp only [hpβ, ↓reduceIte, activeMass, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          simp only [Function.Embedding.coeFn_mk, pathEnd, treeMass, mul_ite, mul_zero]
        · simp only [hpβ, ↓reduceIte]; refine Finset.sum_eq_zero fun u' hu' ↦ ?_
          have hnot : ¬ p (pathEnd α (β :: u')) := fun hpu' ↦ hpβ (hpu'.mono
            (inter_subset_inter_right U (subset_of_isAdmissiblePath hsn u' β
              ((mem_levelPaths_iff hsn m β u').mp hu').2)))
          simp only [Function.Embedding.coeFn_mk, hnot, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]; rfl
    rw [hsplit]
    by_cases hShit_ne : Shit.Nonempty
    · have hchild_bound : ∀ β ∈ Shit,
          (nodeWeight B ρ s β / childWeightSum hsn ρ s α) * activeMass hsn ρ s p β m ≤
            u ^ (s : ℝ) / childWeightSum hsn ρ s α := fun β hβ_hit ↦ by
        have hβ_sigma := (hsn.finite_sigma α).mem_toFinset.mp (Finset.mem_filter.mp hβ_hit).1
        have hw_pos := nodeWeight_pos hsn hρ s β
        have hcs_pos := childWeightSum_pos hsn hρ s α
        rcases lt_or_ge u (ρ β * Metric.diam (B β)) with hlt_β | hle_β
        · have hleaf_β : ∀ u' ∈ levelPaths hsn β m,
              ρ (pathEnd β u') * Metric.diam (B (pathEnd β u')) ≤ u := fun u' hu' ↦ by
            rw [mem_levelPaths_iff] at hu'
            exact hleaf (β :: u')
              ((mem_levelPaths_iff hsn (m + 1) α _).mpr ⟨by simp [hu'.1], hβ_sigma, hu'.2⟩)
          have hih := ih β ((reachable_subset_of_mem hβ_sigma).trans hreach) hleaf_β hlt_β
          exact (mul_le_mul_of_nonneg_left hih (div_nonneg hw_pos.le hcs_pos.le)).trans_eq
            (by field_simp [hw_pos.ne', hcs_pos.ne'])
        · have hw_le : nodeWeight B ρ s β ≤ u ^ (s : ℝ) :=
            Real.rpow_le_rpow (mul_nonneg (hρ β).1.le Metric.diam_nonneg) hle_β s.coe_nonneg
          exact (mul_le_mul_of_nonneg_left (activeMass_le_one hsn hρ s p β m)
            (div_nonneg hw_pos.le hcs_pos.le)).trans
            (by rw [mul_one]; exact div_le_div_of_nonneg_right hw_le hcs_pos.le)
      obtain ⟨β₀, hβ₀_hit⟩ := hShit_ne
      rcases Finset.mem_filter.mp hβ₀_hit with ⟨hβ₀C, x₀, hx₀U, hx₀B⟩
      have herase_sub : (Shit.erase β₀ : Set J) ⊆
          {γ ∈ σ α | γ ≠ β₀ ∧ ∃ x ∈ B β₀, ∃ y ∈ B γ, dist x y ≤ ρ α * Metric.diam (B α)} :=
        fun γ hγ ↦ by
          rcases Finset.mem_erase.mp hγ with ⟨hne, hγ_hit⟩
          rcases Finset.mem_filter.mp hγ_hit with ⟨hγC, y, hyU, hyB⟩
          exact ⟨(hsn.finite_sigma α).mem_toFinset.mp hγC, hne, x₀, hx₀B, y, hyB,
            (hU_dist x₀ hx₀U y hyU).trans htop.le⟩
      have herase_card : ((Shit.erase β₀).card : ℝ) ≤ c := by
        rw [← Set.ncard_coe_finset]
        exact (Nat.cast_le.mpr (Set.ncard_le_ncard herase_sub
          ((hsn.finite_sigma α).subset fun _ h ↦ h.1))).trans
          (hsep α hα_mem β₀ ((hsn.finite_sigma α).mem_toFinset.mp hβ₀C))
      have hcard_le : (Shit.card : ℝ) ≤ c + 1 := by
        have : ((Shit.erase β₀).card : ℝ) + 1 = (Shit.card : ℝ) := by
          exact_mod_cast Finset.card_erase_add_one hβ₀_hit
        linarith
      have hcs_pos := childWeightSum_pos hsn hρ s α
      have hwα_pos := nodeWeight_pos hsn hρ s α
      calc ∑ β ∈ Shit, (nodeWeight B ρ s β / childWeightSum hsn ρ s α) * activeMass hsn ρ s p β m
          ≤ ∑ _ ∈ Shit, (u ^ (s : ℝ) / childWeightSum hsn ρ s α) := Finset.sum_le_sum hchild_bound
        _ = (Shit.card : ℝ) * (u ^ (s : ℝ) / childWeightSum hsn ρ s α) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (c + 1) * (u ^ (s : ℝ) / childWeightSum hsn ρ s α) :=
            mul_le_mul_of_nonneg_right hcard_le (div_nonneg (Real.rpow_pos_of_pos hu_pos _).le
              hcs_pos.le)
        _ ≤ u ^ (s : ℝ) / nodeWeight B ρ s α := by
            rw [mul_div_assoc', div_le_div_iff₀ hcs_pos hwα_pos]
            calc (c + 1) * u ^ (s : ℝ) * nodeWeight B ρ s α
                = u ^ (s : ℝ) * ((c + 1) * nodeWeight B ρ s α) := by ring
              _ ≤ u ^ (s : ℝ) * childWeightSum hsn ρ s α :=
                  mul_le_mul_of_nonneg_left (hbranch α hα_mem) (Real.rpow_pos_of_pos hu_pos _).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hShit_ne, Finset.sum_empty]
      exact div_nonneg (Real.rpow_pos_of_pos hu_pos _).le (nodeWeight_pos hsn hρ s α).le

end SubtreeHelpers

private lemma exists_subset_of_iInter_subset_isOpen {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A : ℕ → Set Y} (hcomp : ∀ n, IsCompact (A n)) (hant : ∀ n, A (n + 1) ⊆ A n)
    {V : Set Y} (hV : IsOpen V) (hsub : (⋂ n, A n) ⊆ V) : ∃ N : ℕ, A N ⊆ V := by
  by_contra! hnot
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ A n ∩ Vᶜ) (fun n ↦ inter_subset_inter_left _ (hant n))
    (fun n ↦ Set.not_subset.mp (hnot n)) ((hcomp 0).inter_right hV.isClosed_compl)
    (fun n ↦ (hcomp n).isClosed.inter hV.isClosed_compl)
  exact (mem_iInter.mp hy 0).2 (hsub (mem_iInter.mpr fun n ↦ (mem_iInter.mp hy n).1))

private lemma ofReal_le_hausdorffMeasure_of_isCompact_cover {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {d R₀ W₀ : ℝ} (hd : 0 < d) (hR₀ : 0 < R₀)
    (hcover_bound : ∀ (ι : Type) (U : ι → Set Y) (u : ι → ℝ) (F : Finset ι),
      F.Nonempty → (∀ i ∈ F, IsOpen (U i)) → (∀ i ∈ F, 0 < u i ∧ u i < R₀) →
      (∀ i ∈ F, ∀ y₁ ∈ U i, ∀ y₂ ∈ U i, dist y₁ y₂ ≤ u i) →
      K ⊆ ⋃ i ∈ F, U i → W₀ ≤ ∑ i ∈ F, u i ^ d) : ENNReal.ofReal W₀ ≤ μH[d] K := by
  classical
  let r₀ : ℝ := R₀ / 2; have hr₀_pos : 0 < r₀ := half_pos hR₀
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀_pos) <|
    le_iInf₂ fun t hcov ↦ le_iInf fun ht ↦ ENNReal.le_of_forall_pos_le_add fun ε hε_pos _ ↦ ?_
  let Idx : Type := {n : ℕ // (K ∩ t n).Nonempty}
  have hediam_lt : ∀ i : Idx, Metric.ediam (t i.val) ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht i.val)
  have hex_η : ∀ i : Idx, ∃ η : ℝ, 0 < η ∧ Metric.diam (t i.val) + η < R₀ ∧
      (Metric.diam (t i.val) + η) ^ d ≤
        Metric.diam (t i.val) ^ d + (ε : ℝ) * (1 / 2 : ℝ) ^ (i.val + 1) := fun i ↦ by
    have hd_lt : Metric.diam (t i.val) < R₀ :=
      (ENNReal.toReal_le_of_le_ofReal hr₀_pos.le (ht i.val)).trans_lt (half_lt_self hR₀)
    have hδ_pos : 0 < (ε : ℝ) * (1 / 2 : ℝ) ^ (i.val + 1) :=
      mul_pos (NNReal.coe_pos.mpr hε_pos) (pow_pos (by norm_num) (i.val + 1))
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const (Metric.diam (t i.val)) d (Or.inr hd.le)) _ hδ_pos
    let η : ℝ := min (δ₁ / 2) ((R₀ - Metric.diam (t i.val)) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (half_pos (sub_pos.mpr hd_lt))
    have hlt := hball <| by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
    rw [Real.dist_eq] at hlt
    exact ⟨η, hη_pos, by linarith [min_le_right (δ₁ / 2) ((R₀ - Metric.diam (t i.val)) / 2)],
      by linarith [(abs_lt.mp hlt).2]⟩
  let η : Idx → ℝ := fun i ↦ (hex_η i).choose
  let u : Idx → ℝ := fun i ↦ Metric.diam (t i.val) + η i
  let U : Idx → Set Y := fun i ↦ ⋃ x ∈ t i.val, Metric.ball x (η i / 2)
  have hU_open : ∀ i : Idx, IsOpen (U i) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_dist : ∀ i : Idx, ∀ y₁ ∈ U i, ∀ y₂ ∈ U i, dist y₁ y₂ ≤ u i := fun i y₁ hy₁ y₂ hy₂ ↦ by
    rcases mem_iUnion₂.mp hy₁ with ⟨x₁, hx₁, hd₁⟩; rcases mem_iUnion₂.mp hy₂ with ⟨x₂, hx₂, hd₂⟩
    have hx_dist := Metric.dist_le_diam_of_mem
      (Metric.isBounded_iff_ediam_ne_top.mpr (hediam_lt i)) hx₁ hx₂
    have hy₂_lt : dist x₂ y₂ < η i / 2 := dist_comm x₂ y₂ ▸ Metric.mem_ball.mp hd₂
    have htri := dist_triangle4 y₁ x₁ x₂ y₂; dsimp only [u]; linarith [Metric.mem_ball.mp hd₁]
  have hK_cov_U : K ⊆ ⋃ i : Idx, U i := fun x hxK ↦ by
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov hxK)
    exact mem_iUnion.mpr ⟨⟨n, ⟨x, hxK, hxn⟩⟩, mem_iUnion₂.mpr
      ⟨x, hxn, Metric.mem_ball_self (half_pos (hex_η ⟨n, ⟨x, hxK, hxn⟩⟩).choose_spec.1)⟩⟩
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover U hU_open hK_cov_U
  have hF_ne : F.Nonempty := by
    by_contra hF_emp; rw [Finset.not_nonempty_iff_eq_empty.mp hF_emp] at hF_cov
    obtain ⟨x, hxK⟩ := hK_ne; simpa using hF_cov hxK
  have hmul : W₀ ≤ ∑ i ∈ F, u i ^ d := hcover_bound Idx U u F hF_ne (fun i _ ↦ hU_open i)
    (fun i _ ↦ ⟨add_pos_of_nonneg_of_pos Metric.diam_nonneg (hex_η i).choose_spec.1,
      (hex_η i).choose_spec.2.1⟩) (fun i _ ↦ hU_dist i) hF_cov
  let Fnat : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hgeom : ∑ i ∈ F, (1 / 2 : ℝ) ^ (i.val + 1) ≤ 1 := by
    have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_two.mul_right (1 / 2)).congr fun _ ↦ by ring
    have hmap : ∑ i ∈ F, (1 / 2 : ℝ) ^ (i.val + 1) = ∑ n ∈ Fnat, (1 / 2 : ℝ) ^ (n + 1) := by
      simp [Fnat]; rfl
    rw [hmap]
    exact (hsumm.sum_le_tsum Fnat fun _ _ ↦ by positivity).trans_eq <| by
      rw [show (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2) from
        (tsum_mul_right.symm.trans (tsum_congr fun n ↦ pow_succ (1 / 2 : ℝ) n)).symm,
        tsum_geometric_two]; norm_num
  have hW₀_le : W₀ ≤ (∑ i ∈ F, Metric.diam (t i.val) ^ d) + (ε : ℝ) := by
    have h1 := hmul.trans (Finset.sum_le_sum fun i _ ↦ (hex_η i).choose_spec.2.2)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1; nlinarith [ε.coe_nonneg]
  calc ENNReal.ofReal W₀
      ≤ ENNReal.ofReal ((∑ i ∈ F, Metric.diam (t i.val) ^ d) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hW₀_le
    _ = (∑ i ∈ F, ENNReal.ofReal (Metric.diam (t i.val) ^ d)) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
            ε.coe_nonneg,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _,
          ENNReal.ofReal_coe_nnreal]
    _ = (∑ n ∈ Fnat, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) + (ε : ℝ≥0∞) := by
        refine congrArg (· + (ε : ℝ≥0∞)) ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
          (Finset.sum_map F ⟨Subtype.val, Subtype.val_injective⟩
            (fun n ↦ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d)).symm)
        dsimp only [Function.Embedding.coeFn_mk]
        rw [ciSup_pos (i.property.mono inter_subset_right),
          ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hd.le,
          Metric.diam, ENNReal.ofReal_toReal (hediam_lt i)]
    _ ≤ (∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) + (ε : ℝ≥0∞) := by
        gcongr; exact sum_le_tsum Fnat

/-- **Weighted Hausdorff Measure Lower Bound**: Given a strictly nested self-similar structure
$(\sigma, B)$ whose nested limit set lies in $S \subseteq X$, an eventual index set
$J_0 \subseteq J$ entered by every $\sigma$-admissible sequence, and scale ratios
$\rho : J \to (0, 1)$ such that on $J_0$ every child $\beta \in \sigma(\alpha)$ has at most $c$
distinct siblings within distance $\rho(\alpha)\,\mathrm{diam}(B(\alpha))$ and
$(c + 1)(\rho(\alpha)\,\mathrm{diam}(B(\alpha)))^s \le
\sum_{\beta \in \sigma(\alpha)} (\rho(\beta)\,\mathrm{diam}(B(\beta)))^s$,
there exists a compact subset $K \subseteq S$ with $\mu_{\mathrm{H}}^s(K) > 0$. -/
theorem hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar_weighted
    {J X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty J]
    {σ : J → Set J} {B : J → Set X} {S : Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (hsub : nestedLimitSet σ B ⊆ S)
    {J₀ : Set J} (hJ₀ : ∀ α : ℕ → J, IsAdmissibleSeq σ α → ∃ N, ∀ k ≥ N, α k ∈ J₀)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) {c : ℝ} {s : ℝ≥0}
    (hsep : ∀ α ∈ J₀, ∀ β ∈ σ α,
      ({γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ ρ α * Metric.diam (B α)}.ncard : ℝ) ≤ c)
    (hbranch : ∀ α ∈ J₀,
      (c + 1) * (ρ α * Metric.diam (B α)) ^ (s : ℝ) ≤
        ∑ β ∈ (hsn.1 α).1.toFinset, (ρ β * Metric.diam (B β)) ^ (s : ℝ)) :
    ∃ K ⊆ S, IsCompact K ∧ 0 < μH[(s : ℝ)] K := by
  classical
  obtain ⟨α₀, _, hreach⟩ := exists_root_reachable_subset hsn.nonempty_sigma hJ₀
  let K : Set X := subtreeLimitSet hsn α₀
  have hK_comp : IsCompact K := isCompact_subtreeLimitSet hsn α₀
  have hK_ne : K.Nonempty := nonempty_subtreeLimitSet hsn α₀
  refine ⟨K, (subtreeLimitSet_subset_nestedLimitSet hsn α₀).trans hsub, hK_comp, ?_⟩
  rcases eq_zero_or_pos s with rfl | hs_pos
  · exact zero_lt_one.trans_le (Measure.one_le_hausdorffMeasure_zero_of_nonempty hK_ne)
  have hW₀_pos : 0 < nodeWeight B ρ s α₀ := nodeWeight_pos hsn hρ s α₀
  refine (ENNReal.ofReal_pos.mpr hW₀_pos).trans_le
    (ofReal_le_hausdorffMeasure_of_isCompact_cover hK_comp hK_ne (NNReal.coe_pos.mpr hs_pos)
      (mul_pos (hρ α₀).1 (diam_pos_of_isStrictlyNestedSelfSimilar hsn α₀)) ?_)
  intro ι U u F hF_ne hU_open hu_bounds hU_dist hF_cov
  obtain ⟨N₁, hN₁⟩ := exists_subset_of_iInter_subset_isOpen (isCompact_levelUnion hsn α₀)
    (levelUnion_succ_subset hsn α₀) (isOpen_biUnion hU_open) hF_cov
  obtain ⟨N₂, hN₂⟩ := exists_level_diam_le hsn α₀
    ((Finset.lt_inf'_iff hF_ne).mpr fun i hi ↦ (hu_bounds i hi).1)
  let N : ℕ := max N₁ N₂
  have hN_union : levelUnion hsn α₀ N ⊆ ⋃ i ∈ F, U i :=
    ((antitone_nat_of_succ_le (levelUnion_succ_subset hsn α₀)) (le_max_left N₁ N₂)).trans hN₁
  have hpt : ∀ w ∈ levelPaths hsn α₀ N,
      treeMass hsn ρ s α₀ w ≤
        ∑ i ∈ F, if (U i ∩ B (pathEnd α₀ w)).Nonempty then treeMass hsn ρ s α₀ w else 0 :=
    fun w hw ↦ by
      obtain ⟨x, hxB⟩ := hsn.nonempty_set (pathEnd α₀ w)
      rcases mem_iUnion₂.mp (hN_union (mem_iUnion₂.mpr ⟨w, hw, hxB⟩)) with ⟨i₀, hi₀, hxU⟩
      have hp₀ : (U i₀ ∩ B (pathEnd α₀ w)).Nonempty := ⟨x, hxU, hxB⟩
      refine (Finset.single_le_sum (fun i _ ↦ ?_) hi₀).trans_eq' (by simp only [hp₀, ↓reduceIte])
      split_ifs <;> [exact treeMass_nonneg hsn hρ s w α₀; exact le_rfl]
  have h1_le : (1 : ℝ) ≤ ∑ i ∈ F, u i ^ (s : ℝ) / nodeWeight B ρ s α₀ := by
    calc (1 : ℝ)
        = ∑ w ∈ levelPaths hsn α₀ N, treeMass hsn ρ s α₀ w :=
          (sum_levelPaths_treeMass hsn hρ s N α₀).symm
      _ ≤ ∑ w ∈ levelPaths hsn α₀ N, ∑ i ∈ F,
            if (U i ∩ B (pathEnd α₀ w)).Nonempty then treeMass hsn ρ s α₀ w else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ i ∈ F, activeMass hsn ρ s (fun γ ↦ (U i ∩ B γ).Nonempty) α₀ N := Finset.sum_comm
      _ ≤ ∑ i ∈ F, u i ^ (s : ℝ) / nodeWeight B ρ s α₀ := Finset.sum_le_sum fun i hiF ↦
          activeMass_le_of_isStrictlyNestedSelfSimilar hsn hρ hsep hbranch (hu_bounds i hiF).1
            (hU_dist i hiF) N α₀ hreach (fun w hw ↦
              ((mul_le_mul_of_nonneg_right (hρ _).2.le Metric.diam_nonneg).trans_eq
                (one_mul _)).trans ((hN₂ N (le_max_right N₁ N₂) w hw).trans
                  (Finset.inf'_le u hiF))) (hu_bounds i hiF).2
  have h := mul_le_mul_of_nonneg_right h1_le hW₀_pos.le
  rwa [one_mul, ← Finset.sum_div, div_mul_cancel₀ _ hW₀_pos.ne'] at h

/-- **Weighted Hausdorff Dimension Lower Bound**: Under the hypotheses of
`MeasureTheory.hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar_weighted`,
$s \le \dim_{\mathrm{H}}(S)$. -/
theorem le_dimH_of_isStrictlyNestedSelfSimilar_weighted
    {J X : Type*} [MetricSpace X] [Nonempty J] {σ : J → Set J} {B : J → Set X} {S : Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (hsub : nestedLimitSet σ B ⊆ S)
    {J₀ : Set J} (hJ₀ : ∀ α : ℕ → J, IsAdmissibleSeq σ α → ∃ N, ∀ k ≥ N, α k ∈ J₀)
    {ρ : J → ℝ} (hρ : ∀ α, 0 < ρ α ∧ ρ α < 1) {c : ℝ} {s : ℝ≥0}
    (hsep : ∀ α ∈ J₀, ∀ β ∈ σ α,
      ({γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ ρ α * Metric.diam (B α)}.ncard : ℝ) ≤ c)
    (hbranch : ∀ α ∈ J₀, (c + 1) * (ρ α * Metric.diam (B α)) ^ (s : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, (ρ β * Metric.diam (B β)) ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH S := by
  borelize X
  obtain ⟨K, hKS, _, hpos⟩ :=
    hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar_weighted hsn hsub hJ₀ hρ hsep hbranch
  exact le_dimH_of_hausdorffMeasure_ne_zero (hpos.trans_le (measure_mono hKS)).ne'

private lemma const_ratio_branch {J X : Type*} [MetricSpace X]
    {σ : J → Set J} {B : J → Set X} (hsn : IsStrictlyNestedSelfSimilar σ B)
    {ρ c : ℝ} (hρ : 0 < ρ) {s : ℝ≥0}
    (hbranch : ∀ α, (c + 1) * Metric.diam (B α) ^ (s : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, Metric.diam (B β) ^ (s : ℝ)) :
    ∀ α ∈ (Set.univ : Set J), (c + 1) * (ρ * Metric.diam (B α)) ^ (s : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, (ρ * Metric.diam (B β)) ^ (s : ℝ) := fun α _ ↦ by
  simp_rw [Real.mul_rpow hρ.le Metric.diam_nonneg, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbranch α) (Real.rpow_pos_of_pos hρ _).le

/-- **Unweighted Hausdorff Measure Lower Bound**: Specialization of
`MeasureTheory.hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar_weighted` to a constant scale
ratio $\rho \in (0, 1)$ and $J_0 = J$, where the common factor $\rho^s$ cancels from the branching
inequality. -/
theorem hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar
    {J X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty J]
    {σ : J → Set J} {B : J → Set X} {S : Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (hsub : nestedLimitSet σ B ⊆ S)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) {c : ℝ} {s : ℝ≥0}
    (hsep : ∀ α, ∀ β ∈ σ α,
      ({γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ ρ * Metric.diam (B α)}.ncard : ℝ) ≤ c)
    (hbranch : ∀ α, (c + 1) * Metric.diam (B α) ^ (s : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, Metric.diam (B β) ^ (s : ℝ)) :
    ∃ K ⊆ S, IsCompact K ∧ 0 < μH[(s : ℝ)] K :=
  hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar_weighted hsn hsub
    (fun _ _ ↦ ⟨0, fun _ _ ↦ trivial⟩) (fun _ ↦ hρ) (fun α _ β hβ ↦ hsep α β hβ)
    (const_ratio_branch hsn hρ.1 hbranch)

/-- **Unweighted Hausdorff Dimension Lower Bound**: Constant-$\rho$ specialization of
`MeasureTheory.le_dimH_of_isStrictlyNestedSelfSimilar_weighted`. -/
theorem le_dimH_of_isStrictlyNestedSelfSimilar
    {J X : Type*} [MetricSpace X] [Nonempty J] {σ : J → Set J} {B : J → Set X} {S : Set X}
    (hsn : IsStrictlyNestedSelfSimilar σ B) (hsub : nestedLimitSet σ B ⊆ S)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) {c : ℝ} {s : ℝ≥0}
    (hsep : ∀ α, ∀ β ∈ σ α,
      ({γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ ρ * Metric.diam (B α)}.ncard : ℝ) ≤ c)
    (hbranch : ∀ α, (c + 1) * Metric.diam (B α) ^ (s : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, Metric.diam (B β) ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH S := by
  borelize X
  obtain ⟨K, hKS, _, hpos⟩ :=
    hausdorffMeasure_pos_of_isStrictlyNestedSelfSimilar hsn hsub hρ hsep hbranch
  exact le_dimH_of_hausdorffMeasure_ne_zero (hpos.trans_le (measure_mono hKS)).ne'

/-- **Weighted Product Hausdorff Measure Lower Bound**: Given two weighted strictly nested
self-similar structures on $X_1$ and $X_2$ with exponents $s_1, s_2$ covering subsets of
$S_1 \subseteq X_1$ and $S_2 \subseteq X_2$, there exist compact subsets $K_1 \subseteq S_1$ and
$K_2 \subseteq S_2$ such that $\mu_{\mathrm{H}}^{s_1 + s_2}(K_1 \times K_2) > 0$. -/
theorem hausdorffMeasure_prod_pos_of_isStrictlyNestedSelfSimilar_weighted
    {J₁ X₁ J₂ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    [MeasurableSpace (X₁ × X₂)] [BorelSpace (X₁ × X₂)] [Nonempty J₁] [Nonempty J₂]
    {σ₁ : J₁ → Set J₁} {B₁ : J₁ → Set X₁} {S₁ : Set X₁}
    (hsn₁ : IsStrictlyNestedSelfSimilar σ₁ B₁) (hsub₁ : nestedLimitSet σ₁ B₁ ⊆ S₁)
    {J₁₀ : Set J₁} (hJ₁₀ : ∀ α : ℕ → J₁, IsAdmissibleSeq σ₁ α → ∃ N, ∀ k ≥ N, α k ∈ J₁₀)
    {ρ₁ : J₁ → ℝ} (hρ₁ : ∀ α, 0 < ρ₁ α ∧ ρ₁ α < 1) {c₁ : ℝ} {s₁ : ℝ≥0}
    (hsep₁ : ∀ α ∈ J₁₀, ∀ β ∈ σ₁ α,
      ({γ ∈ σ₁ α | γ ≠ β ∧ ∃ x ∈ B₁ β, ∃ y ∈ B₁ γ,
        dist x y ≤ ρ₁ α * Metric.diam (B₁ α)}.ncard : ℝ) ≤ c₁)
    (hbranch₁ : ∀ α ∈ J₁₀, (c₁ + 1) * (ρ₁ α * Metric.diam (B₁ α)) ^ (s₁ : ℝ) ≤
      ∑ β ∈ (hsn₁.1 α).1.toFinset, (ρ₁ β * Metric.diam (B₁ β)) ^ (s₁ : ℝ))
    {σ₂ : J₂ → Set J₂} {B₂ : J₂ → Set X₂} {S₂ : Set X₂}
    (hsn₂ : IsStrictlyNestedSelfSimilar σ₂ B₂) (hsub₂ : nestedLimitSet σ₂ B₂ ⊆ S₂)
    {J₂₀ : Set J₂} (hJ₂₀ : ∀ α : ℕ → J₂, IsAdmissibleSeq σ₂ α → ∃ N, ∀ k ≥ N, α k ∈ J₂₀)
    {ρ₂ : J₂ → ℝ} (hρ₂ : ∀ α, 0 < ρ₂ α ∧ ρ₂ α < 1) {c₂ : ℝ} {s₂ : ℝ≥0}
    (hsep₂ : ∀ α ∈ J₂₀, ∀ β ∈ σ₂ α,
      ({γ ∈ σ₂ α | γ ≠ β ∧ ∃ x ∈ B₂ β, ∃ y ∈ B₂ γ,
        dist x y ≤ ρ₂ α * Metric.diam (B₂ α)}.ncard : ℝ) ≤ c₂)
    (hbranch₂ : ∀ α ∈ J₂₀, (c₂ + 1) * (ρ₂ α * Metric.diam (B₂ α)) ^ (s₂ : ℝ) ≤
      ∑ β ∈ (hsn₂.1 α).1.toFinset, (ρ₂ β * Metric.diam (B₂ β)) ^ (s₂ : ℝ)) :
    ∃ K₁ ⊆ S₁, ∃ K₂ ⊆ S₂, IsCompact K₁ ∧ IsCompact K₂ ∧ 0 < μH[(s₁ + s₂ : ℝ)] (K₁ ×ˢ K₂) := by
  classical
  obtain ⟨α₁, _, hreach₁⟩ := exists_root_reachable_subset hsn₁.nonempty_sigma hJ₁₀
  obtain ⟨α₂, _, hreach₂⟩ := exists_root_reachable_subset hsn₂.nonempty_sigma hJ₂₀
  let K₁ := subtreeLimitSet hsn₁ α₁; let K₂ := subtreeLimitSet hsn₂ α₂
  have hK₁ := isCompact_subtreeLimitSet hsn₁ α₁; have hK₂ := isCompact_subtreeLimitSet hsn₂ α₂
  have hK_ne := (nonempty_subtreeLimitSet hsn₁ α₁).prod (nonempty_subtreeLimitSet hsn₂ α₂)
  refine ⟨K₁, (subtreeLimitSet_subset_nestedLimitSet hsn₁ α₁).trans hsub₁,
    K₂, (subtreeLimitSet_subset_nestedLimitSet hsn₂ α₂).trans hsub₂, hK₁, hK₂, ?_⟩
  rcases eq_zero_or_pos (s₁ + s₂) with hs_zero | hs_pos
  · rw [show ((s₁ : ℝ) + s₂) = 0 from mod_cast hs_zero]
    exact zero_lt_one.trans_le (Measure.one_le_hausdorffMeasure_zero_of_nonempty hK_ne)
  let W₀ : ℝ := nodeWeight B₁ ρ₁ s₁ α₁ * nodeWeight B₂ ρ₂ s₂ α₂
  have hW₀_pos : 0 < W₀ := mul_pos (nodeWeight_pos hsn₁ hρ₁ s₁ α₁) (nodeWeight_pos hsn₂ hρ₂ s₂ α₂)
  refine (ENNReal.ofReal_pos.mpr hW₀_pos).trans_le
    (ofReal_le_hausdorffMeasure_of_isCompact_cover (hK₁.prod hK₂) hK_ne
      (by exact_mod_cast hs_pos)
      (lt_min (mul_pos (hρ₁ α₁).1 (diam_pos_of_isStrictlyNestedSelfSimilar hsn₁ α₁))
        (mul_pos (hρ₂ α₂).1 (diam_pos_of_isStrictlyNestedSelfSimilar hsn₂ α₂))) ?_)
  intro ι U u F hF_ne hU_open hu_bounds hU_dist hF_cov
  have hprod_eq : (⋂ n, levelUnion hsn₁ α₁ n ×ˢ levelUnion hsn₂ α₂ n) = K₁ ×ˢ K₂ :=
    Set.ext fun ⟨_, _⟩ ↦ by simp [K₁, K₂, subtreeLimitSet, mem_iInter, forall_and]
  obtain ⟨N₁, hN₁⟩ := exists_subset_of_iInter_subset_isOpen
    (fun n ↦ (isCompact_levelUnion hsn₁ α₁ n).prod (isCompact_levelUnion hsn₂ α₂ n))
    (fun n ↦ prod_mono (levelUnion_succ_subset hsn₁ α₁ n) (levelUnion_succ_subset hsn₂ α₂ n))
    (isOpen_biUnion hU_open) (hprod_eq.trans_subset hF_cov)
  have hu_min_pos := (Finset.lt_inf'_iff hF_ne).mpr fun i hi ↦ (hu_bounds i hi).1
  obtain ⟨M₁, hM₁⟩ := exists_level_diam_le hsn₁ α₁ hu_min_pos
  obtain ⟨M₂, hM₂⟩ := exists_level_diam_le hsn₂ α₂ hu_min_pos
  let N : ℕ := max N₁ (max M₁ M₂)
  have hN_union : levelUnion hsn₁ α₁ N ×ˢ levelUnion hsn₂ α₂ N ⊆ ⋃ i ∈ F, U i :=
    (prod_mono ((antitone_nat_of_succ_le (levelUnion_succ_subset hsn₁ α₁)) (le_max_left _ _))
      ((antitone_nat_of_succ_le (levelUnion_succ_subset hsn₂ α₂)) (le_max_left _ _))).trans hN₁
  let p₁ : ι → J₁ → Prop := fun i γ ↦ ((Prod.fst '' U i) ∩ B₁ γ).Nonempty
  let p₂ : ι → J₂ → Prop := fun i γ ↦ ((Prod.snd '' U i) ∩ B₂ γ).Nonempty
  have hpt : ∀ w₁ ∈ levelPaths hsn₁ α₁ N, ∀ w₂ ∈ levelPaths hsn₂ α₂ N,
      treeMass hsn₁ ρ₁ s₁ α₁ w₁ * treeMass hsn₂ ρ₂ s₂ α₂ w₂ ≤
        ∑ i ∈ F, (if p₁ i (pathEnd α₁ w₁) then treeMass hsn₁ ρ₁ s₁ α₁ w₁ else 0) *
            (if p₂ i (pathEnd α₂ w₂) then treeMass hsn₂ ρ₂ s₂ α₂ w₂ else 0) :=
    fun w₁ hw₁ w₂ hw₂ ↦ by
      obtain ⟨x₁, hx₁⟩ := hsn₁.nonempty_set (pathEnd α₁ w₁)
      obtain ⟨x₂, hx₂⟩ := hsn₂.nonempty_set (pathEnd α₂ w₂)
      rcases mem_iUnion₂.mp (hN_union (mk_mem_prod (mem_iUnion₂.mpr ⟨w₁, hw₁, hx₁⟩)
        (mem_iUnion₂.mpr ⟨w₂, hw₂, hx₂⟩))) with ⟨i₀, hi₀, hxU⟩
      have hp₁₀ : p₁ i₀ (pathEnd α₁ w₁) := ⟨x₁, ⟨(x₁, x₂), hxU, rfl⟩, hx₁⟩
      have hp₂₀ : p₂ i₀ (pathEnd α₂ w₂) := ⟨x₂, ⟨(x₁, x₂), hxU, rfl⟩, hx₂⟩
      refine (Finset.single_le_sum (fun i _ ↦ mul_nonneg ?_ ?_) hi₀).trans_eq'
        (by simp only [hp₁₀, hp₂₀, ↓reduceIte])
      · split_ifs <;> [exact treeMass_nonneg hsn₁ hρ₁ s₁ w₁ α₁; exact le_rfl]
      · split_ifs <;> [exact treeMass_nonneg hsn₂ hρ₂ s₂ w₂ α₂; exact le_rfl]
  have h1_le : (1 : ℝ) ≤ ∑ i ∈ F, u i ^ ((s₁ : ℝ) + (s₂ : ℝ)) / W₀ := by
    calc (1 : ℝ)
        = (∑ w₁ ∈ levelPaths hsn₁ α₁ N, treeMass hsn₁ ρ₁ s₁ α₁ w₁) *
            (∑ w₂ ∈ levelPaths hsn₂ α₂ N, treeMass hsn₂ ρ₂ s₂ α₂ w₂) := by
          rw [sum_levelPaths_treeMass hsn₁ hρ₁ s₁ N α₁,
            sum_levelPaths_treeMass hsn₂ hρ₂ s₂ N α₂, mul_one]
      _ ≤ ∑ w₁ ∈ levelPaths hsn₁ α₁ N, ∑ w₂ ∈ levelPaths hsn₂ α₂ N, ∑ i ∈ F,
            (if p₁ i (pathEnd α₁ w₁) then treeMass hsn₁ ρ₁ s₁ α₁ w₁ else 0) *
              (if p₂ i (pathEnd α₂ w₂) then treeMass hsn₂ ρ₂ s₂ α₂ w₂ else 0) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_le_sum fun w₁ hw₁ ↦ Finset.sum_le_sum fun w₂ hw₂ ↦ hpt w₁ hw₁ w₂ hw₂
      _ = ∑ i ∈ F, activeMass hsn₁ ρ₁ s₁ (p₁ i) α₁ N * activeMass hsn₂ ρ₂ s₂ (p₂ i) α₂ N := by
          rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [activeMass, activeMass, Finset.sum_mul_sum]
      _ ≤ ∑ i ∈ F, u i ^ ((s₁ : ℝ) + (s₂ : ℝ)) / W₀ := Finset.sum_le_sum fun i hiF ↦ by
          have h₁ := activeMass_le_of_isStrictlyNestedSelfSimilar hsn₁ hρ₁ hsep₁ hbranch₁
            (U := Prod.fst '' U i) (hu_bounds i hiF).1
            (fun _ ⟨q₁, hq₁, e₁⟩ _ ⟨q₂, hq₂, e₂⟩ ↦
              e₁ ▸ e₂ ▸ (le_max_left _ _).trans (hU_dist i hiF q₁ hq₁ q₂ hq₂)) N α₁ hreach₁
            (fun w₁ hw₁ ↦ ((mul_le_mul_of_nonneg_right (hρ₁ _).2.le Metric.diam_nonneg).trans_eq
              (one_mul _)).trans ((hM₁ N ((le_max_left M₁ M₂).trans (le_max_right _ _))
                w₁ hw₁).trans (Finset.inf'_le u hiF)))
            ((hu_bounds i hiF).2.trans_le (min_le_left _ _))
          have h₂ := activeMass_le_of_isStrictlyNestedSelfSimilar hsn₂ hρ₂ hsep₂ hbranch₂
            (U := Prod.snd '' U i) (hu_bounds i hiF).1
            (fun _ ⟨q₁, hq₁, e₁⟩ _ ⟨q₂, hq₂, e₂⟩ ↦
              e₁ ▸ e₂ ▸ (le_max_right _ _).trans (hU_dist i hiF q₁ hq₁ q₂ hq₂)) N α₂ hreach₂
            (fun w₂ hw₂ ↦ ((mul_le_mul_of_nonneg_right (hρ₂ _).2.le Metric.diam_nonneg).trans_eq
              (one_mul _)).trans ((hM₂ N ((le_max_right M₁ M₂).trans (le_max_right _ _))
                w₂ hw₂).trans (Finset.inf'_le u hiF)))
            ((hu_bounds i hiF).2.trans_le (min_le_right _ _))
          calc activeMass hsn₁ ρ₁ s₁ (p₁ i) α₁ N * activeMass hsn₂ ρ₂ s₂ (p₂ i) α₂ N
              ≤ (u i ^ (s₁ : ℝ) / nodeWeight B₁ ρ₁ s₁ α₁) *
                  (u i ^ (s₂ : ℝ) / nodeWeight B₂ ρ₂ s₂ α₂) :=
                mul_le_mul h₁ h₂ (activeMass_nonneg hsn₂ hρ₂ s₂ (p₂ i) α₂ N)
                  (div_nonneg (Real.rpow_pos_of_pos (hu_bounds i hiF).1 _).le
                    (nodeWeight_pos hsn₁ hρ₁ s₁ α₁).le)
            _ = u i ^ ((s₁ : ℝ) + (s₂ : ℝ)) / W₀ := by
                rw [div_mul_div_comm, ← Real.rpow_add (hu_bounds i hiF).1]
  have h := mul_le_mul_of_nonneg_right h1_le hW₀_pos.le
  rwa [one_mul, ← Finset.sum_div, div_mul_cancel₀ _ hW₀_pos.ne'] at h

/-- **Weighted Product Hausdorff Dimension Lower Bound**: Under the hypotheses of
`MeasureTheory.hausdorffMeasure_prod_pos_of_isStrictlyNestedSelfSimilar_weighted`,
$s_1 + s_2 \le \dim_{\mathrm{H}}(S_1 \times S_2)$. -/
theorem le_dimH_prod_of_isStrictlyNestedSelfSimilar_weighted
    {J₁ X₁ J₂ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂] [Nonempty J₁] [Nonempty J₂]
    {σ₁ : J₁ → Set J₁} {B₁ : J₁ → Set X₁} {S₁ : Set X₁}
    (hsn₁ : IsStrictlyNestedSelfSimilar σ₁ B₁) (hsub₁ : nestedLimitSet σ₁ B₁ ⊆ S₁)
    {J₁₀ : Set J₁} (hJ₁₀ : ∀ α : ℕ → J₁, IsAdmissibleSeq σ₁ α → ∃ N, ∀ k ≥ N, α k ∈ J₁₀)
    {ρ₁ : J₁ → ℝ} (hρ₁ : ∀ α, 0 < ρ₁ α ∧ ρ₁ α < 1) {c₁ : ℝ} {s₁ : ℝ≥0}
    (hsep₁ : ∀ α ∈ J₁₀, ∀ β ∈ σ₁ α,
      ({γ ∈ σ₁ α | γ ≠ β ∧ ∃ x ∈ B₁ β, ∃ y ∈ B₁ γ,
        dist x y ≤ ρ₁ α * Metric.diam (B₁ α)}.ncard : ℝ) ≤ c₁)
    (hbranch₁ : ∀ α ∈ J₁₀, (c₁ + 1) * (ρ₁ α * Metric.diam (B₁ α)) ^ (s₁ : ℝ) ≤
      ∑ β ∈ (hsn₁.1 α).1.toFinset, (ρ₁ β * Metric.diam (B₁ β)) ^ (s₁ : ℝ))
    {σ₂ : J₂ → Set J₂} {B₂ : J₂ → Set X₂} {S₂ : Set X₂}
    (hsn₂ : IsStrictlyNestedSelfSimilar σ₂ B₂) (hsub₂ : nestedLimitSet σ₂ B₂ ⊆ S₂)
    {J₂₀ : Set J₂} (hJ₂₀ : ∀ α : ℕ → J₂, IsAdmissibleSeq σ₂ α → ∃ N, ∀ k ≥ N, α k ∈ J₂₀)
    {ρ₂ : J₂ → ℝ} (hρ₂ : ∀ α, 0 < ρ₂ α ∧ ρ₂ α < 1) {c₂ : ℝ} {s₂ : ℝ≥0}
    (hsep₂ : ∀ α ∈ J₂₀, ∀ β ∈ σ₂ α,
      ({γ ∈ σ₂ α | γ ≠ β ∧ ∃ x ∈ B₂ β, ∃ y ∈ B₂ γ,
        dist x y ≤ ρ₂ α * Metric.diam (B₂ α)}.ncard : ℝ) ≤ c₂)
    (hbranch₂ : ∀ α ∈ J₂₀, (c₂ + 1) * (ρ₂ α * Metric.diam (B₂ α)) ^ (s₂ : ℝ) ≤
      ∑ β ∈ (hsn₂.1 α).1.toFinset, (ρ₂ β * Metric.diam (B₂ β)) ^ (s₂ : ℝ)) :
    (s₁ + s₂ : ℝ≥0∞) ≤ dimH (S₁ ×ˢ S₂) := by
  borelize (X₁ × X₂)
  obtain ⟨K₁, hK₁S, K₂, hK₂S, _, _, hpos⟩ :=
    hausdorffMeasure_prod_pos_of_isStrictlyNestedSelfSimilar_weighted
      hsn₁ hsub₁ hJ₁₀ hρ₁ hsep₁ hbranch₁ hsn₂ hsub₂ hJ₂₀ hρ₂ hsep₂ hbranch₂
  have hpos_sum : 0 < μH[((s₁ + s₂ : ℝ≥0) : ℝ)] (K₁ ×ˢ K₂) := by simpa [NNReal.coe_add] using hpos
  simpa [ENNReal.coe_add] using
    le_dimH_of_hausdorffMeasure_ne_zero (hpos_sum.trans_le (measure_mono (prod_mono hK₁S hK₂S))).ne'

end LowerBound

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Child index $\langle k + 1, b i + j \rangle$ of a $b$-adic index $\langle k, i \rangle$. -/
def adicChild (b : ℕ) (p : Σ k : ℕ, Fin (b ^ k)) (j : Fin b) : Σ k : ℕ, Fin (b ^ k) :=
  ⟨p.1 + 1, ⟨b * p.2.val + j.val, by rw [pow_succ']; nlinarith [p.2.isLt, j.isLt]⟩⟩

/-- Child index set of a level-$k$ $b$-adic subinterval $\langle k, i \rangle$ in $[0, 1]$. -/
def adicChildren (b : ℕ) (p : Σ k : ℕ, Fin (b ^ k)) : Set (Σ k : ℕ, Fin (b ^ k)) :=
  Set.range (adicChild b p)

theorem adicChildren_def (b : ℕ) (p : Σ k : ℕ, Fin (b ^ k)) :
    adicChildren b p = Set.range (adicChild b p) := rfl

@[simp, grind =]
theorem mem_adicChildren_iff {b : ℕ} {p q : Σ k : ℕ, Fin (b ^ k)} :
    q ∈ adicChildren b p ↔ ∃ j : Fin b, adicChild b p j = q := .rfl

/-- Closed $b$-adic subinterval $[i / b^k, (i + 1) / b^k] \subseteq [0, 1]$. -/
noncomputable def adicInterval (b : ℕ) (p : Σ k : ℕ, Fin (b ^ k)) : Set ℝ :=
  Set.Icc ((p.2.val : ℝ) / (b : ℝ) ^ p.1) (((p.2.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1)

theorem adicInterval_def (b : ℕ) (p : Σ k : ℕ, Fin (b ^ k)) :
    adicInterval b p =
      Set.Icc ((p.2.val : ℝ) / (b : ℝ) ^ p.1) (((p.2.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1) := rfl

@[simp, grind =]
theorem mem_adicInterval_iff {b : ℕ} {p : Σ k : ℕ, Fin (b ^ k)} {x : ℝ} :
    x ∈ adicInterval b p ↔
      (p.2.val : ℝ) / (b : ℝ) ^ p.1 ≤ x ∧ x ≤ ((p.2.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1 :=
  Set.mem_Icc

private lemma adicChild_injective {b : ℕ} (p : Σ k : ℕ, Fin (b ^ k)) :
    Function.Injective (adicChild b p) := fun _ _ h ↦ by
  have h2 := congrArg (fun x : Σ k : ℕ,
    Fin (b ^ k) ↦ x.2.val) h; dsimp [adicChild] at h2; ext; omega

private lemma diam_adicInterval {b : ℕ} (hb : 1 ≤ b) (p : Σ k : ℕ, Fin (b ^ k)) :
    Metric.diam (adicInterval b p) = 1 / (b : ℝ) ^ p.1 := by
  have hpow : (0 : ℝ) < (b : ℝ) ^ p.1 := pow_pos (by exact_mod_cast hb) _
  rw [adicInterval_def, Real.diam_Icc (div_le_div_of_nonneg_right (by norm_cast; omega) hpow.le)]
  push_cast; ring

private lemma adicInterval_subset_Icc {b : ℕ} (hb : 1 ≤ b) (p : Σ k : ℕ, Fin (b ^ k)) :
    adicInterval b p ⊆ Set.Icc 0 1 := fun _ hx ↦ by
  have hpow : (0 : ℝ) < (b : ℝ) ^ p.1 := pow_pos (by exact_mod_cast hb) _
  rw [mem_adicInterval_iff] at hx
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hpow.le) hx.1,
    hx.2.trans (by rw [div_le_one hpow]; exact_mod_cast p.2.isLt)⟩

/-- **Negative Witness**: A constant singleton family cannot form a strictly nested self-similar
structure on any nonempty index type. -/
theorem not_isStrictlyNestedSelfSimilar_singleton {J X : Type*} [Nonempty J] [MetricSpace X]
    (σ : J → Set J) (x : X) :
    ¬ IsStrictlyNestedSelfSimilar σ (fun _ ↦ ({x} : Set X)) := fun hsn ↦ by
  have hpos := diam_pos_of_isStrictlyNestedSelfSimilar hsn (Classical.arbitrary J); simp at hpos

/-- **Positive Witness**: For every base $b \ge 2$, the $b$-adic subdivision
$(\mathrm{adicChildren}\ b, \mathrm{adicInterval}\ b)$ is a strictly nested self-similar structure
on $[0, 1] \subseteq \mathbb{R}$. -/
theorem isStrictlyNestedSelfSimilar_adic {b : ℕ} (hb : 2 ≤ b) :
    IsStrictlyNestedSelfSimilar (adicChildren b) (adicInterval b) := by
  have hb1 : 1 ≤ b := le_trans (by decide) hb
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hb_real : (1 : ℝ) < b := by exact_mod_cast hb
  refine ⟨fun _ ↦ ⟨Set.finite_range _, Set.range_nonempty _⟩, fun p ↦ ?_, ?_, ?_⟩
  · have hpow : (0 : ℝ) < (b : ℝ) ^ p.1 := pow_pos (by linarith) _
    exact ⟨Set.nonempty_Icc.mpr (div_le_div_of_nonneg_right (by norm_cast; omega) hpow.le),
      isCompact_Icc⟩
  · rintro p q ⟨j, rfl⟩
    have hpow : (0 : ℝ) < (b : ℝ) ^ p.1 := pow_pos (by linarith) _
    have hb_pos : (0 : ℝ) < b := by linarith
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [mem_adicInterval_iff] at hx ⊢; dsimp only [adicChild] at hx
      refine ⟨le_trans ?_ hx.1, hx.2.trans ?_⟩
      · rw [pow_succ, div_le_div_iff₀ hpow (mul_pos hpow hb_pos)]; push_cast
        nlinarith [hpow.le, show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _]
      · rw [pow_succ, div_le_div_iff₀ (mul_pos hpow hb_pos) hpow]; push_cast
        nlinarith [hpow.le, show (j.val : ℝ) + 1 ≤ b from by exact_mod_cast j.isLt]
    · rw [diam_adicInterval hb1, diam_adicInterval hb1]; dsimp only [adicChild]; rw [pow_succ]
      exact div_lt_div_of_pos_left zero_lt_one hpow (lt_mul_of_one_lt_right hpow hb_real)
  · intro α hα
    have hfst : ∀ k, (α k).1 = (α 0).1 + k := fun k ↦ Nat.rec rfl
      (fun k ih ↦ by obtain ⟨_, hj⟩ := hα k; rw [← hj]; simp [adicChild, ih, add_assoc]) k
    rw [show (fun k ↦ Metric.diam (adicInterval b (α k))) =
        fun k ↦ (1 / (b : ℝ) ^ (α 0).1) * ((b : ℝ)⁻¹) ^ k from funext fun k ↦ by
          rw [diam_adicInterval hb1, hfst k, pow_add, inv_pow]; ring,
      ← mul_zero (1 / (b : ℝ) ^ (α 0).1)]
    exact tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb_real))

/-- **Covering Witness**: For every base $b \ge 2$, the $b$-adic subdivision forms a self-similar
covering of $[0, 1]$. -/
theorem isSelfSimilarCovering_adic_Icc {b : ℕ} (hb : 2 ≤ b) :
    IsSelfSimilarCovering (adicChildren b) (adicInterval b) (Set.Icc (0 : ℝ) 1) := by
  intro θ hθ; have hsn := isStrictlyNestedSelfSimilar_adic hb
  have hstep : ∀ p : Σ k : ℕ, Fin (b ^ k), θ ∈ adicInterval b p →
      ∃ q ∈ adicChildren b p, θ ∈ adicInterval b q := fun ⟨k, i⟩ hp ↦ by
    rw [mem_adicInterval_iff] at hp
    have hpow : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (by positivity) k
    have hb_pos : (0 : ℝ) < b := by positivity
    have aux : ∀ n : ℕ, θ ≤ ((b * i.val + (n + 1) : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) →
        ∃ j ≤ n, ((b * i.val + j : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) ≤ θ ∧
          θ ≤ ((b * i.val + j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) := fun n ↦ by
      induction n with
      | zero => intro hle; exact ⟨0, le_rfl, (by rw [pow_succ]; push_cast; field_simp; ring :
          (i.val : ℝ) / (b : ℝ) ^ k = ((b * i.val + 0 : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) ▸ hp.1,
          by simpa using hle⟩
      | succ n ih =>
        intro hle; rcases le_or_gt θ (((b * i.val + (n + 1) : ℕ) : ℝ) / (b : ℝ) ^ (k +
          1)) with h | h
        · obtain ⟨j, hj, hlo, hhi⟩ := ih h; exact ⟨j, Nat.le_succ_of_le hj, hlo, hhi⟩
        · exact ⟨n + 1, le_rfl, h.le, by simpa [add_assoc] using hle⟩
    obtain ⟨j, hj, hlo, hhi⟩ := aux (b - 1) <| by
      rw [show (b - 1 + 1 : ℕ) = b by omega,
        show ((b * i.val + b : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) = ((i.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ k by
          rw [pow_succ]; push_cast; field_simp]; exact hp.2
    exact ⟨adicChild b ⟨k, i⟩ ⟨j, by omega⟩, ⟨⟨j, by omega⟩, rfl⟩,
      mem_adicInterval_iff.mpr ⟨hlo, hhi⟩⟩
  let seq : ℕ → {p : Σ k : ℕ, Fin (b ^ k) // θ ∈ adicInterval b p} :=
    Nat.rec ⟨⟨0, ⟨0, by simp⟩⟩, by simpa [adicInterval_def] using hθ⟩ fun _ cur ↦
      ⟨(hstep cur.val cur.property).choose, (hstep cur.val cur.property).choose_spec.2⟩
  let α : ℕ → Σ k : ℕ, Fin (b ^ k) := fun k ↦ (seq k).val
  have hα : IsAdmissibleSeq (adicChildren b) α :=
    fun k ↦ (hstep (seq k).val (seq k).property).choose_spec.1
  obtain ⟨θ', hθ', huniq⟩ := existsUnique_mem_iInter_of_isStrictlyNestedSelfSimilar hsn hα
  have hθ_eq : θ = θ' := huniq θ (mem_iInter.mpr fun k ↦ (seq k).property)
  exact ⟨α, hα, hsn.tendsto_diam hα, Set.ext fun x ↦
    ⟨fun hx ↦ by rw [mem_singleton_iff, hθ_eq]; exact huniq x hx,
     fun hx ↦ by rw [mem_singleton_iff.mp hx, hθ_eq]; exact hθ'⟩⟩

/-- **Self-Similar Covering Dimension Calculation**: Applying the upper and lower self-similar
covering bounds recovers $\dim_{\mathrm{H}}([0, 1]) = 1$. -/
theorem dimH_Icc_zero_one_via_selfSimilarCovering : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine dimH_le_of_isSelfSimilarCovering (isSelfSimilarCovering_adic_Icc (b := 2) le_rfl)
      (fun _ ↦ isCompact_Icc.isBounded) zero_lt_one fun p ↦ ?_
    have hdiam : ∀ q : Σ k : ℕ, Fin (2 ^ k),
        Metric.ediam (adicInterval 2 q) = ENNReal.ofReal (1 / (2 : ℝ) ^ q.1) := fun q ↦
      (ENNReal.ofReal_toReal isCompact_Icc.isBounded.ediam_ne_top).symm.trans
        (congrArg ENNReal.ofReal (diam_adicInterval (by decide : 1 ≤ 2) q))
    simp only [NNReal.coe_one, ENNReal.rpow_one]
    rw [adicChildren_def, ← (Equiv.ofInjective (adicChild 2 p) (adicChild_injective p)).tsum_eq
        (fun q ↦ Metric.ediam (adicInterval 2 q.val)), tsum_fintype]
    simp only [Equiv.ofInjective_apply, hdiam, adicChild, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, pow_succ]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; push_cast; field_simp)
  · have hlt_all : ∀ s : ℝ≥0, s < 1 → (s : ℝ≥0∞) ≤ dimH (Set.Icc (0 : ℝ) 1) := fun s hs ↦ by
      obtain ⟨N, hN⟩ := (((tendsto_rpow_atTop (sub_pos.mpr (NNReal.coe_lt_one.mpr hs))).comp
        tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop (3 : ℝ))).exists_forall_of_atTop
      let b := max N 3
      have hb2 : 2 ≤ b := le_trans (by decide) (le_max_right N 3)
      have hb1 : 1 ≤ b := le_trans (by decide) hb2
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
      have hbr : (3 : ℝ) ≤ (b : ℝ) ^ (1 - (s : ℝ)) := hN b (le_max_left _ _)
      have : Nonempty (Σ k : ℕ, Fin (b ^ k)) := ⟨⟨0, ⟨0, by simp⟩⟩⟩
      have hsn := isStrictlyNestedSelfSimilar_adic hb2
      have hsub : nestedLimitSet (adicChildren b) (adicInterval b) ⊆ Set.Icc 0 1 :=
        fun θ ⟨α, _, hI⟩ ↦
          adicInterval_subset_Icc hb1 (α 0) (mem_iInter.mp (hI.symm ▸ Set.mem_singleton θ) 0)
      have hsep : ∀ p, ∀ q ∈ adicChildren b p,
          ({r ∈ adicChildren b p | r ≠ q ∧ ∃ x ∈ adicInterval b q, ∃ y ∈ adicInterval b r,
            dist x y ≤ (1 / (2 * (b : ℝ))) * Metric.diam (adicInterval b p)}.ncard : ℝ) ≤ 2 := by
        rintro p q ⟨j₁, rfl⟩
        let S₀ : Set (Σ k : ℕ, Fin (b ^ k)) :=
          {adicChild b p ⟨j₁.val - 1, by omega⟩, adicChild b p ⟨min (b - 1) (j₁.val + 1), by omega⟩}
        have hS_sub : {r ∈ adicChildren b p | r ≠ adicChild b p j₁ ∧
            ∃ x ∈ adicInterval b (adicChild b p j₁), ∃ y ∈ adicInterval b r,
              dist x y ≤ (1 / (2 * (b : ℝ))) * Metric.diam (adicInterval b p)} ⊆ S₀ := by
          rintro r ⟨⟨j₂, rfl⟩, hne, x, hx, y, hy, hdist⟩
          rw [mem_adicInterval_iff] at hx hy; rw [diam_adicInterval hb1] at hdist
          have hpow1 : (0 : ℝ) < (b : ℝ) ^ (p.1 + 1) := pow_pos hb_pos _
          have hbound : |(x - y) * (b : ℝ) ^ (p.1 + 1)| < 1 := by
            rw [abs_mul, abs_of_pos hpow1, ← Real.dist_eq, pow_succ]
            have hle : dist x y * ((b : ℝ) ^ p.1 * b) ≤ 1 / 2 :=
              (mul_le_mul_of_nonneg_right hdist (by positivity)).trans_eq (by field_simp)
            linarith
          have hx0 := (div_le_iff₀ hpow1).mp (by simpa [adicChild] using hx.1)
          have hx' := (le_div_iff₀ hpow1).mp (by simpa [adicChild] using hx.2)
          have hy0 := (div_le_iff₀ hpow1).mp (by simpa [adicChild] using hy.1)
          have hy' := (le_div_iff₀ hpow1).mp (by simpa [adicChild] using hy.2)
          have hdiff := abs_lt.mp hbound
          have h1 : (j₁.val : ℤ) - (j₂.val : ℤ) < 2 := by
            exact_mod_cast (by linarith : (j₁.val : ℝ) - j₂.val < 2)
          have h2 : -(2 : ℤ) < (j₁.val : ℤ) - (j₂.val : ℤ) := by
            exact_mod_cast (by linarith : -(2 : ℝ) < j₁.val - j₂.val)
          have hne_j : j₂.val ≠ j₁.val := fun heq ↦ hne (congrArg (adicChild b p) (Fin.ext heq))
          rcases (by omega : j₂.val = j₁.val - 1 ∨ j₂.val = min (b - 1) (j₁.val + 1)) with h | h
          · left; exact congrArg (adicChild b p) (Fin.ext (by omega))
          · right; exact congrArg (adicChild b p) (Fin.ext (by omega))
        exact (Nat.cast_le.mpr ((Set.ncard_le_ncard hS_sub (Set.toFinite S₀)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))).trans (by norm_num)
      have hbranch : ∀ p, (2 + 1 : ℝ) * Metric.diam (adicInterval b p) ^ (s : ℝ) ≤
          ∑ q ∈ (hsn.1 p).1.toFinset, Metric.diam (adicInterval b q) ^ (s : ℝ) := fun p ↦ by
        rw [show (hsn.1 p).1.toFinset = Finset.univ.image (adicChild b p) by
          ext q; simp [adicChildren_def], Finset.sum_image fun _ _ _ _ h ↦ adicChild_injective p h]
        simp only [diam_adicInterval hb1, adicChild, one_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, pow_succ]
        have hpow : (0 : ℝ) < (b : ℝ) ^ p.1 := pow_pos hb_pos _
        rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hpow.le) (inv_nonneg.mpr hb_pos.le)]
        refine (mul_le_mul_of_nonneg_right (by linarith : (2 + 1 : ℝ) ≤ (b : ℝ) ^ (1 - (s : ℝ)))
          (Real.rpow_nonneg (inv_nonneg.mpr hpow.le) _)).trans_eq ?_
        rw [Real.rpow_sub hb_pos, Real.rpow_one, Real.inv_rpow hb_pos.le, div_eq_mul_inv]; ring
      exact le_dimH_of_isStrictlyNestedSelfSimilar hsn hsub
        ⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 * b)⟩
        hsep hbranch
    by_contra! hlt
    have hne_top : dimH (Set.Icc (0 : ℝ) 1) ≠ ⊤ := ne_top_of_lt hlt
    let d : ℝ≥0 := (dimH (Set.Icc (0 : ℝ) 1)).toNNReal
    have hd_lt : (d : ℝ) < 1 := NNReal.coe_lt_one.mpr
      (ENNReal.coe_lt_one_iff.mp ((ENNReal.coe_toNNReal hne_top).symm ▸ hlt))
    have hle := hlt_all ((d + 1) / 2) (NNReal.coe_lt_one.mp (by push_cast; linarith))
    rw [← ENNReal.coe_toNNReal hne_top, ENNReal.coe_le_coe] at hle
    have hle' : ((d : ℝ) + 1) / 2 ≤ d := by exact_mod_cast hle
    linarith

end Witnesses

end MeasureTheory
