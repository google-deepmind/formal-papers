module

public import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
public import PaperLib.Topology.Hyperspace.CompactLimits

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Pointwise Berge Semicontinuity and Monotone Kuratowski Limits

This module complements `PaperLib.MeasureTheory.Constructions.UscMaximumSelection` and
`PaperLib.Topology.Hyperspace.CompactLimits` with:

1. **Painlevé–Kuratowski limit of a monotone sequence of sets** (`TopologicalSpace.seqSetLiminf`
   and `TopologicalSpace.seqSetLimsup`): on an arbitrary topological space, any increasing sequence
   $C_0 \subseteq C_1 \subseteq \dots$ has both sequential Kuratowski limits equal to
   $\overline{\bigcup_{n \in \mathbb{N}} C_n}$.
2. **Extended-real infimum correspondence (`PaperLib.MeasureTheory.erealCorrespondenceInf`)**: dual
   to `MeasureTheory.erealCorrespondenceSup`, with complete definitional, order, and
   negation-duality APIs (`erealCorrespondenceInf_eq_neg_erealCorrespondenceSup`).
3. **Pointwise Berge maximum and minimum half-theorems**:
   - Lower semicontinuity of `erealCorrespondenceSup` at $t_0$ (and within $S$ at $t_0$) from lower
     hemicontinuity of $\Gamma$ at $t_0$ and lower semicontinuity of $F$ along $\{t_0\} \times
     \Gamma(t_0)$, **without** any compactness hypothesis.
   - Upper semicontinuity of `erealCorrespondenceSup` at $t_0$ (and within $S$ at $t_0$) from upper
     hemicontinuity of $\Gamma$ at $t_0$, upper semicontinuity of $F$ along $\{t_0\} \times
     \Gamma(t_0)$, and compactness of the **single** fiber $\Gamma(t_0)$ (removing the global
     compactness assumption on $\Gamma(t')$ at nearby $t'$).
   - Dual upper and lower semicontinuity theorems for `erealCorrespondenceInf`.
4. **Concrete sharpness witnesses on `ℝ`**: illustrating failure of lower semicontinuity without
   lower hemicontinuity and failure of upper semicontinuity without compactness of $\Gamma(t_0)$.

## Main declarations

- `PaperLib.TopologicalSpace.seqSetLiminf_of_monotone`,
  `PaperLib.TopologicalSpace.seqSetLimsup_of_monotone`,
  `PaperLib.TopologicalSpace.seqSetLiminf_eq_seqSetLimsup_of_monotone`.
- `PaperLib.MeasureTheory.erealCorrespondenceInf`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_apply`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_def`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_eq_sInf_image`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_empty`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_le`,
  `PaperLib.MeasureTheory.le_erealCorrespondenceInf_iff`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_anti_left`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_mono_right`,
  `PaperLib.MeasureTheory.erealCorrespondenceInf_eq_neg_erealCorrespondenceSup`,
  `PaperLib.MeasureTheory.erealCorrespondenceSup_eq_neg_erealCorrespondenceInf`.
- Pointwise Berge theorems (in `PaperLib.MeasureTheory`):
  `lowerSemicontinuousWithinAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt`,
  `lowerSemicontinuousWithinAt_erealCorrespondenceSup`,
  `lowerSemicontinuousAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt`,
  `lowerSemicontinuousAt_erealCorrespondenceSup`,
  `lowerSemicontinuousOn_erealCorrespondenceSup_of_lowerSemicontinuousOn`,
  `lowerSemicontinuous_erealCorrespondenceSup_of_lowerSemicontinuousOn`,
  `lowerSemicontinuous_erealCorrespondenceSup`,
  `upperSemicontinuousWithinAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt`,
  `upperSemicontinuousWithinAt_erealCorrespondenceSup`,
  `upperSemicontinuousAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt`,
  `upperSemicontinuousAt_erealCorrespondenceSup`,
  `upperSemicontinuousOn_erealCorrespondenceSup_of_upperSemicontinuousOn`,
  `upperSemicontinuousWithinAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt`,
  `upperSemicontinuousWithinAt_erealCorrespondenceInf`,
  `upperSemicontinuousAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt`,
  `upperSemicontinuousAt_erealCorrespondenceInf`,
  `upperSemicontinuousOn_erealCorrespondenceInf_of_upperSemicontinuousOn`,
  `upperSemicontinuous_erealCorrespondenceInf_of_upperSemicontinuousOn`,
  `upperSemicontinuous_erealCorrespondenceInf`,
  `lowerSemicontinuousWithinAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt`,
  `lowerSemicontinuousWithinAt_erealCorrespondenceInf`,
  `lowerSemicontinuousAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt`,
  `lowerSemicontinuousAt_erealCorrespondenceInf`,
  `lowerSemicontinuousOn_erealCorrespondenceInf_of_lowerSemicontinuousOn`,
  `lowerSemicontinuous_erealCorrespondenceInf_of_lowerSemicontinuousOn`,
  `lowerSemicontinuous_erealCorrespondenceInf`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*, 3rd ed.,
  Springer, 2006, doi:10.1007/978-3-662-03961-8.
- W. W. Hogan, *Point-to-set maps in mathematical programming*, SIAM Review **15** (1973), no. 3,
  591–603, doi:10.1137/1015073.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  doi:10.1002/9780470316962.
* Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison Functions*,
  arXiv:2408.14440 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace PaperLib.TopologicalSpace

section MonotoneKuratowski

open _root_.TopologicalSpace

variable {X : Type*} [_root_.TopologicalSpace X]

/-- For a monotone sequence of subsets $C_0 \subseteq C_1 \subseteq \dots$ in an arbitrary
topological space, the Kuratowski sequential upper limit equals $\overline{\bigcup_n C_n}$. -/
theorem seqSetLimsup_of_monotone {C : ℕ → Set X} (hC : Monotone C) :
    seqSetLimsup C = closure (⋃ n, C n) := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨n, y, hyU, hyC⟩ := ((mem_seqSetLimsup_iff.mp hx) U (hU.mem_nhds hxU)).exists
    exact ⟨y, hyU, mem_iUnion.mpr ⟨n, hyC⟩⟩
  · intro x hx
    rw [mem_seqSetLimsup_iff]
    intro U hU
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx V hV hxV
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hyU
    refine frequently_atTop.mpr fun N ↦ ⟨max N n₀, le_max_left _ _, y, hVU hyV, ?_⟩
    exact hC (le_max_right N n₀) hn₀

/-- For a monotone sequence of subsets $C_0 \subseteq C_1 \subseteq \dots$ in an arbitrary
topological space, the Kuratowski sequential lower limit equals $\overline{\bigcup_n C_n}$. -/
theorem seqSetLiminf_of_monotone {C : ℕ → Set X} (hC : Monotone C) :
    seqSetLiminf C = closure (⋃ n, C n) := by
  refine subset_antisymm ((seqSetLiminf_subset_seqSetLimsup C).trans
    (seqSetLimsup_of_monotone hC).subset) ?_
  intro x hx
  rw [mem_seqSetLiminf_iff]
  intro U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx V hV hxV
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hyU
  refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ⟨y, hVU hyV, hC hn hn₀⟩⟩

/-- Every monotone sequence of subsets in a topological space has equal Kuratowski sequential
lower and upper limits, both equal to $\overline{\bigcup_n C_n}$. -/
theorem seqSetLiminf_eq_seqSetLimsup_of_monotone {C : ℕ → Set X} (hC : Monotone C) :
    seqSetLiminf C = seqSetLimsup C := by
  rw [seqSetLiminf_of_monotone hC, seqSetLimsup_of_monotone hC]

end MonotoneKuratowski

end PaperLib.TopologicalSpace

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ERealCorrespondenceInf

variable {X A : Type*}

/-- Let $X$ and $A$ be types, let $\Gamma : X \to \mathcal{P}(A)$ be a set-valued map, and let
$F : X \to A \to \bar{\mathbb{R}}$ be an extended-real-valued objective. The extended-real
infimum value function $F_*$ maps $x \in X$ to $\inf_{a \in \Gamma(x)} F(x, a)$, taking the
canonical value $+\infty = \top$ when $\Gamma(x) = \emptyset$. -/
@[expose] noncomputable def erealCorrespondenceInf (Γ : X → Set A) (F : X → A → EReal)
    (x : X) : EReal :=
  ⨅ a ∈ Γ x, F x a

/-- Definitional formula for `PaperLib.MeasureTheory.erealCorrespondenceInf`. -/
lemma erealCorrespondenceInf_def (Γ : X → Set A) (F : X → A → EReal) :
    erealCorrespondenceInf Γ F = fun x ↦ ⨅ a ∈ Γ x, F x a :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.erealCorrespondenceInf`. -/
@[grind =]
lemma erealCorrespondenceInf_apply (Γ : X → Set A) (F : X → A → EReal) (x : X) :
    erealCorrespondenceInf Γ F x = ⨅ a ∈ Γ x, F x a :=
  rfl

/-- The extended-real infimum value function equals `sInf (F x '' Γ x)`. -/
lemma erealCorrespondenceInf_eq_sInf_image (Γ : X → Set A) (F : X → A → EReal) (x : X) :
    erealCorrespondenceInf Γ F x = sInf (F x '' Γ x) := by
  rw [erealCorrespondenceInf_apply, sInf_image]

/-- On an empty fiber $\Gamma(x) = \emptyset$, `PaperLib.MeasureTheory.erealCorrespondenceInf`
equals $\top = +\infty$. -/
lemma erealCorrespondenceInf_empty {Γ : X → Set A} {F : X → A → EReal} {x : X}
    (hx : Γ x = ∅) : erealCorrespondenceInf Γ F x = ⊤ := by
  simp [erealCorrespondenceInf_apply, hx]

/-- For every $a \in \Gamma(x)$, we have $F_*(x) \le F(x, a)$. -/
lemma erealCorrespondenceInf_le {Γ : X → Set A} {F : X → A → EReal} {x : X} {a : A}
    (ha : a ∈ Γ x) : erealCorrespondenceInf Γ F x ≤ F x a :=
  biInf_le (F x) ha

/-- A bound $c \le F_*(x)$ holds if and only if $c \le F(x, a)$ for every $a \in \Gamma(x)$. -/
lemma le_erealCorrespondenceInf_iff {Γ : X → Set A} {F : X → A → EReal} {x : X} {c : EReal} :
    c ≤ erealCorrespondenceInf Γ F x ↔ ∀ a ∈ Γ x, c ≤ F x a :=
  le_iInf₂_iff

/-- Anti-monotonicity of `PaperLib.MeasureTheory.erealCorrespondenceInf` with respect to enlarging
$\Gamma(x)$. -/
lemma erealCorrespondenceInf_anti_left {Γ₁ Γ₂ : X → Set A} {F : X → A → EReal} {x : X}
    (hsub : Γ₁ x ⊆ Γ₂ x) :
    erealCorrespondenceInf Γ₂ F x ≤ erealCorrespondenceInf Γ₁ F x :=
  le_erealCorrespondenceInf_iff.mpr fun _ ha ↦ erealCorrespondenceInf_le (hsub ha)

/-- Monotonicity of `PaperLib.MeasureTheory.erealCorrespondenceInf` with respect to pointwise
comparison of the objective $F(x, \cdot)$ on $\Gamma(x)$. -/
lemma erealCorrespondenceInf_mono_right {Γ : X → Set A} {F₁ F₂ : X → A → EReal} {x : X}
    (hF : ∀ a ∈ Γ x, F₁ x a ≤ F₂ x a) :
    erealCorrespondenceInf Γ F₁ x ≤ erealCorrespondenceInf Γ F₂ x :=
  le_erealCorrespondenceInf_iff.mpr fun a ha ↦ (erealCorrespondenceInf_le ha).trans (hF a ha)

/-- Exact negation duality between extended-real infimum and supremum value functions:
$\inf_{a \in \Gamma(x)} F(x, a) = -\sup_{a \in \Gamma(x)} (-F(x, a))$. -/
theorem erealCorrespondenceInf_eq_neg_erealCorrespondenceSup (Γ : X → Set A) (F : X → A → EReal)
    (x : X) :
    erealCorrespondenceInf Γ F x = -erealCorrespondenceSup Γ (fun t a ↦ -F t a) x := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine erealCorrespondenceSup_le_iff.mpr fun a ha ↦ ?_
    exact EReal.neg_le_neg_iff.mpr (erealCorrespondenceInf_le ha)
  · refine le_erealCorrespondenceInf_iff.mpr fun a ha ↦ ?_
    rw [← EReal.neg_le_neg_iff, neg_neg]
    exact le_erealCorrespondenceSup (F := fun t a ↦ -F t a) ha

/-- Exact negation duality between extended-real supremum and infimum value functions:
$\sup_{a \in \Gamma(x)} F(x, a) = -\inf_{a \in \Gamma(x)} (-F(x, a))$. -/
theorem erealCorrespondenceSup_eq_neg_erealCorrespondenceInf (Γ : X → Set A) (F : X → A → EReal)
    (x : X) :
    erealCorrespondenceSup Γ F x = -erealCorrespondenceInf Γ (fun t a ↦ -F t a) x := by
  have h := erealCorrespondenceInf_eq_neg_erealCorrespondenceSup Γ (fun t a ↦ -F t a) x
  have hneg : (fun t a ↦ - -F t a) = F := by ext t a; exact neg_neg (F t a)
  rw [hneg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

end ERealCorrespondenceInf

section PointwiseBerge

variable {T A : Type*} [TopologicalSpace T] [TopologicalSpace A]

private lemma exists_open_prod_of_lowerSemicontinuousWithinAt_graph {Γ : T → Set A}
    {g : T × A → EReal} {t₀ : T} {a : A}
    (hg : LowerSemicontinuousWithinAt g (SetValuedMap.graph Γ) (t₀, a))
    {c : EReal} (hc : c < g (t₀, a)) :
    ∃ (Vt : Set T) (Ua : Set A), IsOpen Vt ∧ t₀ ∈ Vt ∧ IsOpen Ua ∧ a ∈ Ua ∧
      ∀ t' ∈ Vt, ∀ a' ∈ Γ t' ∩ Ua, c < g (t', a') := by
  obtain ⟨O, hO, hO_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hg c hc)
  obtain ⟨Vt, Ua, hVt_open, ht₀Vt, hUa_open, haUa, hprod⟩ := mem_nhds_prod_iff'.mp hO
  exact ⟨Vt, Ua, hVt_open, ht₀Vt, hUa_open, haUa, fun _ ht' _ ha' ↦
    hO_sub ⟨hprod ⟨ht', ha'.2⟩, SetValuedMap.mem_graph_iff.mpr ha'.1⟩⟩

private lemma exists_open_prod_of_upperSemicontinuousWithinAt_graph {Γ : T → Set A}
    {g : T × A → EReal} {t₀ : T} {a : A}
    (hg : UpperSemicontinuousWithinAt g (SetValuedMap.graph Γ) (t₀, a))
    {c : EReal} (hc : g (t₀, a) < c) :
    ∃ (Vt : Set T) (Ua : Set A), IsOpen Vt ∧ t₀ ∈ Vt ∧ IsOpen Ua ∧ a ∈ Ua ∧
      ∀ t' ∈ Vt, ∀ a' ∈ Γ t' ∩ Ua, g (t', a') < c := by
  obtain ⟨O, hO, hO_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hg c hc)
  obtain ⟨Vt, Ua, hVt_open, ht₀Vt, hUa_open, haUa, hprod⟩ := mem_nhds_prod_iff'.mp hO
  exact ⟨Vt, Ua, hVt_open, ht₀Vt, hUa_open, haUa, fun _ ht' _ ha' ↦
    hO_sub ⟨hprod ⟨ht', ha'.2⟩, SetValuedMap.mem_graph_iff.mpr ha'.1⟩⟩

/-- **Pointwise relative lower half-Berge theorem**: if $\Gamma$ is lower hemicontinuous within
$S$ at $t_0$ and $F$ is lower semicontinuous within $\mathrm{graph}(\Gamma)$ at every point of
$\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is lower semicontinuous within
$S$ at $t_0$. No compactness hypothesis on $\Gamma(t_0)$ is required. -/
theorem lowerSemicontinuousWithinAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : LowerHemicontinuousWithinAt Γ S t₀)
    (hF : ∀ a ∈ Γ t₀,
      LowerSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    LowerSemicontinuousWithinAt (erealCorrespondenceSup Γ F) S t₀ := by
  intro c hc
  rw [erealCorrespondenceSup_eq_sSup_image] at hc
  obtain ⟨_, ⟨a₀, ha₀_Γ, rfl⟩, ha₀_lt⟩ := lt_sSup_iff.mp hc
  obtain ⟨Vt, Ua, hVt_open, ht₀Vt, hUa_open, ha₀Ua, hsub⟩ :=
    exists_open_prod_of_lowerSemicontinuousWithinAt_graph (hF a₀ ha₀_Γ) ha₀_lt
  have hVΓ : ∀ᶠ t' in 𝓝[S] t₀, (Γ t' ∩ Ua).Nonempty :=
    (lowerHemicontinuousWithinAt_iff.mp hΓ) Ua hUa_open ⟨a₀, ha₀_Γ, ha₀Ua⟩
  filter_upwards [nhdsWithin_le_nhds (hVt_open.mem_nhds ht₀Vt), hVΓ] with t' ht'Vt ⟨a', ha'Γ, ha'Ua⟩
  exact (hsub t' ht'Vt a' ⟨ha'Γ, ha'Ua⟩).trans_le (le_erealCorrespondenceSup ha'Γ)

/-- **Pointwise relative lower half-Berge theorem (ambient objective)**: if $\Gamma$ is lower
hemicontinuous within $S$ at $t_0$ and $F$ is lower semicontinuous at every point of
$\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is lower semicontinuous within
$S$ at $t_0$. -/
theorem lowerSemicontinuousWithinAt_erealCorrespondenceSup
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : LowerHemicontinuousWithinAt Γ S t₀)
    (hF : ∀ a ∈ Γ t₀, LowerSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    LowerSemicontinuousWithinAt (erealCorrespondenceSup Γ F) S t₀ :=
  lowerSemicontinuousWithinAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt hΓ
    fun a ha ↦ (hF a ha).lowerSemicontinuousWithinAt _

/-- **Pointwise lower half-Berge theorem**: if $\Gamma$ is lower hemicontinuous at $t_0$ and $F$
is lower semicontinuous within $\mathrm{graph}(\Gamma)$ at every point of $\{t_0\} \times
\Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is lower semicontinuous at $t_0$. -/
theorem lowerSemicontinuousAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : LowerHemicontinuousAt Γ t₀)
    (hF : ∀ a ∈ Γ t₀,
      LowerSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    LowerSemicontinuousAt (erealCorrespondenceSup Γ F) t₀ := by
  rw [← lowerSemicontinuousWithinAt_univ_iff]
  exact lowerSemicontinuousWithinAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt
    (lowerHemicontinuousWithinAt_univ_iff.mpr hΓ) hF

/-- **Pointwise lower half-Berge theorem (ambient objective)**: if $\Gamma$ is lower
hemicontinuous at $t_0$ and $F$ is lower semicontinuous at every point of $\{t_0\} \times
\Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is lower semicontinuous at $t_0$. -/
theorem lowerSemicontinuousAt_erealCorrespondenceSup
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : LowerHemicontinuousAt Γ t₀)
    (hF : ∀ a ∈ Γ t₀, LowerSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    LowerSemicontinuousAt (erealCorrespondenceSup Γ F) t₀ :=
  lowerSemicontinuousAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt hΓ
    fun a ha ↦ (hF a ha).lowerSemicontinuousWithinAt _

/-- **Lower half-Berge theorem on a subset**: if $\Gamma$ is lower hemicontinuous on $S$ and $F$ is
lower semicontinuous on $\mathrm{graph}(\Gamma)$, then `erealCorrespondenceSup Γ F` is lower
semicontinuous on $S$. -/
theorem lowerSemicontinuousOn_erealCorrespondenceSup_of_lowerSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T}
    (hΓ : LowerHemicontinuousOn Γ S)
    (hF : LowerSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    LowerSemicontinuousOn (erealCorrespondenceSup Γ F) S := fun t₀ ht₀ ↦
  lowerSemicontinuousWithinAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt (hΓ t₀ ht₀)
    fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

/-- **Global lower half-Berge theorem (graph objective)**: if $\Gamma$ is lower hemicontinuous and
$F$ is lower semicontinuous on $\mathrm{graph}(\Gamma)$, then `erealCorrespondenceSup Γ F` is
lower semicontinuous. -/
theorem lowerSemicontinuous_erealCorrespondenceSup_of_lowerSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal}
    (hΓ : LowerHemicontinuous Γ)
    (hF : LowerSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    LowerSemicontinuous (erealCorrespondenceSup Γ F) := fun t₀ ↦
  lowerSemicontinuousAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt
    (lowerHemicontinuous_iff.mp hΓ t₀) fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

/-- **Global lower half-Berge theorem**: if $\Gamma$ is lower hemicontinuous and $F$ is jointly
lower semicontinuous on $T \times A$, then `erealCorrespondenceSup Γ F` is lower semicontinuous. -/
theorem lowerSemicontinuous_erealCorrespondenceSup
    {Γ : T → Set A} {F : T → A → EReal}
    (hΓ : LowerHemicontinuous Γ) (hF : LowerSemicontinuous (Function.uncurry F)) :
    LowerSemicontinuous (erealCorrespondenceSup Γ F) :=
  lowerSemicontinuous_erealCorrespondenceSup_of_lowerSemicontinuousOn hΓ
    (hF.lowerSemicontinuousOn _)

/-- **Pointwise relative upper half-Berge theorem**: if $\Gamma$ is upper hemicontinuous within
$S$ at $t_0$ with compact fiber $\Gamma(t_0)$ (without requiring compactness of $\Gamma(t')$ at
nearby $t'$), and $F$ is upper semicontinuous within $\mathrm{graph}(\Gamma)$ at every point of
$\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is upper semicontinuous within
$S$ at $t_0$. -/
theorem upperSemicontinuousWithinAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : UpperHemicontinuousWithinAt Γ S t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀,
      UpperSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    UpperSemicontinuousWithinAt (erealCorrespondenceSup Γ F) S t₀ := by
  intro c hc
  obtain ⟨c', hc'_lo, hc'_hi⟩ := exists_between hc
  classical
  have h_local : ∀ a : A, ∃ (Vt : Set T) (Ua : Set A), IsOpen Vt ∧ t₀ ∈ Vt ∧ IsOpen Ua ∧
      (a ∈ Γ t₀ → a ∈ Ua ∧ ∀ t' ∈ Vt, ∀ a' ∈ Γ t' ∩ Ua, F t' a' < c') := fun a ↦ by
    by_cases ha : a ∈ Γ t₀
    · have hlt : Function.uncurry F (t₀, a) < c' := (le_erealCorrespondenceSup ha).trans_lt hc'_lo
      obtain ⟨Vt, Ua, hVt, ht₀, hUa, haUa, hsub⟩ :=
        exists_open_prod_of_upperSemicontinuousWithinAt_graph (hF a ha) hlt
      exact ⟨Vt, Ua, hVt, ht₀, hUa, fun _ ↦ ⟨haUa, hsub⟩⟩
    · exact ⟨univ, univ, isOpen_univ, mem_univ t₀, isOpen_univ, fun h ↦ (ha h).elim⟩
  choose Vt Ua hVt_open ht₀Vt hUa_open h_bound using h_local
  obtain ⟨b, hb_sub, hb_fin, hb_cover⟩ := hcomp.elim_finite_subcover_image
    (fun a _ ↦ hUa_open a) (fun a ha ↦ mem_biUnion ha (h_bound a ha).1)
  have hV₀ : ∀ᶠ t' in 𝓝[S] t₀, Γ t' ⊆ ⋃ a ∈ b, Ua a :=
    (upperHemicontinuousWithinAt_iff_forall_isOpen.mp hΓ) (⋃ a ∈ b, Ua a)
      (_root_.isOpen_biUnion fun a _ ↦ hUa_open a) hb_cover
  have hV_inter : (⋂ a ∈ b, Vt a) ∈ 𝓝 t₀ :=
    (biInter_mem hb_fin).mpr fun a _ ↦ (hVt_open a).mem_nhds (ht₀Vt a)
  filter_upwards [hV₀, nhdsWithin_le_nhds hV_inter] with t' ht'₀ ht'₁
  refine (erealCorrespondenceSup_le_iff.mpr fun a' ha' ↦ ?_).trans_lt hc'_hi
  obtain ⟨a, hab, ha'Ua⟩ := mem_iUnion₂.mp (ht'₀ ha')
  exact ((h_bound a (hb_sub hab)).2 t' (mem_iInter₂.mp ht'₁ a hab) a' ⟨ha', ha'Ua⟩).le

/-- **Pointwise relative upper half-Berge theorem (ambient objective)**: if $\Gamma$ is upper
hemicontinuous within $S$ at $t_0$ with compact fiber $\Gamma(t_0)$ and $F$ is upper
semicontinuous at every point of $\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceSup Γ F`
is upper semicontinuous within $S$ at $t_0$. -/
theorem upperSemicontinuousWithinAt_erealCorrespondenceSup
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : UpperHemicontinuousWithinAt Γ S t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀, UpperSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    UpperSemicontinuousWithinAt (erealCorrespondenceSup Γ F) S t₀ :=
  upperSemicontinuousWithinAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt hΓ hcomp
    fun a ha ↦ (hF a ha).upperSemicontinuousWithinAt _

/-- **Pointwise upper half-Berge theorem**: if $\Gamma$ is upper hemicontinuous at $t_0$ with
compact fiber $\Gamma(t_0)$ and $F$ is upper semicontinuous within $\mathrm{graph}(\Gamma)$ at
every point of $\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is upper
semicontinuous at $t_0$. -/
theorem upperSemicontinuousAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : UpperHemicontinuousAt Γ t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀,
      UpperSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    UpperSemicontinuousAt (erealCorrespondenceSup Γ F) t₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  exact upperSemicontinuousWithinAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt
    (upperHemicontinuousWithinAt_univ_iff.mpr hΓ) hcomp hF

/-- **Pointwise upper half-Berge theorem (ambient objective)**: if $\Gamma$ is upper
hemicontinuous at $t_0$ with compact fiber $\Gamma(t_0)$ and $F$ is upper semicontinuous at every
point of $\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceSup Γ F` is upper semicontinuous
at $t_0$. -/
theorem upperSemicontinuousAt_erealCorrespondenceSup
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : UpperHemicontinuousAt Γ t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀, UpperSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    UpperSemicontinuousAt (erealCorrespondenceSup Γ F) t₀ :=
  upperSemicontinuousAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt hΓ hcomp
    fun a ha ↦ (hF a ha).upperSemicontinuousWithinAt _

/-- **Upper half-Berge theorem on a subset**: if $\Gamma$ is upper hemicontinuous on $S$ with
compact fibers $\Gamma(t)$ for $t \in S$, and $F$ is upper semicontinuous on
$\mathrm{graph}(\Gamma)$, then `erealCorrespondenceSup Γ F` is upper semicontinuous on $S$. -/
theorem upperSemicontinuousOn_erealCorrespondenceSup_of_upperSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T}
    (hΓ : UpperHemicontinuousOn Γ S) (hcomp : ∀ t ∈ S, IsCompact (Γ t))
    (hF : UpperSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    UpperSemicontinuousOn (erealCorrespondenceSup Γ F) S := fun t₀ ht₀ ↦
  upperSemicontinuousWithinAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt (hΓ t₀ ht₀)
    (hcomp t₀ ht₀) fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

private lemma neg_lowerSemicontinuousWithinAt_iff_upper {f : T → EReal} {S : Set T} {t₀ : T} :
    LowerSemicontinuousWithinAt (fun t ↦ -f t) S t₀ ↔ UpperSemicontinuousWithinAt f S t₀ := by
  constructor
  · intro h
    simpa only [Function.comp_def, neg_neg] using
      (continuous_neg (G := EReal)).continuousAt.comp_lowerSemicontinuousWithinAt_antitone h
        EReal.neg_strictAnti.antitone
  · intro h
    exact (continuous_neg (G := EReal)).continuousAt.comp_upperSemicontinuousWithinAt_antitone h
      EReal.neg_strictAnti.antitone

private lemma neg_upperSemicontinuousWithinAt_iff_lower {f : T → EReal} {S : Set T} {t₀ : T} :
    UpperSemicontinuousWithinAt (fun t ↦ -f t) S t₀ ↔ LowerSemicontinuousWithinAt f S t₀ := by
  simpa only [neg_neg] using
    (neg_lowerSemicontinuousWithinAt_iff_upper (f := fun t ↦ -f t) (S := S) (t₀ := t₀)).symm

omit [TopologicalSpace T] [TopologicalSpace A] in
private lemma erealCorrespondenceInf_eq_neg_comp {Γ : T → Set A} {F : T → A → EReal} :
    erealCorrespondenceInf Γ F = fun t ↦ -erealCorrespondenceSup Γ (fun s a ↦ -F s a) t :=
  funext (erealCorrespondenceInf_eq_neg_erealCorrespondenceSup Γ F)

/-- **Pointwise relative upper half-Berge theorem for infima**: if $\Gamma$ is lower
hemicontinuous within $S$ at $t_0$ and $F$ is upper semicontinuous within $\mathrm{graph}(\Gamma)$
at every point of $\{t_0\} \times \Gamma(t_0)$, then `erealCorrespondenceInf Γ F` is upper
semicontinuous within $S$ at $t_0$. No compactness hypothesis on $\Gamma(t_0)$ is required. -/
theorem upperSemicontinuousWithinAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : LowerHemicontinuousWithinAt Γ S t₀)
    (hF : ∀ a ∈ Γ t₀,
      UpperSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    UpperSemicontinuousWithinAt (erealCorrespondenceInf Γ F) S t₀ := by
  rw [erealCorrespondenceInf_eq_neg_comp, ← neg_lowerSemicontinuousWithinAt_iff_upper]
  simp only [neg_neg]
  exact lowerSemicontinuousWithinAt_erealCorrespondenceSup_of_lowerSemicontinuousWithinAt hΓ
    fun a ha ↦ (continuous_neg (G := EReal)).continuousAt.comp_upperSemicontinuousWithinAt_antitone
      (hF a ha) EReal.neg_strictAnti.antitone

/-- **Pointwise relative upper half-Berge theorem for infima (ambient objective)**. -/
theorem upperSemicontinuousWithinAt_erealCorrespondenceInf
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : LowerHemicontinuousWithinAt Γ S t₀)
    (hF : ∀ a ∈ Γ t₀, UpperSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    UpperSemicontinuousWithinAt (erealCorrespondenceInf Γ F) S t₀ :=
  upperSemicontinuousWithinAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt hΓ
    fun a ha ↦ (hF a ha).upperSemicontinuousWithinAt _

/-- **Pointwise upper half-Berge theorem for infima (graph objective)**. -/
theorem upperSemicontinuousAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : LowerHemicontinuousAt Γ t₀)
    (hF : ∀ a ∈ Γ t₀,
      UpperSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    UpperSemicontinuousAt (erealCorrespondenceInf Γ F) t₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  exact upperSemicontinuousWithinAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt
    (lowerHemicontinuousWithinAt_univ_iff.mpr hΓ) hF

/-- **Pointwise upper half-Berge theorem for infima (ambient objective)**. -/
theorem upperSemicontinuousAt_erealCorrespondenceInf
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : LowerHemicontinuousAt Γ t₀)
    (hF : ∀ a ∈ Γ t₀, UpperSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    UpperSemicontinuousAt (erealCorrespondenceInf Γ F) t₀ :=
  upperSemicontinuousAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt hΓ
    fun a ha ↦ (hF a ha).upperSemicontinuousWithinAt _

/-- **Upper half-Berge theorem for infima on a subset**. -/
theorem upperSemicontinuousOn_erealCorrespondenceInf_of_upperSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T}
    (hΓ : LowerHemicontinuousOn Γ S)
    (hF : UpperSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    UpperSemicontinuousOn (erealCorrespondenceInf Γ F) S := fun t₀ ht₀ ↦
  upperSemicontinuousWithinAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt (hΓ t₀ ht₀)
    fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

/-- **Global upper half-Berge theorem for infima (graph objective)**. -/
theorem upperSemicontinuous_erealCorrespondenceInf_of_upperSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal}
    (hΓ : LowerHemicontinuous Γ)
    (hF : UpperSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    UpperSemicontinuous (erealCorrespondenceInf Γ F) := fun t₀ ↦
  upperSemicontinuousAt_erealCorrespondenceInf_of_upperSemicontinuousWithinAt
    (lowerHemicontinuous_iff.mp hΓ t₀) fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

/-- **Global upper half-Berge theorem for infima**. -/
theorem upperSemicontinuous_erealCorrespondenceInf
    {Γ : T → Set A} {F : T → A → EReal}
    (hΓ : LowerHemicontinuous Γ) (hF : UpperSemicontinuous (Function.uncurry F)) :
    UpperSemicontinuous (erealCorrespondenceInf Γ F) :=
  upperSemicontinuous_erealCorrespondenceInf_of_upperSemicontinuousOn hΓ
    (hF.upperSemicontinuousOn _)

/-- **Pointwise relative lower half-Berge theorem for infima**: if $\Gamma$ is upper
hemicontinuous within $S$ at $t_0$ with compact fiber $\Gamma(t_0)$ and $F$ is lower
semicontinuous within $\mathrm{graph}(\Gamma)$ at every point of $\{t_0\} \times \Gamma(t_0)$,
then `erealCorrespondenceInf Γ F` is lower semicontinuous within $S$ at $t_0$. -/
theorem lowerSemicontinuousWithinAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : UpperHemicontinuousWithinAt Γ S t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀,
      LowerSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    LowerSemicontinuousWithinAt (erealCorrespondenceInf Γ F) S t₀ := by
  rw [erealCorrespondenceInf_eq_neg_comp, ← neg_upperSemicontinuousWithinAt_iff_lower]
  simp only [neg_neg]
  exact upperSemicontinuousWithinAt_erealCorrespondenceSup_of_upperSemicontinuousWithinAt hΓ hcomp
    fun a ha ↦ (continuous_neg (G := EReal)).continuousAt.comp_lowerSemicontinuousWithinAt_antitone
      (hF a ha) EReal.neg_strictAnti.antitone

/-- **Pointwise relative lower half-Berge theorem for infima (ambient objective)**. -/
theorem lowerSemicontinuousWithinAt_erealCorrespondenceInf
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T} {t₀ : T}
    (hΓ : UpperHemicontinuousWithinAt Γ S t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀, LowerSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    LowerSemicontinuousWithinAt (erealCorrespondenceInf Γ F) S t₀ :=
  lowerSemicontinuousWithinAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt hΓ hcomp
    fun a ha ↦ (hF a ha).lowerSemicontinuousWithinAt _

/-- **Pointwise lower half-Berge theorem for infima (graph objective)**. -/
theorem lowerSemicontinuousAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : UpperHemicontinuousAt Γ t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀,
      LowerSemicontinuousWithinAt (Function.uncurry F) (SetValuedMap.graph Γ) (t₀, a)) :
    LowerSemicontinuousAt (erealCorrespondenceInf Γ F) t₀ := by
  rw [← lowerSemicontinuousWithinAt_univ_iff]
  exact lowerSemicontinuousWithinAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt
    (upperHemicontinuousWithinAt_univ_iff.mpr hΓ) hcomp hF

/-- **Pointwise lower half-Berge theorem for infima (ambient objective)**. -/
theorem lowerSemicontinuousAt_erealCorrespondenceInf
    {Γ : T → Set A} {F : T → A → EReal} {t₀ : T}
    (hΓ : UpperHemicontinuousAt Γ t₀) (hcomp : IsCompact (Γ t₀))
    (hF : ∀ a ∈ Γ t₀, LowerSemicontinuousAt (Function.uncurry F) (t₀, a)) :
    LowerSemicontinuousAt (erealCorrespondenceInf Γ F) t₀ :=
  lowerSemicontinuousAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt hΓ hcomp
    fun a ha ↦ (hF a ha).lowerSemicontinuousWithinAt _

/-- **Lower half-Berge theorem for infima on a subset**. -/
theorem lowerSemicontinuousOn_erealCorrespondenceInf_of_lowerSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal} {S : Set T}
    (hΓ : UpperHemicontinuousOn Γ S) (hcomp : ∀ t ∈ S, IsCompact (Γ t))
    (hF : LowerSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    LowerSemicontinuousOn (erealCorrespondenceInf Γ F) S := fun t₀ ht₀ ↦
  lowerSemicontinuousWithinAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt (hΓ t₀ ht₀)
    (hcomp t₀ ht₀) fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

/-- **Global lower half-Berge theorem for infima (graph objective)**. -/
theorem lowerSemicontinuous_erealCorrespondenceInf_of_lowerSemicontinuousOn
    {Γ : T → Set A} {F : T → A → EReal}
    (hΓ : UpperHemicontinuous Γ) (hcomp : ∀ t, IsCompact (Γ t))
    (hF : LowerSemicontinuousOn (Function.uncurry F) (SetValuedMap.graph Γ)) :
    LowerSemicontinuous (erealCorrespondenceInf Γ F) := fun t₀ ↦
  lowerSemicontinuousAt_erealCorrespondenceInf_of_lowerSemicontinuousWithinAt
    (upperHemicontinuous_iff.mp hΓ t₀) (hcomp t₀)
    fun a ha ↦ hF (t₀, a) (SetValuedMap.mem_graph_iff.mpr ha)

/-- **Global lower half-Berge theorem for infima**. -/
theorem lowerSemicontinuous_erealCorrespondenceInf
    {Γ : T → Set A} {F : T → A → EReal}
    (hΓ : UpperHemicontinuous Γ) (hcomp : ∀ t, IsCompact (Γ t))
    (hF : LowerSemicontinuous (Function.uncurry F)) :
    LowerSemicontinuous (erealCorrespondenceInf Γ F) :=
  lowerSemicontinuous_erealCorrespondenceInf_of_lowerSemicontinuousOn hΓ hcomp
    (hF.lowerSemicontinuousOn _)

end PointwiseBerge

section Witnesses

private lemma ereal_coe_snd_continuous :
    Continuous (fun p : ℝ × ℝ ↦ (p.2 : EReal)) :=
  continuous_coe_real_ereal.comp continuous_snd

private theorem lowerSemicontinuousAt_erealCorrespondenceSup_Icc_witness :
    LowerSemicontinuousAt
      (erealCorrespondenceSup (fun t : ℝ ↦ Set.Icc (0 : ℝ) t) (fun _ x ↦ (x : EReal))) 1 := by
  refine lowerSemicontinuousAt_erealCorrespondenceSup ?_ fun _ _ ↦
    ereal_coe_snd_continuous.continuousAt.lowerSemicontinuousAt
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨a, ⟨ha0, ha1⟩, haU⟩
  rcases lt_or_eq_of_le ha1 with hlt | rfl
  · filter_upwards [(isOpen_Ioi.preimage continuous_id).mem_nhds hlt] with t' ht'
    exact ⟨a, ⟨ha0, ht'.le⟩, haU⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 1 haU
    let δ : ℝ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hε) one_pos
    filter_upwards [(isOpen_Ioo.preimage continuous_id).mem_nhds
      ⟨sub_lt_self 1 hδ, lt_add_of_pos_right 1 hδ⟩] with t' ht'
    rcases ht' with ⟨ht₁, ht₂⟩
    dsimp only [id_eq] at ht₁ ht₂
    refine ⟨t', ⟨by linarith [min_le_right (ε / 2) 1], le_rfl⟩, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩

private theorem upperSemicontinuousAt_erealCorrespondenceSup_Icc_witness :
    UpperSemicontinuousAt
      (erealCorrespondenceSup (fun t : ℝ ↦ Set.Icc (0 : ℝ) t) (fun _ x ↦ (x : EReal))) 1 := by
  refine upperSemicontinuousAt_erealCorrespondenceSup ?_ isCompact_Icc fun _ _ ↦
    ereal_coe_snd_continuous.continuousAt.upperSemicontinuousAt
  refine UpperHemicontinuousAt.of_forall_isOpen fun U hU hsub ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 1 (hsub ⟨zero_le_one, le_rfl⟩)
  filter_upwards [isOpen_Iio.mem_nhds (lt_add_of_pos_right (1 : ℝ) hε)] with t' ht' a ha
  rcases le_or_gt a 1 with hle | hgt
  · exact hsub ⟨ha.1, hle⟩
  · have ht'_lt : t' < 1 + ε := ht'
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [ha.2]⟩

private theorem not_lowerSemicontinuousAt_erealCorrespondenceSup_Icc_zero :
    ¬ LowerSemicontinuousAt
      (erealCorrespondenceSup (fun t : ℝ ↦ Set.Icc (0 : ℝ) t) (fun _ x ↦ (x : EReal))) 0 := by
  intro h
  have h0 : (0 : EReal) ≤ erealCorrespondenceSup (fun t : ℝ ↦ Set.Icc (0 : ℝ) t)
      (fun _ x ↦ (x : EReal)) 0 :=
    le_erealCorrespondenceSup (Γ := fun t : ℝ ↦ Set.Icc (0 : ℝ) t)
      (F := fun _ x ↦ (x : EReal)) (x := 0) (a := (0 : ℝ)) ⟨le_rfl, le_rfl⟩
  have hev := h (-1 : EReal)
    (((EReal.coe_lt_coe_iff (x := (-1 : ℝ)) (y := 0)).mpr (by norm_num)).trans_le h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hmem : -min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (half_pos hδ) one_pos)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hemp : Set.Icc (0 : ℝ) (-min (δ / 2) 1) = ∅ := by
    ext x; simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    linarith [lt_min (half_pos hδ) one_pos]
  have hbot : (-1 : EReal) < erealCorrespondenceSup (fun t : ℝ ↦ Set.Icc (0 : ℝ) t)
      (fun _ x ↦ (x : EReal)) (-min (δ / 2) 1) := hball hmem
  rw [erealCorrespondenceSup_empty hemp] at hbot
  exact (not_lt_of_ge bot_le) hbot

private theorem not_upperSemicontinuousAt_erealCorrespondenceSup_univ_mul :
    ¬ UpperSemicontinuousAt
      (erealCorrespondenceSup (fun _ : ℝ ↦ (Set.univ : Set ℝ)) (fun t x ↦ ((t * x : ℝ) : EReal)))
      0 := by
  intro h
  have h0 : erealCorrespondenceSup (fun _ : ℝ ↦ (Set.univ : Set ℝ))
      (fun t x ↦ ((t * x : ℝ) : EReal)) 0 = 0 := by
    refine le_antisymm ?_ ?_
    · exact erealCorrespondenceSup_le_iff.mpr fun a _ ↦ by simp
    · have hle := le_erealCorrespondenceSup (Γ := fun _ : ℝ ↦ (Set.univ : Set ℝ))
        (F := fun t x ↦ ((t * x : ℝ) : EReal)) (x := 0) (a := (0 : ℝ)) (Set.mem_univ _)
      simpa only [zero_mul, EReal.coe_zero] using hle
  have h0lt : erealCorrespondenceSup (fun _ : ℝ ↦ (Set.univ : Set ℝ))
      (fun t x ↦ ((t * x : ℝ) : EReal)) 0 < (1 : EReal) := by
    rw [h0]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  have hev := h (1 : EReal) h0lt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have ht_pos : 0 < δ / 2 := half_pos hδ
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ
  have hlt : erealCorrespondenceSup (fun _ : ℝ ↦ (Set.univ : Set ℝ))
      (fun t x ↦ ((t * x : ℝ) : EReal)) (δ / 2) < (1 : EReal) := hball hmem
  have hbig : (1 : EReal) ≤ erealCorrespondenceSup (fun _ : ℝ ↦ (Set.univ : Set ℝ))
      (fun t x ↦ ((t * x : ℝ) : EReal)) (δ / 2) := by
    have hle := le_erealCorrespondenceSup (Γ := fun _ : ℝ ↦ (Set.univ : Set ℝ))
      (F := fun t x ↦ ((t * x : ℝ) : EReal)) (x := δ / 2) (a := 2 / δ) (Set.mem_univ _)
    have hmul : (δ / 2) * (2 / δ) = (1 : ℝ) := by field_simp [hδ.ne']
    simpa [hmul] using hle
  exact (not_lt_of_ge hbig) hlt

end Witnesses

end PaperLib.MeasureTheory
