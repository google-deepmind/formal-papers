module

public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Hyperspace

import Mathlib.Tactic

/-!
# Generalized Contraction Pairs, Hutchinson Operators, and the Generalized Collage Theorem

Building on `PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Hyperspace`, this module develops
fixed points and hyperspace attractors for generalized contraction pairs on dislocated metric spaces
$(X, \delta)$ and their compact Hausdorff hyperspaces $(\mathcal{C}(X), H_\delta)$:

1. **Generalized contraction pairs**: `IsGenContractionPair`, automatic
   $\tau_\delta^{\mathrm{HS}}$-continuity, `CompactSubsets.image`, hyperspace pair contraction, and
   single-map specializations.
2. **Finite Hutchinson pair operators**: `setHutchinsonOp`, `compactHutchinsonOp`, `maxFactor`, and
   the finite union contraction theorem on $\mathcal{C}(X)$.
3. **Abstract contraction-pair fixed point and collage inequality**: `altIterate`, unique common
   fixed point `commonFixedPt` with vanishing self-distance on nonempty $0$-complete dislocated
   metric spaces, geometric convergence, and `IsDislocatedMetric.dist_le_div_of_or`.
4. **Hutchinson common attractor and concrete witness**: `hutchinsonAttractor`, uniqueness,
   geometric convergence, `hausdorffDist_hutchinson_collage`, and a concrete two-pair witness on
   $(\mathbb{R}, \delta_{3/2})$.

## Main definitions

- `PaperLib.DislocatedMetric.IsGenContractionPair`: generalized contraction pairs $(f, g)$ with
  constant $\alpha \in [0, 1)$.
- `PaperLib.DislocatedMetric.CompactSubsets.image`: image of a compact subset under a
  $\tau_\delta^{\mathrm{HS}}$-continuous map.
- `PaperLib.DislocatedMetric.setHutchinsonOp`, `PaperLib.DislocatedMetric.compactHutchinsonOp`,
  `PaperLib.DislocatedMetric.maxFactor`: finite Hutchinson union operators and maximum contraction
  factor.
- `PaperLib.DislocatedMetric.altIterate`, `PaperLib.DislocatedMetric.commonFixedPt`,
  `PaperLib.DislocatedMetric.hutchinsonAttractor`: alternating iterates, distinguished common fixed
  point, and compact Hutchinson attractor.

## Main results

- `PaperLib.DislocatedMetric.IsDislocatedMetric.continuous_hsTopology_left_of_isGenContractionPair`
  and
  `PaperLib.DislocatedMetric.IsDislocatedMetric.continuous_hsTopology_right_of_isGenContractionPair`
  (automatic $\tau_\delta^{\mathrm{HS}}$-continuity of generalized contraction pairs).
- `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_image_le_of_isGenContractionPair` and
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isGenContractionPair_compactSubsets_image`.
- `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_setHutchinsonOp_le`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isGenContractionPair_compactHutchinsonOp`.
- `PaperLib.DislocatedMetric.IsDislocatedMetric.existsUnique_commonFixedPt_of_isGenContractionPair`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.dist_le_div_of_or`.
- `PaperLib.DislocatedMetric.existsUnique_hutchinsonAttractor`,
  `PaperLib.DislocatedMetric.tendsto_hutchinson_altIterate`,
  `PaperLib.DislocatedMetric.hausdorffDist_hutchinson_collage`,
  `PaperLib.DislocatedMetric.hutchinsonAttractor_skewThreeHalvesDist_eq_singleton_zero`, and
  `PaperLib.DislocatedMetric.hausdorffDist_singleton_one_hutchinsonAttractor_skewThreeHalvesDist_le`
  (concrete two-pair witness on $(\mathbb{R}, \delta_{3/2})$).

## References

- M. F. Barnsley, *Fractals Everywhere*, Academic Press, Boston, 1988, ISBN:0-12-079062-9.
- P. Hitzler and A. Seda, *Mathematical Aspects of Logic Programming Semantics*, CRC Press, Boca
  Raton, FL, 2011, ISBN:978-1-4398-2961-5.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
- M. Arshad, A. Shoaib, and I. Beg, *Fixed point of a pair of contractive dominated mappings on a
  closed ball in an ordered dislocated metric space*, Fixed Point Theory Appl. 2013, 115,
  doi:10.1186/1687-1812-2013-115.
* Talat Nazir, Sergei Silvestrov, *Generalized Iterated Function System and Common Attractors of
  Generalized Hutchinson Operators in Dislocated Metric Spaces*, arXiv:2306.00729 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.DislocatedMetric

/-! ### Generalized Contraction Pairs and Hyperspace Image Contraction -/

section ContractionPairs

variable {X : Type*}

/-- A pair of maps $f, g : X \to X$ is a *generalized contraction pair* with constant
$\alpha \in [0, 1)$ on $(X, \delta)$ if $\delta(f(x), g(y)) \le \alpha\,\delta(x, y)$ for all
$x, y \in X$. -/
@[expose] def IsGenContractionPair (δ : X → X → ℝ) (α : ℝ) (f g : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ x y, δ (f x) (g y) ≤ α * δ x y

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsGenContractionPair`. -/
lemma isGenContractionPair_def (δ : X → X → ℝ) (α : ℝ) (f g : X → X) :
    IsGenContractionPair δ α f g = (0 ≤ α ∧ α < 1 ∧ ∀ x y, δ (f x) (g y) ≤ α * δ x y) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsGenContractionPair`. -/
@[grind =] lemma isGenContractionPair_iff {δ : X → X → ℝ} {α : ℝ} {f g : X → X} :
    IsGenContractionPair δ α f g ↔ 0 ≤ α ∧ α < 1 ∧ ∀ x y, δ (f x) (g y) ≤ α * δ x y := Iff.rfl

/-- Nonnegativity of the contraction constant in a generalized contraction pair. -/
lemma IsGenContractionPair.nonneg {δ : X → X → ℝ} {α : ℝ} {f g : X → X}
    (h : IsGenContractionPair δ α f g) : 0 ≤ α := h.1

/-- Strict bound $\alpha < 1$ in a generalized contraction pair. -/
lemma IsGenContractionPair.lt_one {δ : X → X → ℝ} {α : ℝ} {f g : X → X}
    (h : IsGenContractionPair δ α f g) : α < 1 := h.2.1

/-- Pointwise contraction inequality for a generalized contraction pair. -/
lemma IsGenContractionPair.le_mul {δ : X → X → ℝ} {α : ℝ} {f g : X → X}
    (h : IsGenContractionPair δ α f g) (x y : X) : δ (f x) (g y) ≤ α * δ x y := h.2.2 x y

/-- Symmetry of generalized contraction pairs when $\delta$ is a dislocated metric. -/
theorem IsGenContractionPair.symm {δ : X → X → ℝ} {α : ℝ} {f g : X → X}
    (h : IsGenContractionPair δ α f g) (hd : IsDislocatedMetric δ) :
    IsGenContractionPair δ α g f :=
  ⟨h.nonneg, h.lt_one, fun x y ↦ by rw [hd.symm (g x) (f y), hd.symm x y]; exact h.le_mul y x⟩

/-- Automatic $\tau_\delta^{\mathrm{HS}}$-continuity of the left member $f$ of a generalized
contraction pair $(f, g)$ on a dislocated metric space $(X, \delta)$. -/
theorem IsDislocatedMetric.continuous_hsTopology_left_of_isGenContractionPair {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g) :
    @Continuous X X (hsTopology δ) (hsTopology δ) f := by
  let _ : TopologicalSpace X := hsTopology δ
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, tendsto_def]; intro U hU
  rcases (hd.nonneg x x).eq_or_lt with hxx | hxx
  · have hfx_eq : f x = g x := hd.eq_of_zero (le_antisymm
      ((hfg.le_mul x x).trans_eq (by rw [← hxx, mul_zero])) (hd.nonneg (f x) (g x)))
    rcases hd.mem_nhds_hsTopology_iff.mp hU with ⟨r, hr, hball⟩
    refine mem_of_superset (hd.hsBall_mem_nhds_hsTopology x hr) fun y hy ↦ hball ?_
    rcases mem_hsBall_iff.mp hy with hy_eq | hyx
    · rw [hy_eq]; exact hsBall_mem_self δ (f x) r
    · refine Or.inr ?_
      calc
        δ (f x) (f y) = δ (f y) (g x) := by rw [hd.symm (f x) (f y), hfx_eq]
        _ ≤ α * δ x y := by rw [← hd.symm y x]; exact hfg.le_mul y x
        _ < r := (mul_le_of_le_one_left (hd.nonneg x y) hfg.lt_one.le).trans_lt hyx
  · refine mem_of_superset ((hd.isOpen_singleton_of_self_pos hxx).mem_nhds rfl) fun y hy ↦ ?_
    rw [mem_preimage, mem_singleton_iff.mp hy]; exact mem_of_mem_nhds hU

/-- Automatic $\tau_\delta^{\mathrm{HS}}$-continuity of the right member $g$ of a generalized
contraction pair $(f, g)$ on a dislocated metric space $(X, \delta)$. -/
theorem IsDislocatedMetric.continuous_hsTopology_right_of_isGenContractionPair {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g) :
    @Continuous X X (hsTopology δ) (hsTopology δ) g :=
  hd.continuous_hsTopology_left_of_isGenContractionPair (hfg.symm hd)

/-- Image of a nonempty compact subset $U \in \mathcal{C}(X)$ under a
$\tau_\delta^{\mathrm{HS}}$-continuous self-map $f : X \to X$. -/
@[expose] def CompactSubsets.image {δ : X → X → ℝ} (f : X → X)
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f) (U : CompactSubsets δ) :
    CompactSubsets δ := ⟨f '' (U : Set X), U.nonempty.image f, U.isCompactSet.image hf⟩

/-- Definitional unfolding of `PaperLib.DislocatedMetric.CompactSubsets.image`. -/
lemma CompactSubsets.image_def {δ : X → X → ℝ} (f : X → X)
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f) (U : CompactSubsets δ) :
    U.image f hf = ⟨f '' (U : Set X), U.nonempty.image f, U.isCompactSet.image hf⟩ := rfl

@[simp, grind =] lemma CompactSubsets.coe_image {δ : X → X → ℝ} (f : X → X)
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f) (U : CompactSubsets δ) :
    ((U.image f hf : CompactSubsets δ) : Set X) = f '' (U : Set X) := rfl

private lemma isBoundedSet_image_left_of_isGenContractionPair {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g)
    {U : Set X} (hUne : U.Nonempty) (hUbdd : IsBoundedSet δ U) : IsBoundedSet δ (f '' U) := by
  rcases hUne with ⟨u₀, hu₀⟩; rw [isBoundedSet_iff] at hUbdd ⊢; rcases hUbdd with ⟨M, hM0, hM⟩
  refine ⟨2 * (α * M), mul_nonneg (by norm_num) (mul_nonneg hfg.nonneg hM0), ?_⟩
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
  calc
    δ (f u₁) (f u₂) ≤ δ (f u₁) (g u₀) + δ (f u₂) (g u₀) := by
      rw [← hd.symm (g u₀) (f u₂)]; exact hd.triangle (f u₁) (g u₀) (f u₂)
    _ ≤ α * M + α * M := add_le_add
      ((hfg.le_mul u₁ u₀).trans (mul_le_mul_of_nonneg_left (hM u₁ hu₁ u₀ hu₀) hfg.nonneg))
      ((hfg.le_mul u₂ u₀).trans (mul_le_mul_of_nonneg_left (hM u₂ hu₂ u₀ hu₀) hfg.nonneg))
    _ = 2 * (α * M) := by ring

private lemma ptSetDist_image_le_mul {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {α : ℝ}
    {f g : X → X} (hfg : IsGenContractionPair δ α f g) (u : X) {V : Set X} (hVne : V.Nonempty) :
    ptSetDist δ (f u) (g '' V) ≤ α * ptSetDist δ u V := by
  rcases hfg.nonneg.eq_or_lt with hα | hα
  · rcases hVne with ⟨v₀, hv₀⟩
    exact (hd.ptSetDist_le_of_mem (f u) (mem_image_of_mem g hv₀)).trans
      ((hfg.le_mul u v₀).trans_eq (by rw [← hα, zero_mul, zero_mul]))
  · refine (div_le_iff₀' hα).mp ((hd.le_ptSetDist_iff hVne).mpr fun v hv ↦ ?_)
    rw [div_le_iff₀' hα]
    exact (hd.ptSetDist_le_of_mem (f u) (mem_image_of_mem g hv)).trans (hfg.le_mul u v)

private lemma hausdorffDist_image_set_le_of_isGenContractionPair {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g)
    {U V : Set X} (hUne : U.Nonempty) (hUbdd : IsBoundedSet δ U)
    (hVne : V.Nonempty) (hVbdd : IsBoundedSet δ V) :
    hausdorffDist δ (f '' U) (g '' V) ≤ α * hausdorffDist δ U V := by
  have hfUbdd := isBoundedSet_image_left_of_isGenContractionPair hd hfg hUne hUbdd
  have hgVbdd := isBoundedSet_image_left_of_isGenContractionPair hd (hfg.symm hd) hVne hVbdd
  rw [hd.hausdorffDist_le_iff (hUne.image f) hfUbdd (hVne.image g) hgVbdd]
  exact ⟨fun _ ⟨u, hu, hfu⟩ ↦ hfu ▸ (ptSetDist_image_le_mul hd hfg u hVne).trans
    (mul_le_mul_of_nonneg_left (hd.ptSetDist_le_hausdorffDist hUbdd hVne hu) hfg.nonneg),
    fun _ ⟨v, hv, hgv⟩ ↦ hgv ▸ (ptSetDist_image_le_mul hd (hfg.symm hd) v hUne).trans
      (mul_le_mul_of_nonneg_left (hd.ptSetDist_le_hausdorffDist_right hUne hVbdd hv) hfg.nonneg)⟩

/-- Induced hyperspace contraction bound for a generalized contraction pair on $\mathcal{C}(X)$:
$H_\delta(f(U), g(V)) \le \alpha\,H_\delta(U, V)$ for all $U, V \in \mathcal{C}(X)$. -/
theorem IsDislocatedMetric.hausdorffDist_image_le_of_isGenContractionPair {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g)
    (U V : CompactSubsets δ) :
    hausdorffDist δ (f '' (U : Set X)) (g '' (V : Set X)) ≤ α * hausdorffDist δ U V :=
  hausdorffDist_image_set_le_of_isGenContractionPair hd hfg U.nonempty
    (U.isClosedBoundedSet hd).isBoundedSet V.nonempty (V.isClosedBoundedSet hd).isBoundedSet

/-- A generalized contraction pair $(f, g)$ on $(X, \delta)$ induces a generalized contraction
pair on the compact hyperspace $(\mathcal{C}(X), H_\delta)$ via `CompactSubsets.image`. -/
theorem IsDislocatedMetric.isGenContractionPair_compactSubsets_image {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f g : X → X} (hfg : IsGenContractionPair δ α f g) :
    IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α
      (CompactSubsets.image f (hd.continuous_hsTopology_left_of_isGenContractionPair hfg))
      (CompactSubsets.image g (hd.continuous_hsTopology_right_of_isGenContractionPair hfg)) :=
  ⟨hfg.nonneg, hfg.lt_one, fun U V ↦ hd.hausdorffDist_image_le_of_isGenContractionPair hfg U V⟩

/-- Single-map specialization of automatic $\tau_\delta^{\mathrm{HS}}$-continuity for a contraction
on $(X, \delta)$. -/
theorem IsDislocatedMetric.continuous_hsTopology_of_contraction {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {f : X → X} (hf : IsGenContractionPair δ α f f) :
    @Continuous X X (hsTopology δ) (hsTopology δ) f :=
  hd.continuous_hsTopology_left_of_isGenContractionPair hf

/-- Single-map specialization of the induced hyperspace contraction inequality on
$\mathcal{C}(X)$: $H_\delta(f(U), f(V)) \le \alpha\,H_\delta(U, V)$. -/
theorem IsDislocatedMetric.hausdorffDist_image_le {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {α : ℝ} {f : X → X} (hf : IsGenContractionPair δ α f f) (U V : CompactSubsets δ) :
    hausdorffDist δ (f '' (U : Set X)) (f '' (V : Set X)) ≤ α * hausdorffDist δ U V :=
  hd.hausdorffDist_image_le_of_isGenContractionPair hf U V

end ContractionPairs

/-! ### Finite Hutchinson Pair Operators -/

section HutchinsonOperators

variable {X ι : Type*}

/-- Set-level finite Hutchinson operator $T(U) = \bigcup_{i \in \iota} f_i(U)$ associated with an
indexed family of self-maps $(f_i)_{i \in \iota}$. -/
@[expose] def setHutchinsonOp (f : ι → X → X) (U : Set X) : Set X := ⋃ i, f i '' U

/-- Definitional unfolding of `PaperLib.DislocatedMetric.setHutchinsonOp`. -/
lemma setHutchinsonOp_def (f : ι → X → X) (U : Set X) : setHutchinsonOp f U = ⋃ i, f i '' U := rfl

lemma mem_setHutchinsonOp_iff {f : ι → X → X} {U : Set X} {y : X} :
    y ∈ setHutchinsonOp f U ↔ ∃ i, ∃ u ∈ U, f i u = y := by simp [setHutchinsonOp_def]

/-- Nonemptiness preservation for `PaperLib.DislocatedMetric.setHutchinsonOp` over a nonempty
index type. -/
theorem setHutchinsonOp_nonempty [Nonempty ι] (f : ι → X → X) {U : Set X} (hU : U.Nonempty) :
    (setHutchinsonOp f U).Nonempty :=
  let ⟨u, hu⟩ := hU; let i₀ : ι := Classical.arbitrary ι
  ⟨f i₀ u, mem_setHutchinsonOp_iff.mpr ⟨i₀, u, hu, rfl⟩⟩

/-- Compactness preservation in `hsTopology δ` for `PaperLib.DislocatedMetric.setHutchinsonOp` over
a finite index type when each component map is $\tau_\delta^{\mathrm{HS}}$-continuous. -/
theorem setHutchinsonOp_isCompactSet {δ : X → X → ℝ} [Finite ι] (f : ι → X → X)
    (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i))
    {U : Set X} (hU : IsCompactSet δ U) : IsCompactSet δ (setHutchinsonOp f U) := by
  let _ : TopologicalSpace X := hsTopology δ
  rw [setHutchinsonOp_def, isCompactSet_iff]
  exact isCompact_iUnion fun i ↦ isCompactSet_iff.mp (hU.image (hf i))

/-- Finite Hutchinson operator on the compact hyperspace $\mathcal{C}(X)$, sending
$U \in \mathcal{C}(X)$ to $\bigcup_{i \in \iota} f_i(U) \in \mathcal{C}(X)$. -/
@[expose] def compactHutchinsonOp {δ : X → X → ℝ} [Fintype ι] [Nonempty ι] (f : ι → X → X)
    (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i)) (U : CompactSubsets δ) :
    CompactSubsets δ :=
  ⟨setHutchinsonOp f U, setHutchinsonOp_nonempty f U.nonempty,
    setHutchinsonOp_isCompactSet f hf U.isCompactSet⟩

/-- Definitional unfolding of `PaperLib.DislocatedMetric.compactHutchinsonOp`. -/
lemma compactHutchinsonOp_def {δ : X → X → ℝ} [Fintype ι] [Nonempty ι] (f : ι → X → X)
    (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i)) (U : CompactSubsets δ) :
    compactHutchinsonOp f hf U = ⟨setHutchinsonOp f U, setHutchinsonOp_nonempty f U.nonempty,
      setHutchinsonOp_isCompactSet f hf U.isCompactSet⟩ := rfl

@[simp, grind =] lemma coe_compactHutchinsonOp {δ : X → X → ℝ} [Fintype ι] [Nonempty ι]
    (f : ι → X → X) (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i))
    (U : CompactSubsets δ) :
    ((compactHutchinsonOp f hf U : CompactSubsets δ) : Set X) = setHutchinsonOp f U := rfl

/-- Maximum contraction factor $\alpha_* = \max_{i \in \iota} \alpha_i$ for a nonempty finite
indexed family of real parameters. -/
@[expose] def maxFactor [Fintype ι] [Nonempty ι] (α : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty α

/-- Definitional unfolding of `PaperLib.DislocatedMetric.maxFactor`. -/
lemma maxFactor_def [Fintype ι] [Nonempty ι] (α : ι → ℝ) :
    maxFactor α = Finset.univ.sup' Finset.univ_nonempty α := rfl

/-- Coordinatewise bound $\alpha_i \le \alpha_*$ for `PaperLib.DislocatedMetric.maxFactor`. -/
lemma le_maxFactor [Fintype ι] [Nonempty ι] (α : ι → ℝ) (i : ι) : α i ≤ maxFactor α :=
  Finset.le_sup' α (Finset.mem_univ i)

/-- Nonnegativity of `PaperLib.DislocatedMetric.maxFactor` when every component is nonnegative. -/
theorem maxFactor_nonneg [Fintype ι] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    0 ≤ maxFactor α := (hα (Classical.arbitrary ι)).trans (le_maxFactor α _)

/-- Strict bound `maxFactor α < 1` when every component satisfies $\alpha_i < 1$. -/
theorem maxFactor_lt_one [Fintype ι] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, α i < 1) :
    maxFactor α < 1 := by
  classical
  have hsup : ∀ (s : Finset ι) (hs : s.Nonempty), s.sup' hs α < 1 := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hα a
    | cons a _ _ ht ih => rw [Finset.sup'_cons ht]; exact max_lt (hα a) ih
  exact hsup Finset.univ Finset.univ_nonempty

private lemma biUnion_cons {a : ι} {t : Finset ι} (hat : a ∉ t) (h : ι → Set X) :
    (⋃ i ∈ Finset.cons a t hat, h i) = h a ∪ ⋃ i ∈ t, h i := by ext x; simp

private lemma biUnion_nonempty {s : Finset ι} (hs : s.Nonempty) (h : ι → Set X)
    (hh : ∀ i, (h i).Nonempty) : (⋃ i ∈ s, h i).Nonempty :=
  let ⟨i₀, hi₀⟩ := hs; (hh i₀).mono (subset_biUnion_of_mem (u := h) hi₀)

private lemma isBoundedSet_biUnion {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {s : Finset ι} (hs : s.Nonempty) (h : ι → Set X) (hh : ∀ i, IsBoundedSet δ (h i)) :
    IsBoundedSet δ (⋃ i ∈ s, h i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hh a
  | cons a _ hat _ ih => rw [biUnion_cons hat]; exact hd.isBoundedSet_union (hh a) ih

/-- Contraction estimate for finite Hutchinson pair operators on nonempty $\delta$-bounded subsets:
$H_\delta\bigl(\bigcup_{i \in \iota} f_i(U), \bigcup_{i \in \iota} g_i(V)\bigr) \le
\alpha_*\,H_\delta(U, V)$. -/
theorem IsDislocatedMetric.hausdorffDist_setHutchinsonOp_le {δ : X → X → ℝ}
    [Fintype ι] [Nonempty ι] (hd : IsDislocatedMetric δ) {α : ι → ℝ} {f g : ι → X → X}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i))
    {U V : Set X} (hUne : U.Nonempty) (hUbdd : IsBoundedSet δ U)
    (hVne : V.Nonempty) (hVbdd : IsBoundedSet δ V) :
    hausdorffDist δ (setHutchinsonOp f U) (setHutchinsonOp g V) ≤
      maxFactor α * hausdorffDist δ U V := by
  have hf_ne : ∀ i, (f i '' U).Nonempty := fun i ↦ hUne.image (f i)
  have hg_ne : ∀ i, (g i '' V).Nonempty := fun i ↦ hVne.image (g i)
  have hf_bdd : ∀ i, IsBoundedSet δ (f i '' U) :=
    fun i ↦ isBoundedSet_image_left_of_isGenContractionPair hd (hfg i) hUne hUbdd
  have hg_bdd : ∀ i, IsBoundedSet δ (g i '' V) :=
    fun i ↦ isBoundedSet_image_left_of_isGenContractionPair hd ((hfg i).symm hd) hVne hVbdd
  have hUV_nn : 0 ≤ hausdorffDist δ U V := hd.hausdorffDist_nonneg hUne hUbdd hVne
  have hstep : ∀ i, hausdorffDist δ (f i '' U) (g i '' V) ≤ maxFactor α * hausdorffDist δ U V :=
    fun i ↦ (hausdorffDist_image_set_le_of_isGenContractionPair hd (hfg i) hUne hUbdd hVne
      hVbdd).trans (mul_le_mul_of_nonneg_right (le_maxFactor α i) hUV_nn)
  have hfinset : ∀ (s : Finset ι), s.Nonempty →
      hausdorffDist δ (⋃ i ∈ s, f i '' U) (⋃ i ∈ s, g i '' V) ≤
        maxFactor α * hausdorffDist δ U V := fun s hs ↦ by
    classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hstep a
    | cons a _ hat ht ih =>
      rw [biUnion_cons hat, biUnion_cons hat]
      exact (hd.hausdorffDist_union_le (hf_ne a) (hf_bdd a) (biUnion_nonempty ht _ hf_ne)
        (isBoundedSet_biUnion hd ht _ hf_bdd) (hg_ne a) (hg_bdd a) (biUnion_nonempty ht _ hg_ne)
        (isBoundedSet_biUnion hd ht _ hg_bdd)).trans (max_le (hstep a) ih)
  simpa [setHutchinsonOp_def] using hfinset Finset.univ Finset.univ_nonempty

/-- Finite Hutchinson operators associated with a family of generalized contraction pairs form a
generalized contraction pair on $(\mathcal{C}(X), H_\delta)$ with contraction constant
`PaperLib.DislocatedMetric.maxFactor α`. -/
theorem IsDislocatedMetric.isGenContractionPair_compactHutchinsonOp {δ : X → X → ℝ}
    [Fintype ι] [Nonempty ι] (hd : IsDislocatedMetric δ) {α : ι → ℝ} {f g : ι → X → X}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) (maxFactor α)
      (compactHutchinsonOp f fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i))
      (compactHutchinsonOp g
        fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)) :=
  ⟨maxFactor_nonneg fun i ↦ (hfg i).nonneg, maxFactor_lt_one fun i ↦ (hfg i).lt_one,
    fun U V ↦ hd.hausdorffDist_setHutchinsonOp_le hfg U.nonempty
      (U.isClosedBoundedSet hd).isBoundedSet V.nonempty (V.isClosedBoundedSet hd).isBoundedSet⟩

end HutchinsonOperators

/-! ### Abstract Contraction Pair Fixed Point and Generalized Collage Inequality -/

section AbstractContractionPair

variable {Y : Type*}

/-- Every nonempty space $X$ has a nonempty compact hyperspace `CompactSubsets δ`. -/
instance CompactSubsets.instNonempty {X : Type*} [Nonempty X] (δ : X → X → ℝ) :
    Nonempty (CompactSubsets δ) := ⟨CompactSubsets.singleton (Classical.arbitrary X)⟩

/-- Alternating iteration sequence for a pair of self-maps $(T, S)$ starting at $B_0$:
$B_0$, $B_{2n+1} = T(B_{2n})$, $B_{2n+2} = S(B_{2n+1})$. -/
@[expose] def altIterate (T S : Y → Y) (B₀ : Y) : ℕ → Y
  | 0 => B₀
  | k + 1 => if k % 2 = 0 then T (altIterate T S B₀ k) else S (altIterate T S B₀ k)

/-- Initial step $B_0$ of `PaperLib.DislocatedMetric.altIterate`. -/
@[simp] lemma altIterate_zero (T S : Y → Y) (B₀ : Y) : altIterate T S B₀ 0 = B₀ := rfl

lemma altIterate_succ (T S : Y → Y) (B₀ : Y) (k : ℕ) :
    altIterate T S B₀ (k + 1) =
      if k % 2 = 0 then T (altIterate T S B₀ k) else S (altIterate T S B₀ k) := rfl

/-- Odd-step recurrence $B_{2n+1} = T(B_{2n})$ for `PaperLib.DislocatedMetric.altIterate`. -/
lemma altIterate_even_succ (T S : Y → Y) (B₀ : Y) (n : ℕ) :
    altIterate T S B₀ (2 * n + 1) = T (altIterate T S B₀ (2 * n)) := by rw [altIterate_succ]; simp

/-- Even-step recurrence $B_{2n+2} = S(B_{2n+1})$ for `PaperLib.DislocatedMetric.altIterate`. -/
lemma altIterate_odd_succ (T S : Y → Y) (B₀ : Y) (n : ℕ) :
    altIterate T S B₀ (2 * n + 2) = S (altIterate T S B₀ (2 * n + 1)) := by
  rw [altIterate_succ]; simp

/-- Adjacent-step geometric decay for alternating iterates of a generalized contraction pair:
$\rho(B_{k+1}, B_k) \le \alpha^k \rho(T(B_0), B_0)$. -/
theorem IsDislocatedMetric.rho_altIterate_succ_le {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) (B₀ : Y) (k : ℕ) :
    ρ (altIterate T S B₀ (k + 1)) (altIterate T S B₀ k) ≤ α ^ k * ρ (T B₀) B₀ := by
  induction k with
  | zero => simp [altIterate_even_succ T S B₀ 0]
  | succ k ih =>
    have hstep : ρ (altIterate T S B₀ (k + 2)) (altIterate T S B₀ (k + 1)) ≤
        α * ρ (altIterate T S B₀ (k + 1)) (altIterate T S B₀ k) := by
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [altIterate_odd_succ, altIterate_even_succ, hρ.symm]
        exact (hTS.le_mul _ _).trans (by rw [hρ.symm])
      · have h2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by ring
        have h1 : 2 * n + 1 + 1 = 2 * n + 2 := by ring
        have h0 : 2 * (n + 1) = 2 * n + 2 := by ring
        rw [h2, altIterate_even_succ, h0, h1, altIterate_odd_succ]; exact hTS.le_mul _ _
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih hTS.nonneg).trans_eq (by rw [pow_succ']; ring))

private lemma sum_pow_range_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (d : ℕ) :
    ∑ k ∈ Finset.range d, α ^ k ≤ 1 / (1 - α) := by
  have hmul : (1 - α) * ∑ k ∈ Finset.range d, α ^ k = 1 - α ^ d := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  exact (le_div_iff₀' (sub_pos.mpr hα1)).mpr (by rw [hmul]; linarith [pow_nonneg hα0 d])

private lemma rho_altIterate_add_le {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ) {α : ℝ}
    {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) (B₀ : Y) (n d : ℕ) (hd : 1 ≤ d) :
    ρ (altIterate T S B₀ n) (altIterate T S B₀ (n + d)) ≤
      (∑ k ∈ Finset.range d, α ^ (n + k)) * ρ (T B₀) B₀ := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Finset.range_one, Finset.sum_singleton, add_zero, hρ.symm]
    exact hρ.rho_altIterate_succ_le hTS B₀ n
  | succ d _ ih =>
    rw [← Nat.add_assoc]
    refine (hρ.triangle _ (altIterate T S B₀ (n + d)) _).trans ?_
    rw [hρ.symm (altIterate T S B₀ (n + d)) (altIterate T S B₀ (n + d + 1))]
    exact (add_le_add ih (hρ.rho_altIterate_succ_le hTS B₀ (n + d))).trans_eq
      (by rw [Finset.sum_range_succ, add_mul])

/-- The alternating iterate sequence of a generalized contraction pair in a dislocated metric space
is $0$-Cauchy. -/
theorem IsDislocatedMetric.isZeroCauchySeq_altIterate {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) (B₀ : Y) :
    IsZeroCauchySeq ρ (altIterate T S B₀) := by
  rw [isZeroCauchySeq_iff]; intro ε hε
  have h1α : 0 < 1 - α := sub_pos.mpr hTS.lt_one
  have htend : Tendsto (fun N : ℕ ↦ 2 * (α ^ N / (1 - α)) * ρ (T B₀) B₀) atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hTS.nonneg hTS.lt_one
    simpa using ((hp.div_const (1 - α)).const_mul 2).mul_const (ρ (T B₀) B₀)
  rcases Metric.tendsto_atTop.mp htend ε hε with ⟨N, hN⟩
  have hN_lt : 2 * (α ^ N / (1 - α)) * ρ (T B₀) B₀ < ε := by
    have h0 := hN N le_rfl
    have hnn : 0 ≤ 2 * (α ^ N / (1 - α)) * ρ (T B₀) B₀ :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg hTS.nonneg N) h1α.le))
        (hρ.nonneg (T B₀) B₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hle_of_le : ∀ {p q : ℕ}, N ≤ p → p ≤ q →
      ρ (altIterate T S B₀ p) (altIterate T S B₀ q) ≤ 2 * (α ^ N / (1 - α)) * ρ (T B₀) B₀ := by
    intro p q hp hpq
    have hpow : α ^ p ≤ α ^ N := pow_le_pow_of_le_one hTS.nonneg hTS.lt_one.le hp
    have h0 : 0 ≤ ρ (T B₀) B₀ := hρ.nonneg (T B₀) B₀
    rcases hpq.eq_or_lt with rfl | hlt
    · have h1 : (1 : ℝ) ≤ 1 / (1 - α) := (one_le_div h1α).mpr (by linarith [hTS.nonneg])
      have hαp : α ^ p ≤ α ^ N / (1 - α) := hpow.trans ((mul_one _).symm.le.trans
        ((mul_le_mul_of_nonneg_left h1 (pow_nonneg hTS.nonneg N)).trans_eq (by ring)))
      have hstep : 2 * ρ (altIterate T S B₀ p) (altIterate T S B₀ (p + 1)) ≤
          2 * (α ^ p * ρ (T B₀) B₀) := by
        rw [hρ.symm (altIterate T S B₀ p) (altIterate T S B₀ (p + 1))]
        exact mul_le_mul_of_nonneg_left (hρ.rho_altIterate_succ_le hTS B₀ p) (by norm_num)
      refine ((hρ.self_le_two_mul _ (altIterate T S B₀ (p + 1))).trans hstep).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαp h0) (by norm_num)
    · have hadd := rho_altIterate_add_le hρ hTS B₀ p (q - p) (Nat.sub_pos_of_lt hlt)
      rw [Nat.add_sub_of_le hlt.le] at hadd
      have hsum : ∑ k ∈ Finset.range (q - p), α ^ (p + k) ≤ α ^ N / (1 - α) := by
        simp_rw [pow_add, ← Finset.mul_sum]
        exact (mul_le_mul hpow (sum_pow_range_le hTS.nonneg hTS.lt_one _)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hTS.nonneg _)
          (pow_nonneg hTS.nonneg N)).trans_eq (by ring)
      have h2 : α ^ N / (1 - α) ≤ 2 * (α ^ N / (1 - α)) := by
        linarith [div_nonneg (pow_nonneg hTS.nonneg N) h1α.le]
      exact hadd.trans (mul_le_mul_of_nonneg_right (hsum.trans h2) h0)
  rcases le_total m n with hmn | hnm
  · exact (hle_of_le hm hmn).trans_lt hN_lt
  · rw [hρ.symm]; exact (hle_of_le hn hnm).trans_lt hN_lt

private lemma eq_of_le_mul_of_lt_one {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ) {α : ℝ}
    (hα1 : α < 1) {A B : Y} (hle : ρ A B ≤ α * ρ A B) : A = B :=
  hρ.eq_of_zero (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - α) * ρ A B ≤ 0) (sub_pos.mpr hα1))
    (hρ.nonneg A B))

/-- Existence and uniqueness of a common fixed point for any generalized contraction pair $(T, S)$
on a nonempty $0$-complete dislocated metric space $(Y, \rho)$. -/
theorem IsDislocatedMetric.existsUnique_commonFixedPt_of_isGenContractionPair
    [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ) (hcomp : IsZeroComplete ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) :
    ∃! A : Y, T A = A ∧ S A = A := by
  let B₀ : Y := Classical.arbitrary Y
  rcases hcomp (altIterate T S B₀) (hρ.isZeroCauchySeq_altIterate hTS B₀) with ⟨Astar, hconv⟩
  rw [convergesToZero_iff] at hconv
  have hodd : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n + 1)) Astar) atTop (nhds 0) :=
    hconv.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have heven : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n + 2)) Astar) atTop (nhds 0) :=
    hconv.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have heven0 : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n)) Astar) atTop (nhds 0) :=
    hconv.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have hTA : T Astar = Astar := by
    have hbound : ∀ n, ρ (T Astar) Astar ≤
        α * ρ (altIterate T S B₀ (2 * n + 1)) Astar + ρ (altIterate T S B₀ (2 * n + 2)) Astar :=
      fun n ↦ (hρ.triangle _ (altIterate T S B₀ (2 * n + 2)) _).trans <| by
        rw [altIterate_odd_succ]
        exact (add_le_add (hTS.le_mul _ _) le_rfl).trans_eq (by rw [hρ.symm Astar])
    have hto0 : Tendsto (fun n ↦ α * ρ (altIterate T S B₀ (2 * n + 1)) Astar +
        ρ (altIterate T S B₀ (2 * n + 2)) Astar) atTop (nhds 0) := by
      simpa using (hodd.const_mul α).add heven
    exact hρ.eq_of_zero (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hto0 hbound) (hρ.nonneg _ _))
  have hSA : S Astar = Astar := by
    have hbound : ∀ n, ρ Astar (S Astar) ≤
        ρ (altIterate T S B₀ (2 * n + 1)) Astar + α * ρ (altIterate T S B₀ (2 * n)) Astar :=
      fun n ↦ (hρ.triangle _ (altIterate T S B₀ (2 * n + 1)) _).trans <| by
        rw [altIterate_even_succ, hρ.symm Astar]; exact add_le_add le_rfl (hTS.le_mul _ _)
    have hto0 : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n + 1)) Astar +
        α * ρ (altIterate T S B₀ (2 * n)) Astar) atTop (nhds 0) := by
      simpa using hodd.add (heven0.const_mul α)
    exact (hρ.eq_of_zero (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hto0 hbound) (hρ.nonneg _ _))).symm
  refine ⟨Astar, ⟨hTA, hSA⟩, fun B ⟨hTB, _⟩ ↦ eq_of_le_mul_of_lt_one hρ hTS.lt_one ?_⟩
  calc
    ρ B Astar = ρ (T B) (S Astar) := by rw [hTB, hSA]
    _ ≤ α * ρ B Astar := hTS.le_mul B Astar

/-- Distinguished common fixed point of a generalized contraction pair $(T, S)$ on a nonempty
$0$-complete dislocated metric space $(Y, \rho)$. -/
@[expose] noncomputable def commonFixedPt [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) : Y :=
  (hρ.existsUnique_commonFixedPt_of_isGenContractionPair hcomp hTS).choose

lemma commonFixedPt_def [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) :
    commonFixedPt hρ hcomp hTS =
      (hρ.existsUnique_commonFixedPt_of_isGenContractionPair hcomp hTS).choose := rfl

/-- Left fixed-point equation $T(A^*) = A^*$ for `PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem commonFixedPt_left [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) :
    T (commonFixedPt hρ hcomp hTS) = commonFixedPt hρ hcomp hTS :=
  (hρ.existsUnique_commonFixedPt_of_isGenContractionPair hcomp hTS).choose_spec.1.1

/-- Right fixed-point equation $S(A^*) = A^*$ for `PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem commonFixedPt_right [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) :
    S (commonFixedPt hρ hcomp hTS) = commonFixedPt hρ hcomp hTS :=
  (hρ.existsUnique_commonFixedPt_of_isGenContractionPair hcomp hTS).choose_spec.1.2

/-- Vanishing self-distance $\rho(A^*, A^*) = 0$ at `PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem commonFixedPt_self_eq_zero [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) :
    ρ (commonFixedPt hρ hcomp hTS) (commonFixedPt hρ hcomp hTS) = 0 := by
  have hle : ρ (commonFixedPt hρ hcomp hTS) (commonFixedPt hρ hcomp hTS) ≤
      α * ρ (commonFixedPt hρ hcomp hTS) (commonFixedPt hρ hcomp hTS) := by
    nth_rw 1 [← commonFixedPt_left hρ hcomp hTS]; nth_rw 2 [← commonFixedPt_right hρ hcomp hTS]
    exact hTS.le_mul _ _
  exact le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith : (1 - α) * ρ (commonFixedPt hρ hcomp hTS) (commonFixedPt hρ hcomp hTS) ≤ 0)
    (sub_pos.mpr hTS.lt_one)) (hρ.nonneg _ _)

/-- Any fixed point of the left member $T$ equals `PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem eq_commonFixedPt_of_left [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    {B : Y} (hB : T B = B) : B = commonFixedPt hρ hcomp hTS := by
  refine eq_of_le_mul_of_lt_one hρ hTS.lt_one ?_
  nth_rw 1 [← hB, ← commonFixedPt_right hρ hcomp hTS]; exact hTS.le_mul B _

/-- Any fixed point of the right member $S$ equals `PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem eq_commonFixedPt_of_right [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    {B : Y} (hB : S B = B) : B = commonFixedPt hρ hcomp hTS := by
  refine (eq_of_le_mul_of_lt_one hρ hTS.lt_one ?_).symm
  nth_rw 1 [← commonFixedPt_left hρ hcomp hTS, ← hB]; exact hTS.le_mul _ B

private lemma rho_left_step_le [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (U : Y) : ρ (T U) (commonFixedPt hρ hcomp hTS) ≤ α * ρ U (commonFixedPt hρ hcomp hTS) := by
  nth_rw 1 [← commonFixedPt_right hρ hcomp hTS]; exact hTS.le_mul U _

private lemma rho_right_step_le [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (U : Y) : ρ (S U) (commonFixedPt hρ hcomp hTS) ≤ α * ρ U (commonFixedPt hρ hcomp hTS) := by
  rw [hρ.symm, hρ.symm U]; nth_rw 1 [← commonFixedPt_left hρ hcomp hTS]; exact hTS.le_mul _ U

/-- Geometric convergence bound for pure left iterates $T^k(B)$ toward
`PaperLib.DislocatedMetric.commonFixedPt`: $\rho(T^k(B), A^*) \le \alpha^k\,\rho(B, A^*)$. -/
theorem rho_iterate_left_le [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (B : Y) (k : ℕ) :
    ρ (T^[k] B) (commonFixedPt hρ hcomp hTS) ≤ α ^ k * ρ B (commonFixedPt hρ hcomp hTS) := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact (rho_left_step_le hρ hcomp hTS _).trans
      ((mul_le_mul_of_nonneg_left ih hTS.nonneg).trans_eq (by rw [pow_succ']; ring))

/-- Geometric convergence bound for pure right iterates $S^k(B)$ toward
`PaperLib.DislocatedMetric.commonFixedPt`: $\rho(S^k(B), A^*) \le \alpha^k\,\rho(B, A^*)$. -/
theorem rho_iterate_right_le [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (B : Y) (k : ℕ) :
    ρ (S^[k] B) (commonFixedPt hρ hcomp hTS) ≤ α ^ k * ρ B (commonFixedPt hρ hcomp hTS) := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact (rho_right_step_le hρ hcomp hTS _).trans
      ((mul_le_mul_of_nonneg_left ih hTS.nonneg).trans_eq (by rw [pow_succ']; ring))

/-- Geometric convergence bound for alternating iterates `PaperLib.DislocatedMetric.altIterate`
toward `PaperLib.DislocatedMetric.commonFixedPt`: $\rho(B_k, A^*) \le \alpha^k\,\rho(B, A^*)$. -/
theorem rho_altIterate_le [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (B : Y) (k : ℕ) :
    ρ (altIterate T S B k) (commonFixedPt hρ hcomp hTS) ≤
      α ^ k * ρ B (commonFixedPt hρ hcomp hTS) := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [altIterate_succ]; split_ifs
    · exact (rho_left_step_le hρ hcomp hTS _).trans
        ((mul_le_mul_of_nonneg_left ih hTS.nonneg).trans_eq (by rw [pow_succ']; ring))
    · exact (rho_right_step_le hρ hcomp hTS _).trans
        ((mul_le_mul_of_nonneg_left ih hTS.nonneg).trans_eq (by rw [pow_succ']; ring))

private lemma convergesToZero_of_le_pow_mul {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {x : ℕ → Y} {Astar : Y} (C : ℝ)
    (hle : ∀ k, ρ (x k) Astar ≤ α ^ k * C) : ConvergesToZero ρ x Astar := by
  rw [convergesToZero_iff]
  have hto0 : Tendsto (fun k : ℕ ↦ α ^ k * C) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hto0
    (fun k ↦ hρ.nonneg (x k) Astar) hle

/-- Every pure left iterate sequence $(T^k(B))_{k \in \mathbb{N}}$ $0$-converges to
`PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem tendsto_iterate_left [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (B : Y) : ConvergesToZero ρ (fun k ↦ T^[k] B) (commonFixedPt hρ hcomp hTS) :=
  convergesToZero_of_le_pow_mul hρ hTS.nonneg hTS.lt_one _ (rho_iterate_left_le hρ hcomp hTS B)

/-- Every pure right iterate sequence $(S^k(B))_{k \in \mathbb{N}}$ $0$-converges to
`PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem tendsto_iterate_right [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (B : Y) : ConvergesToZero ρ (fun k ↦ S^[k] B) (commonFixedPt hρ hcomp hTS) :=
  convergesToZero_of_le_pow_mul hρ hTS.nonneg hTS.lt_one _ (rho_iterate_right_le hρ hcomp hTS B)

/-- Every alternating iterate sequence `PaperLib.DislocatedMetric.altIterate T S B` $0$-converges
to `PaperLib.DislocatedMetric.commonFixedPt`. -/
theorem tendsto_altIterate [Nonempty Y] {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    (hcomp : IsZeroComplete ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S)
    (B : Y) : ConvergesToZero ρ (altIterate T S B) (commonFixedPt hρ hcomp hTS) :=
  convergesToZero_of_le_pow_mul hρ hTS.nonneg hTS.lt_one _ (rho_altIterate_le hρ hcomp hTS B)

/-- Abstract generalized collage inequality (left branch): if $S(A^*) = A^*$ and
$\rho(A, T(A)) \le \varepsilon$, then $\rho(A, A^*) \le \varepsilon / (1 - \alpha)$. -/
theorem IsDislocatedMetric.dist_le_div_of_left {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) {A Astar : Y}
    (hS : S Astar = Astar) {ε : ℝ} (hε : ρ A (T A) ≤ ε) : ρ A Astar ≤ ε / (1 - α) := by
  have hstep : ρ (T A) Astar ≤ α * ρ A Astar := by nth_rw 1 [← hS]; exact hTS.le_mul A Astar
  have htri := (hρ.triangle A (T A) Astar).trans (add_le_add hε hstep)
  exact (le_div_iff₀ (sub_pos.mpr hTS.lt_one)).mpr (by linarith)

/-- Abstract generalized collage inequality (right branch): if $T(A^*) = A^*$ and
$\rho(A, S(A)) \le \varepsilon$, then $\rho(A, A^*) \le \varepsilon / (1 - \alpha)$. -/
theorem IsDislocatedMetric.dist_le_div_of_right {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) {A Astar : Y}
    (hT : T Astar = Astar) {ε : ℝ} (hε : ρ A (S A) ≤ ε) : ρ A Astar ≤ ε / (1 - α) :=
  hρ.dist_le_div_of_left (hTS.symm hρ) hT hε

/-- Abstract generalized collage inequality: if $T(A^*) = S(A^*) = A^*$ and either
$\rho(A, T(A)) \le \varepsilon$ or $\rho(A, S(A)) \le \varepsilon$, then
$\rho(A, A^*) \le \varepsilon / (1 - \alpha)$. -/
theorem IsDislocatedMetric.dist_le_div_of_or {ρ : Y → Y → ℝ} (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) {A Astar : Y}
    (hT : T Astar = Astar) (hS : S Astar = Astar) {ε : ℝ}
    (hε : ρ A (T A) ≤ ε ∨ ρ A (S A) ≤ ε) : ρ A Astar ≤ ε / (1 - α) :=
  hε.elim (hρ.dist_le_div_of_left hTS hS) (hρ.dist_le_div_of_right hTS hT)

end AbstractContractionPair

/-! ### Hutchinson Common Attractor, Convergence, and Collage Estimate on $\mathcal{C}(X)$ -/

section HutchinsonAttractor

variable {X ι : Type*} [Nonempty X] {δ : X → X → ℝ} [Fintype ι] [Nonempty ι]
  {α : ι → ℝ} {f g : ι → X → X}

/-- Distinguished common compact attractor $A^* \in \mathcal{C}(X)$ of a finite nonempty family of
generalized contraction pairs $(f_i, g_i)_{i \in \iota}$ on a nonempty $0$-complete dislocated
metric space $(X, \delta)$. -/
@[expose] noncomputable def hutchinsonAttractor (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    CompactSubsets δ :=
  commonFixedPt hd.isDislocatedMetric_hausdorffDist_compactSubsets
    (hd.isZeroComplete_hausdorffDist_compactSubsets hcomp)
    (hd.isGenContractionPair_compactHutchinsonOp hfg)

lemma hutchinsonAttractor_def (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    hutchinsonAttractor hd hcomp hfg =
      commonFixedPt hd.isDislocatedMetric_hausdorffDist_compactSubsets
        (hd.isZeroComplete_hausdorffDist_compactSubsets hcomp)
        (hd.isGenContractionPair_compactHutchinsonOp hfg) := rfl

/-- Left invariance $T(A^*) = A^*$ of `PaperLib.DislocatedMetric.hutchinsonAttractor`. -/
theorem hutchinsonAttractor_left (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    compactHutchinsonOp f (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i))
      (hutchinsonAttractor hd hcomp hfg) = hutchinsonAttractor hd hcomp hfg :=
  commonFixedPt_left _ (hd.isZeroComplete_hausdorffDist_compactSubsets hcomp)
    (hd.isGenContractionPair_compactHutchinsonOp hfg)

/-- Right invariance $S(A^*) = A^*$ of `PaperLib.DislocatedMetric.hutchinsonAttractor`. -/
theorem hutchinsonAttractor_right (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    compactHutchinsonOp g (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i))
      (hutchinsonAttractor hd hcomp hfg) = hutchinsonAttractor hd hcomp hfg :=
  commonFixedPt_right _ (hd.isZeroComplete_hausdorffDist_compactSubsets hcomp)
    (hd.isGenContractionPair_compactHutchinsonOp hfg)

/-- Vanishing self-distance $H_\delta(A^*, A^*) = 0$ of
`PaperLib.DislocatedMetric.hutchinsonAttractor`. -/
theorem hausdorffDist_hutchinsonAttractor_self (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    hausdorffDist δ (hutchinsonAttractor hd hcomp hfg) (hutchinsonAttractor hd hcomp hfg) = 0 :=
  commonFixedPt_self_eq_zero _ (hd.isZeroComplete_hausdorffDist_compactSubsets hcomp)
    (hd.isGenContractionPair_compactHutchinsonOp hfg)

/-- Existence and uniqueness of the common compact attractor on $\mathcal{C}(X)$. -/
theorem existsUnique_hutchinsonAttractor (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    ∃! A : CompactSubsets δ,
      compactHutchinsonOp f
          (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)) A = A ∧
        compactHutchinsonOp g
          (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)) A = A :=
  IsDislocatedMetric.existsUnique_commonFixedPt_of_isGenContractionPair
    hd.isDislocatedMetric_hausdorffDist_compactSubsets
    (hd.isZeroComplete_hausdorffDist_compactSubsets hcomp)
    (hd.isGenContractionPair_compactHutchinsonOp hfg)

/-- Uniqueness of `PaperLib.DislocatedMetric.hutchinsonAttractor` among fixed points of $T$. -/
theorem eq_hutchinsonAttractor_of_left (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) {A : CompactSubsets δ}
    (hA : compactHutchinsonOp f
      (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)) A = A) :
    A = hutchinsonAttractor hd hcomp hfg :=
  eq_commonFixedPt_of_left _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) hA

/-- Uniqueness of `PaperLib.DislocatedMetric.hutchinsonAttractor` among fixed points of $S$. -/
theorem eq_hutchinsonAttractor_of_right (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) {A : CompactSubsets δ}
    (hA : compactHutchinsonOp g
      (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)) A = A) :
    A = hutchinsonAttractor hd hcomp hfg :=
  eq_commonFixedPt_of_right _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) hA

/-- Geometric convergence rate $H_\delta(T^k(B), A^*) \le \alpha_*^k\,H_\delta(B, A^*)$ in
$\mathcal{C}(X)$. -/
theorem hausdorffDist_iterate_left_le (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (B : CompactSubsets δ) (k : ℕ) :
    hausdorffDist δ ((compactHutchinsonOp f
        (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)))^[k] B)
      (hutchinsonAttractor hd hcomp hfg) ≤
      (maxFactor α) ^ k * hausdorffDist δ B (hutchinsonAttractor hd hcomp hfg) :=
  rho_iterate_left_le _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) B k

/-- Geometric convergence rate $H_\delta(S^k(B), A^*) \le \alpha_*^k\,H_\delta(B, A^*)$ in
$\mathcal{C}(X)$. -/
theorem hausdorffDist_iterate_right_le (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (B : CompactSubsets δ) (k : ℕ) :
    hausdorffDist δ ((compactHutchinsonOp g
        (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)))^[k] B)
      (hutchinsonAttractor hd hcomp hfg) ≤
      (maxFactor α) ^ k * hausdorffDist δ B (hutchinsonAttractor hd hcomp hfg) :=
  rho_iterate_right_le _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) B k

/-- Geometric convergence rate $H_\delta(B_k, A^*) \le \alpha_*^k\,H_\delta(B, A^*)$ for
alternating Hutchinson iterates in $\mathcal{C}(X)$. -/
theorem hausdorffDist_altIterate_le (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (B : CompactSubsets δ) (k : ℕ) :
    hausdorffDist δ ((altIterate
        (compactHutchinsonOp f
          (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)))
        (compactHutchinsonOp g
          (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)))
        B k : CompactSubsets δ) : Set X) (hutchinsonAttractor hd hcomp hfg) ≤
      (maxFactor α) ^ k * hausdorffDist δ B (hutchinsonAttractor hd hcomp hfg) :=
  rho_altIterate_le _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) B k

/-- Global $0$-convergence of pure left Hutchinson iterates $(T^k(B))$ in
$(\mathcal{C}(X), H_\delta)$. -/
theorem tendsto_hutchinson_iterate_left (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (B : CompactSubsets δ) :
    ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
      (fun k ↦ (compactHutchinsonOp f
        (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)))^[k] B)
      (hutchinsonAttractor hd hcomp hfg) :=
  tendsto_iterate_left _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) B

/-- Global $0$-convergence of pure right Hutchinson iterates $(S^k(B))$ in
$(\mathcal{C}(X), H_\delta)$. -/
theorem tendsto_hutchinson_iterate_right (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (B : CompactSubsets δ) :
    ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
      (fun k ↦ (compactHutchinsonOp g
        (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)))^[k] B)
      (hutchinsonAttractor hd hcomp hfg) :=
  tendsto_iterate_right _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) B

/-- Global $0$-convergence of alternating Hutchinson iterates in $(\mathcal{C}(X), H_\delta)$. -/
theorem tendsto_hutchinson_altIterate (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (B : CompactSubsets δ) :
    ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
      (altIterate
        (compactHutchinsonOp f
          (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)))
        (compactHutchinsonOp g
          (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i))) B)
      (hutchinsonAttractor hd hcomp hfg) :=
  tendsto_altIterate _ _ (hd.isGenContractionPair_compactHutchinsonOp hfg) B

/-- Generalized collage inequality on $\mathcal{C}(X)$: if either
$H_\delta(A, T(A)) \le \varepsilon$ or $H_\delta(A, S(A)) \le \varepsilon$, then
$H_\delta(A, A^*) \le \varepsilon / (1 - \alpha_*)$. -/
theorem hausdorffDist_hutchinson_collage (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) {A : CompactSubsets δ} {ε : ℝ}
    (hε : hausdorffDist δ A (setHutchinsonOp f (A : Set X)) ≤ ε ∨
      hausdorffDist δ A (setHutchinsonOp g (A : Set X)) ≤ ε) :
    hausdorffDist δ A (hutchinsonAttractor hd hcomp hfg) ≤ ε / (1 - maxFactor α) :=
  hd.isDislocatedMetric_hausdorffDist_compactSubsets.dist_le_div_of_or
    (hd.isGenContractionPair_compactHutchinsonOp hfg)
    (hutchinsonAttractor_left hd hcomp hfg) (hutchinsonAttractor_right hd hcomp hfg) hε

end HutchinsonAttractor

/-! ### Concrete Positive Witness on $(\mathbb{R}, \delta_{3/2})$ -/

section ConcreteWitness

private lemma isGenContractionPair_skewThreeHalvesDist_mul {a b α : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hdiag : a + b ≤ α * (3 / 2 : ℝ)) (hselfa : (3 / 2 : ℝ) * a ≤ α) (hb_le : b ≤ α) :
    IsGenContractionPair skewThreeHalvesDist α (fun x ↦ a * x) (fun x ↦ b * x) := by
  have ha_le : a ≤ α := by linarith
  refine ⟨hα0, hα1, fun x y ↦ ?_⟩; dsimp only
  by_cases hxy : x = y <;> by_cases hfx : a * x = b * y
  · subst hxy
    rw [hfx, skewThreeHalvesDist_self, skewThreeHalvesDist_self, abs_mul, abs_of_nonneg hb]
    exact (by ring : (3 / 2 : ℝ) * (b * |x|) = b * ((3 / 2 : ℝ) * |x|)).le.trans
      (mul_le_mul_of_nonneg_right hb_le (by positivity))
  · subst hxy
    rw [skewThreeHalvesDist_of_ne hfx, skewThreeHalvesDist_self, abs_mul, abs_mul,
      abs_of_nonneg ha, abs_of_nonneg hb]
    exact (by ring : a * |x| + b * |x| = (a + b) * |x|).le.trans
      ((mul_le_mul_of_nonneg_right hdiag (abs_nonneg x)).trans_eq (by ring))
  · rw [hfx, skewThreeHalvesDist_self, skewThreeHalvesDist_of_ne hxy, abs_mul, abs_of_nonneg hb]
    have heq : (3 / 2 : ℝ) * (b * |y|) = ((3 / 2 : ℝ) * a) * |x| := by
      rw [← abs_of_nonneg hb, ← abs_mul, ← hfx, abs_mul, abs_of_nonneg ha]; ring
    exact heq.le.trans ((mul_le_mul_of_nonneg_right hselfa (abs_nonneg x)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg y)) hα0))
  · rw [skewThreeHalvesDist_of_ne hfx, skewThreeHalvesDist_of_ne hxy, abs_mul, abs_mul,
      abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_right ha_le (abs_nonneg x))
      (mul_le_mul_of_nonneg_right hb_le (abs_nonneg y))).trans_eq (by ring)

private noncomputable def skewLeftPair (i : Fin 2) : ℝ → ℝ :=
  if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else fun x ↦ (1 / 5 : ℝ) * x

private noncomputable def skewRightPair (i : Fin 2) : ℝ → ℝ :=
  if i = 0 then fun x ↦ (1 / 4 : ℝ) * x else fun x ↦ (1 / 6 : ℝ) * x

private noncomputable def skewPairFactor (i : Fin 2) : ℝ := if i = 0 then (1 / 2 : ℝ) else 1 / 3

private lemma isGenContractionPair_skewPair (i : Fin 2) :
    IsGenContractionPair skewThreeHalvesDist (skewPairFactor i) (skewLeftPair i)
      (skewRightPair i) := by
  fin_cases i
  · change IsGenContractionPair skewThreeHalvesDist (1 / 2)
      (fun x ↦ (1 / 3 : ℝ) * x) (fun x ↦ (1 / 4 : ℝ) * x)
    exact isGenContractionPair_skewThreeHalvesDist_mul (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change IsGenContractionPair skewThreeHalvesDist (1 / 3)
      (fun x ↦ (1 / 5 : ℝ) * x) (fun x ↦ (1 / 6 : ℝ) * x)
    exact isGenContractionPair_skewThreeHalvesDist_mul (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma maxFactor_skewPairFactor : maxFactor skewPairFactor = (1 / 2 : ℝ) := by
  refine le_antisymm ?_ (by simpa [skewPairFactor] using le_maxFactor skewPairFactor 0)
  rw [maxFactor_def]
  have hsup : ∀ (s : Finset (Fin 2)) (hs : s.Nonempty), s.sup' hs skewPairFactor ≤ 1 / 2 := by
    classical intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton a => fin_cases a <;> norm_num [skewPairFactor]
    | cons a _ _ ht ih =>
      rw [Finset.sup'_cons ht]; exact max_le (by fin_cases a <;> norm_num [skewPairFactor]) ih
  exact hsup Finset.univ Finset.univ_nonempty

private lemma hausdorffDist_singleton_one_skewLeftPair_le :
    hausdorffDist skewThreeHalvesDist (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1)
      (setHutchinsonOp skewLeftPair
        (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1 : Set ℝ)) ≤ (4 / 3 : ℝ) := by
  have hd := isDislocatedMetric_skewThreeHalvesDist
  have h1ne : ({1} : Set ℝ).Nonempty := singleton_nonempty 1
  have hT1bdd : IsBoundedSet skewThreeHalvesDist (setHutchinsonOp skewLeftPair ({1} : Set ℝ)) :=
    hd.isBoundedSet_of_isCompactSet (setHutchinsonOp_isCompactSet skewLeftPair
      (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair
        (isGenContractionPair_skewPair i)) (isCompactSet_singleton skewThreeHalvesDist 1))
  rw [CompactSubsets.coe_singleton, hd.hausdorffDist_le_iff h1ne (hd.isBoundedSet_singleton 1)
    (setHutchinsonOp_nonempty skewLeftPair h1ne) hT1bdd]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [mem_singleton_iff.mp ha]
    have hmem : (1 / 3 : ℝ) ∈ setHutchinsonOp skewLeftPair ({1} : Set ℝ) :=
      mem_setHutchinsonOp_iff.mpr ⟨0, 1, rfl, by norm_num [skewLeftPair]⟩
    refine (hd.ptSetDist_le_of_mem 1 hmem).trans ?_
    rw [skewThreeHalvesDist_of_ne (by norm_num)]; norm_num
  · rw [ptSetDist_singleton]
    rcases mem_setHutchinsonOp_iff.mp hb with ⟨i, u, hu, rfl⟩; rw [mem_singleton_iff.mp hu]
    fin_cases i
    · change skewThreeHalvesDist ((1 / 3 : ℝ) * 1) 1 ≤ 4 / 3
      rw [skewThreeHalvesDist_of_ne (by norm_num)]; norm_num
    · change skewThreeHalvesDist ((1 / 5 : ℝ) * 1) 1 ≤ 4 / 3
      rw [skewThreeHalvesDist_of_ne (by norm_num)]; norm_num

/-- Concrete positive witness on $(\mathbb{R}, \delta_{3/2})$: the two-pair Hutchinson operator
$T(U) = (U / 3) \cup (U / 5)$, $S(U) = (U / 4) \cup (U / 6)$ admits $\{0\}$ as its unique common
compact attractor with contraction factor $\alpha_* = 1 / 2$. -/
theorem hutchinsonAttractor_skewThreeHalvesDist_eq_singleton_zero :
    ∃ hfg : ∀ i : Fin 2, IsGenContractionPair skewThreeHalvesDist
        ((fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 3) i)
        ((fun i : Fin 2 ↦
          if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else fun x ↦ (1 / 5 : ℝ) * x) i)
        ((fun i : Fin 2 ↦
          if i = 0 then fun x ↦ (1 / 4 : ℝ) * x else fun x ↦ (1 / 6 : ℝ) * x) i),
      maxFactor (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 3) = (1 / 2 : ℝ) ∧
        hutchinsonAttractor isDislocatedMetric_skewThreeHalvesDist
          isZeroComplete_skewThreeHalvesDist hfg = CompactSubsets.singleton 0 := by
  refine ⟨isGenContractionPair_skewPair, maxFactor_skewPairFactor,
    (eq_hutchinsonAttractor_of_left isDislocatedMetric_skewThreeHalvesDist
      isZeroComplete_skewThreeHalvesDist isGenContractionPair_skewPair ?_).symm⟩
  refine SetLike.coe_injective (Set.ext fun x ↦ ?_)
  rw [coe_compactHutchinsonOp, CompactSubsets.coe_singleton, mem_setHutchinsonOp_iff,
    mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, u, hu, rfl⟩; rw [mem_singleton_iff.mp hu]; fin_cases i <;> norm_num [skewLeftPair]
  · rw [hx]; exact ⟨0, 0, rfl, by norm_num [skewLeftPair]⟩

/-- Concrete generalized collage witness on $(\mathbb{R}, \delta_{3/2})$: for the two-pair
Hutchinson operator $(T, S)$ with $T(U) = (U / 3) \cup (U / 5)$, $S(U) = (U / 4) \cup (U / 6)$,
and contraction bound $\alpha_* = 1/2$, testing at $A = \{1\}$ yields
$H_{\delta_{3/2}}(\{1\}, T(\{1\})) \le 4/3$ and $H_{\delta_{3/2}}(\{1\}, A^*) \le 8/3$. -/
theorem hausdorffDist_singleton_one_hutchinsonAttractor_skewThreeHalvesDist_le :
    ∃ hfg : ∀ i : Fin 2, IsGenContractionPair skewThreeHalvesDist
        ((fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 3) i)
        ((fun i : Fin 2 ↦
          if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else fun x ↦ (1 / 5 : ℝ) * x) i)
        ((fun i : Fin 2 ↦
          if i = 0 then fun x ↦ (1 / 4 : ℝ) * x else fun x ↦ (1 / 6 : ℝ) * x) i),
      hausdorffDist skewThreeHalvesDist (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1)
          (setHutchinsonOp
            (fun i : Fin 2 ↦ if i = 0 then fun x ↦ (1 / 3 : ℝ) * x else fun x ↦ (1 / 5 : ℝ) * x)
            (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1 : Set ℝ)) ≤
        (4 / 3 : ℝ) ∧
      hausdorffDist skewThreeHalvesDist (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1)
          (hutchinsonAttractor isDislocatedMetric_skewThreeHalvesDist
            isZeroComplete_skewThreeHalvesDist hfg) ≤ (8 / 3 : ℝ) := by
  refine ⟨isGenContractionPair_skewPair, hausdorffDist_singleton_one_skewLeftPair_le, ?_⟩
  have hcol := hausdorffDist_hutchinson_collage isDislocatedMetric_skewThreeHalvesDist
    isZeroComplete_skewThreeHalvesDist isGenContractionPair_skewPair
    (A := CompactSubsets.singleton 1) (ε := 4 / 3)
    (Or.inl hausdorffDist_singleton_one_skewLeftPair_le)
  have hbound : (4 / 3 : ℝ) / (1 - maxFactor skewPairFactor) ≤ 8 / 3 := by
    rw [maxFactor_skewPairFactor]
    norm_num
  exact hcol.trans hbound

end ConcreteWitness

end PaperLib.DislocatedMetric
