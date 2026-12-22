/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Strong Relative Interior, Robinson–Ursescu Regularity, and Attouch–Brezis Duality

Infinite-dimensional convex optimization problems constrained to closed subspaces or affine
manifolds typically violate Rockafellar's topological interior qualification because the relevant
effective domains have empty norm interior. Attouch and Brezis showed that on complete normed
spaces, strong Fenchel–Rockafellar duality and exact subdifferential sum/chain rules remain valid
whenever a shift parameter $r$ lies in the *strong relative interior* $\mathrm{sri}$ of the
domain-difference set—meaning the positive conical hull of the translated set is a *closed* linear
subspace.

This module develops the theory under standard Lean axioms:
1. **Conical hull and strong relative interior**: `VariationalAnalysis.posConeGen`, subspace
   characterizations (`VariationalAnalysis.posConeGen_eq_span_iff_neg_mem`,
   `VariationalAnalysis.exists_submodule_eq_posConeGen_iff`),
   `VariationalAnalysis.strongRelInterior`, and coincidence with `intrinsicInterior` on convex
   subsets of finite-dimensional normed spaces
   (`VariationalAnalysis.strongRelInterior_eq_intrinsicInterior_of_convex`).
2. **Robinson–Ursescu theorem at the origin**: `VariationalAnalysis.robinson_ursescu_at_zero`,
   proved via Baire category on the closed subspace $V$ and a dyadic approximation scheme.
3. **Attouch–Brezis duality and subdifferential calculus**: Banach strong duality
   (`VariationalAnalysis.attouch_brezis_duality_banach`), Hilbert strong duality
   (`VariationalAnalysis.attouch_brezis_duality_hilbert`), and Hilbert composite subdifferential
   calculus (`VariationalAnalysis.attouch_brezis_subdifferential_add_comp_hilbert`).
4. **Finite-sum Hilbert product calculus and qualification criteria**:
   `VariationalAnalysis.compositeDomainDiff`, `VariationalAnalysis.attouch_brezis_sum_comp_hilbert`,
   `VariationalAnalysis.attouch_brezis_sum_comp_hilbert_of_isMinOn`,
   `VariationalAnalysis.mem_strongRelInterior_compositeDomainDiff_of_forall_ne_top`, and
   `VariationalAnalysis.mem_strongRelInterior_compositeDomainDiff_of_mem_intrinsicInterior`.
5. **Witnesses**: empty-interior subspace applicability in $\mathbb{R}^2$
   (`VariationalAnalysis.exists_hyperplane_strongRelInterior_witness`) and qualification sharpness
   on $\mathbb{R}$ (`VariationalAnalysis.attouch_brezis_qualification_sharpness_real`).

## References

- H. Attouch and H. Brezis, *Duality for the sum of convex functions in general Banach spaces*,
  Aspects of Mathematics and its Applications, North-Holland Math. Library 34 (1986), 125–133;
  see also *J. Math. Pures Appl.* 65 (1986), 109–131.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2011, §6.2, §15.3, §16.4.
* Buris Tongnoi, *Tseng's Algorithm with Extrapolation from the Past Endowed with Variable
  Metrics and Error Terms*, arXiv:2207.11107 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter (Tendsto atTop)
open Set Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace VariationalAnalysis

private lemma convex_sub_const {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : ℝ}
    (hab : a + b = 1) (x₁ x₂ c : E) :
    (a • x₁ + b • x₂) - c = a • (x₁ - c) + b • (x₂ - c) := by
  calc (a • x₁ + b • x₂) - c = (a • x₁ + b • x₂) - (a + b) • c := by rw [hab, one_smul]
    _ = a • (x₁ - c) + b • (x₂ - c) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma convex_image_sub_const {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) (c : E) : Convex ℝ ((· - c) '' C) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
  exact ⟨a • y₁ + b • y₂, hC hy₁ hy₂ ha hb hab, convex_sub_const hab y₁ y₂ c⟩

private lemma ne_top_and_toReal_le {z : EReal} {r : ℝ} (hle : z ≤ (r : EReal)) (hb : z ≠ ⊥) :
    z ≠ ⊤ ∧ z.toReal ≤ r := by
  have ht : z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
  exact ⟨ht, EReal.coe_le_coe_iff.1 ((EReal.coe_toReal ht hb).symm ▸ hle)⟩

private lemma convex_sub_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {p q p' : E} {ε δ : ℝ} (hp : p ∈ C) (hp' : p' ∈ C) (hε : 0 < ε)
    (hδ : 0 < δ) (hle : ε ≤ δ) (heq : p' - p = (-δ) • (q - p)) : p - ε • (q - p) ∈ C := by
  have hp'_val : p' = p - δ • (q - p) := by
    calc p' = p + (p' - p) := by abel
      _ = p - δ • (q - p) := by rw [heq, neg_smul]; abel
  have hcomb := hC hp hp' (sub_nonneg.2 ((div_le_one hδ).2 hle))
    (div_nonneg hε.le hδ.le) (sub_add_cancel 1 _)
  have hsimp : (1 - ε / δ) • p + (ε / δ) • p' = p - ε • (q - p) := by
    rw [hp'_val, smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hδ.ne']; abel
  rwa [hsimp] at hcomb

/-! ### Conical Hull and Strong Relative Interior -/

/-- The positive conical hull $\mathrm{cone}(S) = \{v \in E \mid \exists t > 0,\, v \in t \cdot S\}$
generated by a subset $S \subseteq E$. -/
def posConeGen {E : Type*} [SMul ℝ E] (S : Set E) : Set E :=
  {v | ∃ t : ℝ, 0 < t ∧ v ∈ t • S}

theorem posConeGen_def {E : Type*} [SMul ℝ E] (S : Set E) :
    posConeGen S = {v | ∃ t : ℝ, 0 < t ∧ v ∈ t • S} := rfl

@[simp, grind =]
theorem mem_posConeGen_iff {E : Type*} [SMul ℝ E] {S : Set E} {v : E} :
    v ∈ posConeGen S ↔ ∃ t : ℝ, 0 < t ∧ v ∈ t • S := Iff.rfl

/-- Every set is contained in its positive conical hull. -/
theorem subset_posConeGen {E : Type*} [MulAction ℝ E] (S : Set E) : S ⊆ posConeGen S :=
  fun v hv ↦ ⟨1, one_pos, v, hv, one_smul ℝ v⟩

/-- Zero belongs to `posConeGen S` whenever `0 ∈ S`. -/
theorem zero_mem_posConeGen_of_zero_mem {E : Type*} [Zero E] [SMulZeroClass ℝ E] {S : Set E}
    (h0 : (0 : E) ∈ S) : (0 : E) ∈ posConeGen S :=
  ⟨1, one_pos, 0, h0, smul_zero 1⟩

/-- Positive scalar multiples preserve membership in `posConeGen S`. -/
theorem smul_mem_posConeGen {E : Type*} [MulAction ℝ E] {S : Set E} {c : ℝ} (hc : 0 < c) {v : E}
    (hv : v ∈ posConeGen S) : c • v ∈ posConeGen S := by
  rcases hv with ⟨t, ht, s, hs, rfl⟩
  exact ⟨c * t, mul_pos hc ht, s, hs, by dsimp only; rw [mul_smul]⟩

/-- Monotonicity of `posConeGen` with respect to set inclusion. -/
theorem posConeGen_mono {E : Type*} [SMul ℝ E] {S T : Set E} (hST : S ⊆ T) :
    posConeGen S ⊆ posConeGen T := by
  rintro v ⟨t, ht, s, hs, rfl⟩; exact ⟨t, ht, s, hST hs, rfl⟩

/-- The positive conical hull of `S` is contained in the `ℝ`-linear span of `S`. -/
theorem posConeGen_subset_span {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E) :
    posConeGen S ⊆ (Submodule.span ℝ S : Set E) := by
  rintro v ⟨t, _, s, hs, rfl⟩; exact Submodule.smul_mem _ t (Submodule.subset_span hs)

/-- The positive conical hull of a convex set is convex. -/
theorem convex_posConeGen_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) : Convex ℝ (posConeGen S) := by
  rintro v₁ ⟨t₁, ht₁, s₁, hs₁, rfl⟩ v₂ ⟨t₂, ht₂, s₂, hs₂, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp only [zero_smul, one_smul, zero_add]
    exact ⟨t₂, ht₂, s₂, hs₂, rfl⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp only [one_smul, zero_smul, add_zero]
    exact ⟨t₁, ht₁, s₁, hs₁, rfl⟩
  set t : ℝ := a * t₁ + b * t₂
  have ht : 0 < t := add_pos (mul_pos ha_pos ht₁) (mul_pos hb_pos ht₂)
  refine ⟨t, ht, (a * t₁ / t) • s₁ + (b * t₂ / t) • s₂, hS hs₁ hs₂ (by positivity)
    (by positivity) (by rw [← add_div, div_self ht.ne']), ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne',
    mul_smul, mul_smul]

/-- Any submodule whose carrier equals `posConeGen S` must equal `Submodule.span ℝ S`. -/
theorem eq_span_of_coe_eq_posConeGen {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {V : Submodule ℝ E} (hV : (V : Set E) = posConeGen S) : V = Submodule.span ℝ S :=
  le_antisymm (SetLike.coe_subset_coe.1 (hV.trans_subset (posConeGen_subset_span S)))
    (Submodule.span_le.2 ((subset_posConeGen S).trans hV.symm.subset))

/-- For a convex set `S` containing `0`, `posConeGen S` coincides with `Submodule.span ℝ S` if and
only if `posConeGen S` is symmetric under negation. -/
theorem posConeGen_eq_span_iff_neg_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) :
    posConeGen S = (Submodule.span ℝ S : Set E) ↔ ∀ v ∈ posConeGen S, -v ∈ posConeGen S := by
  refine ⟨fun h v hv ↦ by rw [h] at hv ⊢; exact Submodule.neg_mem _ hv, fun hneg ↦ ?_⟩
  let W : Submodule ℝ E :=
    { carrier := posConeGen S
      zero_mem' := zero_mem_posConeGen_of_zero_mem h0
      add_mem' := fun {u w} hu hw ↦ by
        have hmid := convex_posConeGen_of_convex hS hu hw (a := 2⁻¹) (b := 2⁻¹)
          (by positivity) (by positivity) (by norm_num)
        simpa [smul_add, smul_smul] using smul_mem_posConeGen two_pos hmid
      smul_mem' := fun c {v} hv ↦ by
        rcases lt_trichotomy c 0 with hc | rfl | hc
        · rw [show c • v = (-c) • (-v) by rw [neg_smul_neg]]
          exact smul_mem_posConeGen (neg_pos.2 hc) (hneg v hv)
        · simp [zero_mem_posConeGen_of_zero_mem h0]
        · exact smul_mem_posConeGen hc hv }
  exact congrArg SetLike.coe (eq_span_of_coe_eq_posConeGen (V := W) rfl)

/-- For a convex set `S` containing `0`, `posConeGen S` is the carrier of a linear subspace if and
only if every `s ∈ S` admits a small negative scaling `-ε • s ∈ S` with `ε > 0`. -/
theorem exists_submodule_eq_posConeGen_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) :
    (∃ V : Submodule ℝ E, (V : Set E) = posConeGen S) ↔
      ∀ s ∈ S, ∃ ε : ℝ, 0 < ε ∧ (-ε) • s ∈ S := by
  constructor
  · rintro ⟨V, hV⟩ s hs
    have hsV : s ∈ V := SetLike.mem_coe.1 (hV.symm ▸ subset_posConeGen S hs)
    rcases (hV ▸ SetLike.mem_coe.2 (V.neg_mem hsV) : -s ∈ posConeGen S) with ⟨t, ht, s', hs', heq⟩
    dsimp only at heq
    exact ⟨t⁻¹, inv_pos.2 ht, by rwa [neg_smul, ← smul_neg, ← heq, inv_smul_smul₀ ht.ne']⟩
  · intro hsym
    refine ⟨Submodule.span ℝ S, ((posConeGen_eq_span_iff_neg_mem hS h0).2 ?_).symm⟩
    rintro v ⟨t, ht, s, hs, rfl⟩
    obtain ⟨ε, hε, hns⟩ := hsym s hs
    refine ⟨t / ε, div_pos ht hε, (-ε) • s, hns, ?_⟩
    dsimp only; rw [smul_smul, mul_neg, div_mul_cancel₀ _ hε.ne', neg_smul]

/-- The **strong relative interior** $\mathrm{sri}(C)$ of a subset $C \subseteq E$ of a real
topological vector space: the set of points $x \in C$ for which $\mathrm{cone}(C - x)$ is a
closed linear subspace of $E$. -/
def strongRelInterior {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) : Set E :=
  {x | x ∈ C ∧ ∃ V : Submodule ℝ E, IsClosed (V : Set E) ∧ (V : Set E) = posConeGen ((· - x) '' C)}

theorem strongRelInterior_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) :
    strongRelInterior C = {x | x ∈ C ∧ ∃ V : Submodule ℝ E,
      IsClosed (V : Set E) ∧ (V : Set E) = posConeGen ((· - x) '' C)} := rfl

@[simp, grind =]
theorem mem_strongRelInterior_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} {x : E} :
    x ∈ strongRelInterior C ↔ x ∈ C ∧ ∃ V : Submodule ℝ E,
      IsClosed (V : Set E) ∧ (V : Set E) = posConeGen ((· - x) '' C) := Iff.rfl

/-- The strong relative interior is contained in the set itself. -/
theorem strongRelInterior_subset {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) : strongRelInterior C ⊆ C := fun _ hx ↦ hx.1

@[simp]
theorem strongRelInterior_empty {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    strongRelInterior (∅ : Set E) = ∅ := by ext x; simp

@[simp]
theorem strongRelInterior_univ {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    strongRelInterior (Set.univ : Set E) = Set.univ := by
  ext x; simp only [mem_strongRelInterior_iff, mem_univ, true_and, iff_true]
  refine ⟨⊤, isClosed_univ, Subset.antisymm (fun v _ ↦ ?_) (subset_univ _)⟩
  exact ⟨1, one_pos, v, ⟨v + x, mem_univ _, add_sub_cancel_right v x⟩, one_smul ℝ v⟩

/-- In a real topological vector space, the topological interior of `C` is contained in
`strongRelInterior C` (with closed subspace `⊤`). -/
theorem interior_subset_strongRelInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (C : Set E) :
    interior C ⊆ strongRelInterior C := by
  intro x hx
  refine ⟨interior_subset hx, ⊤, isClosed_univ, Subset.antisymm (fun v _ ↦ ?_) (subset_univ _)⟩
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ C :=
    (by simpa using hcont.tendsto 0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x)).eventually
      (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht : 0 < δ / 2 := half_pos hδ
  have hmem : x + (δ / 2) • v ∈ C := hball (y := δ / 2) (by
    rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  exact ⟨(δ / 2)⁻¹, inv_pos.2 ht, (δ / 2) • v, ⟨x + (δ / 2) • v, hmem, add_sub_cancel_left _ _⟩,
    inv_smul_smul₀ ht.ne' v⟩

/-- Translation invariance of `strongRelInterior` under subtracting a singleton `{a}`. -/
theorem mem_strongRelInterior_sub_singleton_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {C : Set E} {x a : E} :
    x - a ∈ strongRelInterior (C - {a}) ↔ x ∈ strongRelInterior C := by
  have himg : (· - (x - a)) '' (C - {a}) = (· - x) '' C := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, hc, _, rfl, rfl⟩, rfl⟩; exact ⟨c, hc, by dsimp only; abel⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c - a, ⟨c, hc, a, rfl, rfl⟩, by dsimp only; abel⟩
  have hmem : x - a ∈ C - {a} ↔ x ∈ C :=
    ⟨fun ⟨c, hc, _, rfl, heq⟩ ↦ by rwa [sub_left_inj.1 heq.symm], fun hx ↦ ⟨x, hx, a, rfl, rfl⟩⟩
  rw [mem_strongRelInterior_iff, mem_strongRelInterior_iff, hmem, himg]

/-- Centering characterization: `0 ∈ strongRelInterior (C - {x}) ↔ x ∈ strongRelInterior C`. -/
theorem zero_mem_strongRelInterior_sub_singleton_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {C : Set E} {x : E} :
    (0 : E) ∈ strongRelInterior (C - {x}) ↔ x ∈ strongRelInterior C := by
  simpa only [sub_self] using mem_strongRelInterior_sub_singleton_iff (C := C) (x := x) (a := x)

/-- Symmetry of `strongRelInterior` under negation. -/
theorem mem_strongRelInterior_neg_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {C : Set E} {x : E} :
    -x ∈ strongRelInterior (-C) ↔ x ∈ strongRelInterior C := by
  have himg : (· - -x) '' (-C) = -((· - x) '' C) := by
    ext z; simp only [mem_image, Set.mem_neg]
    refine ⟨fun ⟨w, hw, heq⟩ ↦ ⟨-w, hw, by rw [← heq]; abel⟩,
      fun ⟨c, hc, heq⟩ ↦ ⟨-c, by rwa [neg_neg], ?_⟩⟩
    have hz : z = -(c - x) := by rw [heq, neg_neg]
    rw [hz]; abel
  have hcone (S : Set E) : posConeGen (-S) = -posConeGen S := by
    ext z; simp only [mem_posConeGen_iff, Set.mem_neg, mem_smul_set]
    exact ⟨fun ⟨t, ht, s, hs, heq⟩ ↦ ⟨t, ht, -s, hs, by rw [smul_neg, heq]⟩,
      fun ⟨t, ht, s, hs, heq⟩ ↦ ⟨t, ht, -s, by rwa [neg_neg], by rw [smul_neg, heq, neg_neg]⟩⟩
  have hsub (V : Submodule ℝ E) (S : Set E) :
      (V : Set E) = -posConeGen S ↔ (V : Set E) = posConeGen S := by
    have hv (v : E) : v ∈ (V : Set E) ↔ -v ∈ (V : Set E) :=
      SetLike.mem_coe.trans (V.neg_mem_iff.symm.trans SetLike.mem_coe.symm)
    constructor <;> intro h <;> ext v
    · rw [hv, h, Set.mem_neg, neg_neg]
    · rw [Set.mem_neg, ← h, ← hv]
  simp only [mem_strongRelInterior_iff, Set.mem_neg, neg_neg, himg, hcone, hsub]

/-- In a finite-dimensional real normed space, `intrinsicInterior ℝ C ⊆ strongRelInterior C` for
every set `C`. -/
theorem intrinsicInterior_subset_strongRelInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (C : Set E) :
    intrinsicInterior ℝ C ⊆ strongRelInterior C := by
  intro x hx
  have hxC : x ∈ C := intrinsicInterior_subset hx
  rcases mem_intrinsicInterior.1 hx with ⟨xA, hxA, rfl⟩
  let V : Submodule ℝ E := (affineSpan ℝ C).direction
  refine ⟨hxC, V, V.isClosed_of_finiteDimensional, Subset.antisymm (fun v hv ↦ ?_) ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hxA)
    have hden : 0 < 2 * (‖v‖ + 1) := by positivity
    set t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hε hden
    let zA : affineSpan ℝ C :=
      ⟨t • v + (xA : E), AffineSubspace.vadd_mem_of_mem_direction (V.smul_mem t hv) xA.property⟩
    have hz_dist : dist zA xA < ε := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(t • v + (xA : E)) - (xA : E)‖ < ε
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by dsimp [t]; ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).2 (by linarith [norm_nonneg v])) hε
        _ = ε := mul_one ε
    exact ⟨t⁻¹, inv_pos.2 ht, t • v, ⟨zA, hball hz_dist, add_sub_cancel_right _ _⟩,
      inv_smul_smul₀ ht.ne' v⟩
  · rintro w ⟨t, _, _, ⟨y, hy, rfl⟩, rfl⟩
    exact V.smul_mem t (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) xA.property)

/-- **Finite-dimensional coincidence of strong relative interior and relative interior**: for any
convex subset `C` of a finite-dimensional real normed space `E`,
`strongRelInterior C = intrinsicInterior ℝ C`. -/
theorem strongRelInterior_eq_intrinsicInterior_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) :
    strongRelInterior C = intrinsicInterior ℝ C := by
  refine Subset.antisymm (fun x hx ↦ ?_) (intrinsicInterior_subset_strongRelInterior C)
  rcases mem_strongRelInterior_iff.1 hx with ⟨hxC, V, _, hV⟩
  let S : Set E := (· - x) '' C
  have h0S : (0 : E) ∈ S := ⟨x, hxC, sub_self x⟩
  have hS_conv : Convex ℝ S := convex_image_sub_const hC x
  have haff_le : ∀ z ∈ affineSpan ℝ C, z - x ∈ V := by
    have hsub : C ⊆ (AffineSubspace.mk' x V : Set E) := fun y hy ↦
      SetLike.mem_coe.2 <| AffineSubspace.mem_mk'.2 <|
        SetLike.mem_coe.1 (hV.symm ▸ subset_posConeGen S ⟨y, hy, rfl⟩)
    exact fun z hz ↦ AffineSubspace.mem_mk'.1 (SetLike.mem_coe.1 ((affineSpan_le.2 hsub) hz))
  have hS_neg_pos : ∀ w ∈ V, ∃ δ : ℝ, 0 < δ ∧ δ • w ∈ S ∧ δ • (-w) ∈ S := fun w hw ↦ by
    rcases (hV ▸ SetLike.mem_coe.2 hw : w ∈ posConeGen S) with ⟨t₁, ht₁, s₁, hs₁, heq₁⟩
    rcases (hV ▸ SetLike.mem_coe.2 (V.neg_mem hw) : -w ∈ posConeGen S) with ⟨t₂, ht₂, s₂, hs₂, heq₂⟩
    dsimp only at heq₁ heq₂
    set δ : ℝ := min t₁⁻¹ t₂⁻¹
    have hδ : 0 < δ := lt_min (inv_pos.2 ht₁) (inv_pos.2 ht₂)
    have hscale {t : ℝ} {s u : E} (ht : 0 < t) (hs : s ∈ S) (heq : t • s = u)
        (hle : δ ≤ t⁻¹) : δ • u ∈ S := by
      have h1 : δ * t ≤ 1 := by
        simpa [inv_mul_cancel₀ ht.ne'] using mul_le_mul_of_nonneg_right hle ht.le
      have hcomb := hS_conv h0S hs (sub_nonneg.2 h1) (mul_nonneg hδ.le ht.le) (sub_add_cancel 1 _)
      simpa [← heq, smul_smul] using hcomb
    exact ⟨δ, hδ, hscale ht₁ hs₁ heq₁ (min_le_left _ _), hscale ht₂ hs₂ heq₂ (min_le_right _ _)⟩
  let b := Module.finBasis ℝ V
  choose δ hδ_pos hδ_pos_mem hδ_neg_mem using fun k : Fin (Module.finrank ℝ V) ↦
    hS_neg_pos (b k : E) (b k).property
  let φ : V → ℝ := fun u ↦ ∑ k : Fin (Module.finrank ℝ V), |b.coord k u| / δ k
  have hφ_cont : Continuous φ := continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_abs.comp (b.coord k).continuous_of_finiteDimensional).div_const (δ k)
  have hφ_mem : ∀ u : V, φ u < 1 → (u : E) ∈ S := fun u hu ↦ by
    let w : Fin (Module.finrank ℝ V + 1) → ℝ := Fin.cases (1 - φ u) (fun k ↦ |b.coord k u| / δ k)
    let z : Fin (Module.finrank ℝ V + 1) → E := Fin.cases 0 (fun k ↦
      if 0 ≤ b.coord k u then δ k • (b k : E) else δ k • -(b k : E))
    have hw_nn : ∀ j, 0 ≤ w j := Fin.cases (sub_nonneg.2 hu.le)
      (fun k ↦ div_nonneg (abs_nonneg _) (hδ_pos k).le)
    have hw_sum : ∑ j, w j = 1 := by
      rw [Fin.sum_univ_succ]; simp only [w, Fin.cases_zero, Fin.cases_succ]
      exact sub_add_cancel 1 (φ u)
    have hz_mem : ∀ j, z j ∈ S := Fin.cases h0S (fun k ↦ by
      simp only [z, Fin.cases_succ]; split_ifs; exacts [hδ_pos_mem k, hδ_neg_mem k])
    have hcomb : ∑ j, w j • z j ∈ S := hS_conv.sum_mem (fun j _ ↦ hw_nn j) hw_sum fun j _ ↦ hz_mem j
    have hsum_eq : ∑ j, w j • z j = (u : E) := by
      rw [Fin.sum_univ_succ]
      simp only [w, z, Fin.cases_zero, smul_zero, zero_add, Fin.cases_succ]
      have hterm : ∀ k : Fin (Module.finrank ℝ V), (|b.coord k u| / δ k) •
          (if 0 ≤ b.coord k u then δ k • (b k : E) else δ k • -(b k : E)) =
          (b.repr u k) • (b k : E) := fun k ↦ by
        change (|b.repr u k| / δ k) •
          (if 0 ≤ b.repr u k then δ k • (b k : E) else δ k • -(b k : E)) = _
        by_cases hk : 0 ≤ b.repr u k
        · rw [ite_eq_left_iff.2 fun h ↦ (h hk).elim, abs_of_nonneg hk, smul_smul,
            div_mul_cancel₀ _ (hδ_pos k).ne']
        · rw [ite_eq_right_iff.2 fun h ↦ (hk h).elim, abs_of_neg (lt_of_not_ge hk), smul_smul,
            div_mul_cancel₀ _ (hδ_pos k).ne', neg_smul_neg]
      simp_rw [hterm]
      exact (Submodule.coe_sum V _ _).symm.trans (congrArg Subtype.val (b.sum_repr u))
    rwa [hsum_eq] at hcomb
  obtain ⟨W, hW_open, hW_pre⟩ := isOpen_induced_iff.1 (isOpen_lt hφ_cont continuous_const)
  have h0W : (0 : E) ∈ W := by
    have h0U : (0 : V) ∈ {u : V | φ u < 1} := by simp [φ]
    rwa [← hW_pre] at h0U
  let xA : affineSpan ℝ C := ⟨x, subset_affineSpan ℝ C hxC⟩
  refine mem_intrinsicInterior.2 ⟨xA, mem_interior.2
    ⟨((fun z : E ↦ z - x) ∘ Subtype.val) ⁻¹' W, ?_,
      hW_open.preimage ((continuous_id.sub continuous_const).comp continuous_subtypeVal),
      by simpa [xA] using h0W⟩, rfl⟩
  intro zA hzA
  have hzu : (⟨(zA : E) - x, haff_le zA zA.property⟩ : V) ∈ {u : V | φ u < 1} := hW_pre ▸ hzA
  rcases hφ_mem _ hzu with ⟨y, hyC, hy_eq⟩
  change (zA : E) ∈ C
  rwa [sub_left_inj.1 hy_eq.symm]

/-! ### Robinson–Ursescu Closed-Convex Multifunction Theorem -/

private lemma geom_half_partial_add_pow (n : ℕ) :
    (∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1)) + (2⁻¹ : ℝ) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, pow_succ]; ring

/-- **Robinson–Ursescu theorem at the origin.** Let $X$ and $Y$ be real Banach spaces, let
$G \subseteq X \times Y$ be closed and convex with $(0, 0) \in G$, and suppose there is a closed
linear subspace $V \le Y$ such that $V = \mathrm{cone}(\mathrm{proj}_Y(G))$. Then there exists
$\rho > 0$ such that every $y \in V$ with $\|y\| \le \rho$ admits $x \in X$ satisfying
$\|x\| \le 1$ and $(x, y) \in G$. -/
theorem robinson_ursescu_at_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : Set (X × Y)} (hG_closed : IsClosed G) (hG_conv : Convex ℝ G)
    (hG_zero : ((0 : X), (0 : Y)) ∈ G)
    {V : Submodule ℝ Y} (hV_closed : IsClosed (V : Set Y))
    (hV_cone : (V : Set Y) = posConeGen (Prod.snd '' G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ (V : Set Y), ‖y‖ ≤ ρ → ∃ x : X, ‖x‖ ≤ 1 ∧ (x, y) ∈ G := by
  have _ : CompleteSpace V := completeSpace_coe_iff_isComplete.2 hV_closed.isComplete
  let S : Set V := {v : V | ∃ x : X, ‖x‖ ≤ 1 ∧ (x, (v : Y)) ∈ G}
  have hS_conv : Convex ℝ S := by
    rintro v₁ ⟨x₁, hx₁, hG₁⟩ v₂ ⟨x₂, hx₂, hG₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, (norm_add_le _ _).trans ?_, ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; nlinarith
    · simpa [Prod.smul_mk, Prod.mk_add_mk] using hG_conv hG₁ hG₂ ha hb hab
  have habsorb : ∀ v : V, ∃ n : ℕ, v ∈ (((n + 1 : ℕ) : ℝ) • S) := fun v ↦ by
    rcases (hV_cone ▸ SetLike.mem_coe.2 v.property : (v : Y) ∈ posConeGen (Prod.snd '' G)) with
      ⟨t, ht, _, ⟨⟨x₀, y₀⟩, hG₀, rfl⟩, hy₀⟩
    dsimp only at hy₀
    obtain ⟨n, hn⟩ := exists_nat_ge (max t (t * ‖x₀‖))
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have hmn : (n : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
    have htm : t ≤ m := (le_max_left _ _).trans (hn.trans hmn)
    have htxm : t * ‖x₀‖ ≤ m := (le_max_right _ _).trans (hn.trans hmn)
    set α : ℝ := t / m
    have hα_nn : 0 ≤ α := div_nonneg ht.le hm_pos.le
    have hcomb := hG_conv hG_zero hG₀ (sub_nonneg.2 ((div_le_one hm_pos).2 htm)) hα_nn
      (sub_add_cancel 1 α)
    have hcomb' : (α • x₀, α • y₀) ∈ G := by simpa [Prod.smul_mk] using hcomb
    have hαy : α • y₀ = ((m⁻¹ • v : V) : Y) := by
      change (t / m) • y₀ = m⁻¹ • (v : Y); rw [div_eq_inv_mul, mul_smul, hy₀]
    refine ⟨n, m⁻¹ • v, ⟨α • x₀, ?_, hαy ▸ hcomb'⟩, smul_inv_smul₀ hm_pos.ne' v⟩
    rw [norm_smul, Real.norm_of_nonneg hα_nn]
    dsimp only [α]; rw [div_mul_eq_mul_div, div_le_one hm_pos]; exact htxm
  have hcover : (⋃ n : ℕ, closure ((((n + 1 : ℕ) : ℝ) • S))) = Set.univ :=
    eq_univ_of_forall fun v ↦ let ⟨n, hn⟩ := habsorb v; mem_iUnion.2 ⟨n, subset_closure hn⟩
  obtain ⟨N, v_int, hv_int⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
  let h_hom : V ≃ₜ V := Homeomorph.smulOfNeZero (((N + 1 : ℕ) : ℝ)) (by positivity)
  obtain ⟨v₀, hv₀⟩ : (interior (closure S)).Nonempty := by
    have himgS : (((N + 1 : ℕ) : ℝ) • S) = h_hom '' S := by ext w; simp [h_hom, mem_smul_set]
    rw [himgS, ← h_hom.image_closure, ← h_hom.image_interior] at hv_int
    rcases hv_int with ⟨v₀, hv₀, -⟩; exact ⟨v₀, hv₀⟩
  obtain ⟨ε, hε, hball_v₀⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv₀)
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcball_v₀ : Metric.closedBall v₀ (2 * δ) ⊆ closure S := fun w hw ↦
    hball_v₀ (lt_of_le_of_lt (Metric.mem_closedBall.1 hw) (by dsimp [δ]; linarith))
  obtain ⟨n₀, s₀, hs₀, hs₀_eq⟩ := habsorb (-v₀)
  dsimp only at hs₀_eq
  set M : ℝ := ((n₀ + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hm1_pos : 0 < M + 1 := by positivity
  have hneg_mem : -(M⁻¹ • v₀) ∈ closure S := by
    have : -(M⁻¹ • v₀) = s₀ := by rw [← smul_neg, ← hs₀_eq, inv_smul_smul₀ hM_pos.ne']
    exact this ▸ subset_closure hs₀
  set r : ℝ := δ / (M + 1)
  have hr : 0 < r := div_pos hδ hm1_pos
  have hcball_zero : Metric.closedBall (0 : V) (2 * r) ⊆ closure S := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ 2 * r := by simpa using Metric.mem_closedBall.1 hz
    have hw_mem : v₀ + (M + 1) • z ∈ closure S := hcball_v₀ <| Metric.mem_closedBall.2 <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hm1_pos.le]
      calc (M + 1) * ‖z‖ ≤ (M + 1) * (2 * (δ / (M + 1))) :=
            mul_le_mul_of_nonneg_left hz_norm hm1_pos.le
        _ = 2 * δ := by field_simp [hm1_pos.ne']
    have hcomb := hS_conv.closure (a := M / (M + 1)) (b := 1 / (M + 1)) hneg_mem hw_mem
      (div_nonneg hM_pos.le hm1_pos.le) (div_nonneg zero_le_one hm1_pos.le)
      (by rw [← add_div, div_self hm1_pos.ne'])
    have hc1 : M / (M + 1) * M⁻¹ = 1 / (M + 1) := by field_simp [hM_pos.ne', hm1_pos.ne']
    have hsimp : (M / (M + 1)) • -(M⁻¹ • v₀) + (1 / (M + 1)) • (v₀ + (M + 1) • z) = z := by
      rw [smul_neg, smul_smul, hc1, smul_add, smul_smul, one_div_mul_cancel hm1_pos.ne', one_smul]
      abel
    rwa [hsimp] at hcomb
  have hstep_exists : ∀ w : {w : V // ‖w‖ ≤ 2 * r},
      ∃ (s : V) (u : X), ‖u‖ ≤ 1 ∧ (u, (s : Y)) ∈ G ∧ ‖(w : V) - s‖ ≤ r := fun w ↦ by
    obtain ⟨s, ⟨u, hu_norm, huG⟩, hdist⟩ :=
      Metric.mem_closure_iff.1 (hcball_zero (by simpa using w.property)) r hr
    exact ⟨s, u, hu_norm, huG, dist_eq_norm (w : V) s ▸ hdist.le⟩
  choose sStep hStep using hstep_exists
  choose uStep hu_norm hu_G hw_rem using hStep
  refine ⟨r, hr, fun y hyV hy_norm ↦ ?_⟩
  let nextW : {w : V // ‖w‖ ≤ 2 * r} → {w : V // ‖w‖ ≤ 2 * r} := fun w ↦
    ⟨(2 : ℝ) • ((w : V) - sStep w), by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hw_rem w) zero_le_two⟩
  let w0 : {w : V // ‖w‖ ≤ 2 * r} := ⟨(2 : ℝ) • ⟨y, hyV⟩, by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left hy_norm zero_le_two⟩
  let wSeq : ℕ → {w : V // ‖w‖ ≤ 2 * r} := fun k ↦ nextW^[k] w0
  have hwSeq_succ (k : ℕ) : (wSeq (k + 1) : V) = (2 : ℝ) • ((wSeq k : V) - sStep (wSeq k)) := by
    simp only [wSeq, Function.iterate_succ_apply']; rfl
  let s : ℕ → V := fun k ↦ sStep (wSeq k)
  let u : ℕ → X := fun k ↦ uStep (wSeq k)
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1) • (s k : Y) =
      y - (2⁻¹ : ℝ) ^ (n + 1) • ((wSeq n : V) : Y) := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, wSeq,
        Function.iterate_zero_apply, w0, Submodule.coe_smul_of_tower]
      change (0 : Y) = y - (2⁻¹ : ℝ) • ((2 : ℝ) • y)
      rw [inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hwSeq_succ n]; push_cast
      rw [pow_succ (2⁻¹ : ℝ) (n + 1), mul_smul, inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        smul_sub]
      dsimp only [s]; abel
  have hgeom_sum : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) := by
    simpa [pow_succ, mul_comm] using summable_geometric_two.mul_left (2⁻¹ : ℝ)
  have hu_summable : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) • u k) :=
    Summable.of_norm_bounded hgeom_sum fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hu_norm (wSeq k))
  set x : X := ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) • u k
  have hx_tendsto : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1) • u k)
      atTop (𝓝 x) := hu_summable.hasSum.tendsto_sum_nat
  have hx_norm : ‖x‖ ≤ 1 :=
    (isClosed_Iic (a := (1 : ℝ))).mem_of_tendsto hx_tendsto.norm <|
      Filter.Eventually.of_forall fun n ↦ by
        change ‖∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1) • u k‖ ≤ 1
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)) fun k _ ↦ ?_).trans ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hu_norm (wSeq k))
        · linarith [geom_half_partial_add_pow n, pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]
  let pSeq : ℕ → X × Y := fun n ↦
    (∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1) • u k,
      ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1) • (s k : Y))
  have hp_mem : ∀ n : ℕ, pSeq n ∈ G := fun n ↦ by
    let wt : ℕ → ℝ := fun k ↦ if k < n then (2⁻¹ : ℝ) ^ (k + 1) else (2⁻¹ : ℝ) ^ n
    let pt : ℕ → X × Y := fun k ↦ if k < n then (u k, (s k : Y)) else 0
    have hwt_lt {k : ℕ} (hk : k < n) : wt k = (2⁻¹ : ℝ) ^ (k + 1) :=
      ite_eq_left_iff.2 fun h ↦ (h hk).elim
    have hpt_lt {k : ℕ} (hk : k < n) : pt k = (u k, (s k : Y)) :=
      ite_eq_left_iff.2 fun h ↦ (h hk).elim
    have hwt_n : wt n = (2⁻¹ : ℝ) ^ n := ite_eq_right_iff.2 fun h ↦ (lt_irrefl n h).elim
    have hpt_n : pt n = 0 := ite_eq_right_iff.2 fun h ↦ (lt_irrefl n h).elim
    have hwt_sum : ∑ k ∈ Finset.range (n + 1), wt k = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ hwt_lt (Finset.mem_range.1 hk),
        hwt_n]
      exact geom_half_partial_add_pow n
    have hcomb := hG_conv.sum_mem (w := wt) (z := pt)
      (fun k _ ↦ by dsimp only [wt]; split_ifs <;> positivity) hwt_sum
      (fun k _ ↦ by dsimp only [pt]; split_ifs; exacts [hu_G (wSeq k), hG_zero])
    have hcomb_eq : ∑ k ∈ Finset.range (n + 1), wt k • pt k = pSeq n := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ by
        rw [hwt_lt (Finset.mem_range.1 hk), hpt_lt (Finset.mem_range.1 hk)],
        hpt_n, smul_zero, add_zero]
      exact Prod.ext (map_sum (LinearMap.fst ℝ X Y) _ _) (map_sum (LinearMap.snd ℝ X Y) _ _)
    rwa [hcomb_eq] at hcomb
  have hy_tendsto : Tendsto (fun n : ℕ ↦ (pSeq n).2) atTop (𝓝 y) := by
    have hrem_zero : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) • ((wSeq n : V) : Y)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ r * (2⁻¹ : ℝ) ^ n) (fun n ↦ ?_) ?_
      · rw [norm_smul, Submodule.norm_coe, Real.norm_of_nonneg (by positivity), pow_succ]
        nlinarith [(wSeq n).property, pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul r
    have hsub_lim := tendsto_const_nhds (x := y).sub hrem_zero
    rw [sub_zero] at hsub_lim
    exact hsub_lim.congr fun n ↦ (htel n).symm
  exact ⟨x, hx_norm, hG_closed.mem_of_tendsto (hx_tendsto.prodMk_nhds hy_tendsto)
    (Filter.Eventually.of_forall hp_mem)⟩

/-! ### Attouch–Brezis Duality and Subdifferential Calculus (Banach and Hilbert Spaces) -/

private lemma isClosed_realEpigraph {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hf : LowerSemicontinuous f) : IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hxt
  have hlt : (t : EReal) < f x := not_le.1 hxt
  obtain ⟨s, hts, hsf⟩ : ∃ s : ℝ, t < s ∧ (s : EReal) < f x := by
    induction hx : f x with
    | bot => rw [hx] at hlt; exact (not_lt_bot hlt).elim
    | top => exact ⟨t + 1, lt_add_one t, EReal.coe_lt_top _⟩
    | coe c =>
      rw [hx, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(t + c) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  refine Filter.mem_of_superset (((hf.isOpen_preimage s).prod isOpen_Iio).mem_nhds ⟨hsf, hts⟩) ?_
  rintro ⟨z, r⟩ ⟨hz, hr⟩ hle
  exact (hle.trans_lt ((EReal.coe_lt_coe_iff.2 hr).trans hz)).false

/-- **Attouch–Brezis Fenchel–Rockafellar strong duality in Banach spaces.** Let $X$ and $Y$ be real
Banach spaces, $f \in \Gamma_0(X)$, $g \in \Gamma_0(Y)$, $L : X \to_L Y$ be a continuous linear
operator, and $r \in Y$. Assume the Attouch–Brezis qualification
$r \in \mathrm{sri}(L(\mathrm{dom}\,f) - \mathrm{dom}\,g)$ holds and the primal value
$\mu = \inf_{x \in X} (f(x) + g(L x - r))$ satisfies $\mu \neq -\infty$. Then $\mu$ is finite and
attained with zero duality gap by some $v^* \in Y^*$. -/
theorem attouch_brezis_duality_banach {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal} (hf : InGamma0 f) (hg : InGamma0 g)
    (L : X →L[ℝ] Y) (r : Y)
    (hqual : r ∈ strongRelInterior {w : Y | ∃ x : X, f x ≠ ⊤ ∧ ∃ y : Y, g y ≠ ⊤ ∧ w = L x - y})
    (hμ_bot : (⨅ x : X, (f x + g (L x - r))) ≠ ⊥) :
    ∃ vStar : StrongDual ℝ Y,
      (-fenchelConjugate (topDualPairing ℝ X).flip f (-vStar.comp L) -
        fenchelConjugate (topDualPairing ℝ Y).flip g vStar - (vStar r : EReal)) =
        ⨅ x : X, (f x + g (L x - r)) := by
  let D : Set Y := {w : Y | ∃ x : X, f x ≠ ⊤ ∧ ∃ y : Y, g y ≠ ⊤ ∧ w = L x - y}
  rcases mem_strongRelInterior_iff.1 hqual with ⟨⟨x₀, hfx₀, y₀, hgy₀, hr_eq⟩, V, hV_closed, hV_cone⟩
  have hgLx₀ : g (L x₀ - r) ≠ ⊤ := (show L x₀ - r = y₀ by rw [hr_eq]; abel) ▸ hgy₀
  set μE : EReal := ⨅ x : X, (f x + g (L x - r))
  have hμ_top : μE ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hfx₀ hgLx₀) (iInf_le (fun x ↦ f x + g (L x - r)) x₀)
  set μ : ℝ := μE.toReal
  have hμ_coe : (μ : EReal) = μE := EReal.coe_toReal hμ_top hμ_bot
  set α₀ : ℝ := (f x₀).toReal
  set β₀ : ℝ := (g (L x₀ - r)).toReal
  let G_ru : Set ((X × ℝ × ℝ) × Y) := {p |
    f (x₀ + p.1.1) ≤ ((α₀ + p.1.2.1 : ℝ) : EReal) ∧
      g (L (x₀ + p.1.1) - r - p.2) ≤ ((β₀ + p.1.2.2 : ℝ) : EReal)}
  have hG_closed : IsClosed G_ru := by
    have hc₁ : Continuous (fun p : (X × ℝ × ℝ) × Y ↦ (x₀ + p.1.1, α₀ + p.1.2.1)) :=
      (continuous_const.add (continuous_fst.comp continuous_fst)).prodMk
        (continuous_const.add (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    have hc₂ : Continuous (fun p : (X × ℝ × ℝ) × Y ↦
        (L (x₀ + p.1.1) - r - p.2, β₀ + p.1.2.2)) :=
      (((L.continuous.comp (continuous_const.add (continuous_fst.comp continuous_fst))).sub
        continuous_const).sub continuous_snd).prodMk
        (continuous_const.add (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    exact ((isClosed_realEpigraph hf.lowerSemicontinuous).preimage hc₁).inter
      ((isClosed_realEpigraph hg.lowerSemicontinuous).preimage hc₂)
  have hG_conv : Convex ℝ G_ru := by
    rintro ⟨⟨dx₁, dα₁, dβ₁⟩, w₁⟩ ⟨hf₁, hg₁⟩ ⟨⟨dx₂, dα₂, dβ₂⟩, w₂⟩ ⟨hf₂, hg₂⟩ a b ha hb hab
    dsimp only at hf₁ hg₁ hf₂ hg₂
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hx_eq : a • (x₀ + dx₁) + b • (x₀ + dx₂) = x₀ + (a • dx₁ + b • dx₂) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    refine ⟨?_, ?_⟩
    · have hc := hf.convex_epigraph (x := (x₀ + dx₁, α₀ + dα₁)) (y := (x₀ + dx₂, α₀ + dα₂))
        hf₁ hf₂ ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
      rwa [hx_eq, show a * (α₀ + dα₁) + b * (α₀ + dα₂) = α₀ + (a * dα₁ + b * dα₂) by
        linear_combination α₀ * hab] at hc
    · have hc := hg.convex_epigraph (x := (L (x₀ + dx₁) - r - w₁, β₀ + dβ₁))
        (y := (L (x₀ + dx₂) - r - w₂, β₀ + dβ₂)) hg₁ hg₂ ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
      have h1 : a • (L (x₀ + dx₁) - r - w₁) + b • (L (x₀ + dx₂) - r - w₂) =
          L (x₀ + (a • dx₁ + b • dx₂)) - r - (a • w₁ + b • w₂) := by
        conv_rhs => rw [← hx_eq, map_add, map_smul, map_smul]
        rw [smul_sub, smul_sub, smul_sub, smul_sub]
        calc a • L (x₀ + dx₁) - a • r - a • w₁ + (b • L (x₀ + dx₂) - b • r - b • w₂)
            = a • L (x₀ + dx₁) + b • L (x₀ + dx₂) - (a + b) • r - (a • w₁ + b • w₂) := by
                rw [add_smul]; abel
          _ = a • L (x₀ + dx₁) + b • L (x₀ + dx₂) - r - (a • w₁ + b • w₂) := by rw [hab, one_smul]
      rwa [h1, show a * (β₀ + dβ₁) + b * (β₀ + dβ₂) = β₀ + (a * dβ₁ + b * dβ₂) by
        linear_combination β₀ * hab] at hc
  have hG_zero : (((0 : X × ℝ × ℝ), (0 : Y))) ∈ G_ru :=
    ⟨by simp [α₀, EReal.le_coe_toReal hfx₀], by simp [β₀, EReal.le_coe_toReal hgLx₀]⟩
  have hproj_eq : Prod.snd '' G_ru = (· - r) '' D := by
    ext w; refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨dx, dα, dβ⟩, w'⟩, ⟨hfx, hgw⟩, rfl⟩; dsimp only at hfx hgw ⊢
      exact ⟨r + w', ⟨x₀ + dx, (ne_top_and_toReal_le hfx (hf.ne_bot _)).1,
        L (x₀ + dx) - r - w', (ne_top_and_toReal_le hgw (hg.ne_bot _)).1, by abel⟩,
        add_sub_cancel_left r w'⟩
    · rintro ⟨_, ⟨x, hfx, y, hgy, rfl⟩, rfl⟩
      refine ⟨((x - x₀, (f x).toReal - α₀, (g y).toReal - β₀), L x - y - r),
        ⟨by simp [add_sub_cancel, EReal.le_coe_toReal hfx], ?_⟩, rfl⟩
      dsimp only
      have hy_eq : L (x₀ + (x - x₀)) - r - (L x - y - r) = y := by rw [add_sub_cancel]; abel
      rw [hy_eq, add_sub_cancel]; exact EReal.le_coe_toReal hgy
  obtain ⟨ρ, hρ, hru⟩ := robinson_ursescu_at_zero hG_closed hG_conv hG_zero hV_closed
    (hproj_eq ▸ hV_cone)
  let K : Set (V × ℝ) := {q : V × ℝ | ∃ x : X, f x ≠ ⊤ ∧ g (L x - r - (q.1 : Y)) ≠ ⊤ ∧
    (f x).toReal + (g (L x - r - (q.1 : Y))).toReal < q.2}
  have hK_conv : Convex ℝ K := by
    rintro ⟨v₁, t₁⟩ ⟨x₁, hfx₁, hgv₁, ht₁⟩ ⟨v₂, t₂⟩ ⟨x₂, hfx₂, hgv₂, ht₂⟩ a b ha hb hab
    dsimp only at hgv₁ ht₁ hgv₂ ht₂; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hlin : L (a • x₁ + b • x₂) - r - ((a • v₁ + b • v₂ : V) : Y) =
        a • (L x₁ - r - (v₁ : Y)) + b • (L x₂ - r - (v₂ : Y)) := by
      push_cast; rw [map_add, map_smul, map_smul, smul_sub, smul_sub, smul_sub, smul_sub]
      calc a • L x₁ + b • L x₂ - r - (a • (v₁ : Y) + b • (v₂ : Y))
          = a • L x₁ + b • L x₂ - (a + b) • r - (a • (v₁ : Y) + b • (v₂ : Y)) := by
              rw [hab, one_smul]
        _ = a • L x₁ - a • r - a • (v₁ : Y) + (b • L x₂ - b • r - b • (v₂ : Y)) := by
              rw [add_smul]; abel
    obtain ⟨hfx_top, hrf⟩ := ne_top_and_toReal_le
      (TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hfx₁ hfx₂ ha hb hab) (hf.ne_bot _)
    obtain ⟨hgx_top, hrg⟩ := ne_top_and_toReal_le
      (hlin ▸ TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hgv₁ hgv₂ ha hb hab)
      (hg.ne_bot _)
    refine ⟨a • x₁ + b • x₂, hfx_top, hgx_top, ?_⟩; dsimp only
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith
    · linarith [mul_lt_mul_of_pos_left ht₁ ha_pos, mul_le_mul_of_nonneg_left ht₂.le hb]
  have h0μ_notMem : ((0 : V), μ) ∉ K := by
    rintro ⟨x, hfx, hgx, hlt⟩
    simp only [Submodule.coe_zero, sub_zero] at hgx hlt
    have hsum_lt : f x + g (L x - r) < μE := by
      rw [← hμ_coe, ← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_toReal hgx (hg.ne_bot _),
        ← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hlt
    exact (iInf_le (fun z ↦ f z + g (L z - r)) x).not_gt hsum_lt
  set M_bd : ℝ := α₀ + β₀ + 2
  have hbox_sub : Metric.ball (0 : V) ρ ×ˢ Ioi M_bd ⊆ K := by
    rintro ⟨v, t⟩ ⟨hv_ball, ht_gt⟩
    have hv_norm : ‖(v : Y)‖ ≤ ρ := (by simpa using Metric.mem_ball.1 hv_ball : ‖v‖ < ρ).le
    obtain ⟨⟨dx, dα, dβ⟩, hp_norm, hfx, hgx⟩ := hru (v : Y) v.property hv_norm
    dsimp only at hfx hgx
    have hdα : dα ≤ 1 := (le_abs_self dα).trans <| by
      simpa [Prod.norm_def] using (le_max_left _ _).trans ((le_max_right _ _).trans hp_norm)
    have hdβ : dβ ≤ 1 := (le_abs_self dβ).trans <| by
      simpa [Prod.norm_def] using (le_max_right _ _).trans ((le_max_right _ _).trans hp_norm)
    obtain ⟨hfx_top, hrf⟩ := ne_top_and_toReal_le hfx (hf.ne_bot _)
    obtain ⟨hgx_top, hrg⟩ := ne_top_and_toReal_le hgx (hg.ne_bot _)
    rw [mem_Ioi] at ht_gt
    exact ⟨x₀ + dx, hfx_top, hgx_top, by dsimp [M_bd] at ht_gt; linarith⟩
  have hint_mem : ((0 : V), M_bd + 1) ∈ interior K :=
    mem_interior.2 ⟨Metric.ball (0 : V) ρ ×ˢ Ioi M_bd, hbox_sub,
      Metric.isOpen_ball.prod isOpen_Ioi, Metric.mem_ball_self hρ, lt_add_one M_bd⟩
  obtain ⟨Φ, hΦ_ne, hΦ_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hK_conv
    (fun h ↦ h0μ_notMem (interior_subset h)) ⟨_, hint_mem⟩
  set ℓ_V : StrongDual ℝ V := Φ.comp (ContinuousLinearMap.inl ℝ V ℝ)
  set γ : ℝ := Φ (0, 1)
  have hΦ_decomp (v : V) (t : ℝ) : Φ (v, t) = ℓ_V v + γ * t := by
    conv_lhs => rw [show ((v, t) : V × ℝ) = (v, 0) + t • ((0 : V), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have hγ_neg : γ < 0 := by
    have hγ_nonpos : γ ≤ 0 := by
      by_contra hγ_pos; push Not at hγ_pos
      set t_big : ℝ := max (α₀ + β₀ + 1) (μ + 1)
      have ht_mem : ((0 : V), t_big) ∈ K := ⟨x₀, hfx₀, by simpa using hgLx₀, by
        simp only [Submodule.coe_zero, sub_zero]
        exact (lt_add_one (α₀ + β₀)).trans_le (le_max_left _ _)⟩
      have hineq := hΦ_le ((0 : V), t_big) ht_mem
      rw [hΦ_decomp, hΦ_decomp, map_zero, zero_add, zero_add] at hineq
      nlinarith [(lt_add_one μ).trans_le (le_max_right (α₀ + β₀ + 1) (μ + 1))]
    rcases lt_or_eq_of_le hγ_nonpos with hlt | hγ0
    · exact hlt
    · exfalso
      have hℓ_ne : ℓ_V ≠ 0 := fun h0 ↦ hΦ_ne <| ContinuousLinearMap.ext fun q ↦ by
        rw [← Prod.eta q, hΦ_decomp, h0, hγ0]; simp
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, ℓ_V v₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact hℓ_ne (ContinuousLinearMap.ext hall)
      let u : V := if 0 < ℓ_V v₁ then v₁ else -v₁
      have hu_pos : 0 < ℓ_V u := by
        by_cases h : 0 < ℓ_V v₁
        · simp [u, h]
        · have hlt : ℓ_V v₁ < 0 := lt_of_le_of_ne (not_lt.1 h) hv₁; simp [u, h]; linarith
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.2 fun hu0 ↦ by simp [hu0] at hu_pos
      set c_scale : ℝ := ρ / (2 * ‖u‖)
      have hc_pos : 0 < c_scale := div_pos hρ (by positivity)
      have hcu_ball : c_scale • u ∈ Metric.ball (0 : V) ρ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hmul : c_scale * ‖u‖ = ρ / 2 := by dsimp only [c_scale]; field_simp [hu_norm_pos.ne']
        linarith
      have hineq := hΦ_le (c_scale • u, M_bd + 1) (hbox_sub ⟨hcu_ball, lt_add_one M_bd⟩)
      rw [hΦ_decomp, hΦ_decomp, hγ0, map_zero, map_smul, smul_eq_mul] at hineq
      nlinarith
  have hnegγ_pos : 0 < -γ := neg_pos.2 hγ_neg
  let ψ_V : StrongDual ℝ V := (-γ)⁻¹ • ℓ_V
  obtain ⟨ext_Y, hext_Y, -⟩ := exists_extension_norm_eq V ψ_V
  let vStar : StrongDual ℝ Y := -ext_Y
  have hvStar_ineq : ∀ x : X, f x ≠ ⊤ → ∀ y : Y, g y ≠ ⊤ →
      ((-vStar.comp L) x - (f x).toReal) + (vStar y - (g y).toReal) ≤ -μ - vStar r := by
    intro x hfx y hgy
    have hw_mem_V : L x - r - y ∈ (V : Set Y) :=
      hV_cone.symm ▸ subset_posConeGen _ ⟨L x - y, ⟨x, hfx, y, hgy, rfl⟩, by dsimp only; abel⟩
    let v : V := ⟨L x - r - y, hw_mem_V⟩
    have heps : ∀ ε > 0, μ + ext_Y (L x - r - y) ≤ (f x).toReal + (g y).toReal + ε := fun ε hε ↦ by
      have hvK : (v, (f x).toReal + (g y).toReal + ε) ∈ K := by
        have hgy_eq : L x - r - (v : Y) = y := by change L x - r - (L x - r - y) = y; abel
        exact ⟨x, hfx, hgy_eq ▸ hgy, by rw [hgy_eq]; linarith⟩
      have hsep := hΦ_le _ hvK
      rw [hΦ_decomp, hΦ_decomp, map_zero, zero_add] at hsep
      have hdiv := mul_le_mul_of_nonneg_left hsep (inv_nonneg.2 hnegγ_pos.le)
      have h1 : (-γ)⁻¹ * (ℓ_V v + γ * ((f x).toReal + (g y).toReal + ε)) =
          ψ_V v - ((f x).toReal + (g y).toReal + ε) := by
        simp only [ψ_V, smul_apply, smul_eq_mul]; field_simp [hγ_neg.ne]; ring
      have h2 : (-γ)⁻¹ * (γ * μ) = -μ := by field_simp [hγ_neg.ne]
      linarith [hext_Y v]
    have hlim := le_of_forall_pos_le_add heps
    simp only [vStar, neg_apply, ContinuousLinearMap.comp_apply, neg_neg, map_sub] at hlim ⊢
    linarith
  have hfy_le {y : Y} (hgy : g y ≠ ⊤) :
      fenchelConjugate (topDualPairing ℝ X).flip f (-vStar.comp L) ≤
        ((-μ - vStar r - (vStar y - (g y).toReal) : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le _ fun x ↦ ?_
    simp only [LinearMap.flip_apply, topDualPairing_apply]
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.sub_top]; exact bot_le
    · rw [← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hvStar_ineq x hfx y hgy]
  have hf_ne_bot : fenchelConjugate (topDualPairing ℝ X).flip f (-vStar.comp L) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot _ hfx₀ _
  obtain ⟨hf_ne_top, _⟩ := ne_top_and_toReal_le (hfy_le hgy₀) hf_ne_bot
  set cf : ℝ := (fenchelConjugate (topDualPairing ℝ X).flip f (-vStar.comp L)).toReal
  have hg_conj_le : fenchelConjugate (topDualPairing ℝ Y).flip g vStar ≤
      ((-μ - vStar r - cf : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le _ fun y ↦ ?_
    simp only [LinearMap.flip_apply, topDualPairing_apply]
    rcases eq_or_ne (g y) ⊤ with hgy | hgy
    · rw [hgy, EReal.sub_top]; exact bot_le
    · have hcf_le := (ne_top_and_toReal_le (hfy_le hgy) hf_ne_bot).2
      rw [← EReal.coe_toReal hgy (hg.ne_bot y), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hg_ne_bot : fenchelConjugate (topDualPairing ℝ Y).flip g vStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot _ hgy₀ _
  obtain ⟨hg_ne_top, hcg_le⟩ := ne_top_and_toReal_le hg_conj_le hg_ne_bot
  set cg : ℝ := (fenchelConjugate (topDualPairing ℝ Y).flip g vStar).toReal
  refine ⟨vStar, le_antisymm ?_ ?_⟩
  · refine le_iInf fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.top_add_of_ne_bot (hg.ne_bot _)]; exact le_top
    rcases eq_or_ne (g (L x - r)) ⊤ with hgx | hgx
    · rw [hgx, EReal.add_top_of_ne_bot (hf.ne_bot _)]; exact le_top
    have hfy1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (topDualPairing ℝ X).flip hfx
      hf_ne_top
    have hfy2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (topDualPairing ℝ Y).flip hgx
      hg_ne_top
    simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply,
      ContinuousLinearMap.comp_apply, map_sub] at hfy1 hfy2
    rw [← EReal.coe_toReal hf_ne_top hf_ne_bot, ← EReal.coe_toReal hg_ne_top hg_ne_bot,
      ← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_toReal hgx (hg.ne_bot _),
      ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp [cf, cg] at hfy1 hfy2 ⊢; linarith
  · rw [← hμ_coe, ← EReal.coe_toReal hf_ne_top hf_ne_bot, ← EReal.coe_toReal hg_ne_top hg_ne_bot,
      ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

private lemma fenchelConjugate_topDualPairing_toDual_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (y : H) :
    fenchelConjugate (topDualPairing ℝ H).flip f (InnerProductSpace.toDual ℝ H y) =
      fenchelConjugate (innerₗ H) f y := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp [LinearMap.flip_apply, topDualPairing_apply, InnerProductSpace.toDual_apply_apply,
    innerₗ_apply_apply, real_inner_comm]

private lemma toDual_comp_eq_adjoint_inner {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (L : H →L[ℝ] G) (v : G) :
    (InnerProductSpace.toDual ℝ G v).comp L = InnerProductSpace.toDual ℝ H (L.adjoint v) := by
  ext x; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

private lemma neg_sub_sub_coe_eq_neg_add {a b : EReal} (ha_bot : a ≠ ⊥) (hb_bot : b ≠ ⊥) (c : ℝ)
    {μ : EReal} (hμ_bot : μ ≠ ⊥) (heq : -a - b - (c : EReal) = μ) :
    -(a + b + (c : EReal)) = μ := by
  induction a with
  | bot => exact (ha_bot rfl).elim
  | top =>
    exfalso; apply hμ_bot; rw [← heq]
    induction b with
    | bot => exact (hb_bot rfl).elim
    | top => simp
    | coe _ => simp
  | coe ra =>
    induction b with
    | bot => exact (hb_bot rfl).elim
    | top => exfalso; apply hμ_bot; rw [← heq]; simp
    | coe rb =>
      rw [← heq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

/-- **Attouch–Brezis Fenchel–Rockafellar strong duality in Hilbert spaces.** Let $H$ and $G$ be
real Hilbert spaces, $f \in \Gamma_0(H)$, $g \in \Gamma_0(G)$, $L : H \to_L G$, and $r \in G$.
Whenever $r \in \mathrm{sri}(L(\mathrm{dom}\,f) - \mathrm{dom}\,g)$ and
$\inf_{x \in H} (f(x) + g(L x - r)) \neq -\infty$, there exists $\bar{v} \in G$ attaining strong
duality:
$-(f^\star(-L^* \bar{v}) + g^\star(\bar{v}) + \langle \bar{v}, r \rangle) =
\inf_{x \in H} (f(x) + g(L x - r))$. -/
theorem attouch_brezis_duality_hilbert {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} (hf : InGamma0 f) (hg : InGamma0 g)
    (L : H →L[ℝ] G) (r : G)
    (hqual : r ∈ strongRelInterior {w : G | ∃ x : H, f x ≠ ⊤ ∧ ∃ y : G, g y ≠ ⊤ ∧ w = L x - y})
    (hμ_bot : (⨅ x : H, (f x + g (L x - r))) ≠ ⊥) :
    ∃ v_bar : G,
      -(fenchelConjugate (innerₗ H) f (-L.adjoint v_bar) +
        fenchelConjugate (innerₗ G) g v_bar + (⟪v_bar, r⟫_ℝ : EReal)) =
        ⨅ x : H, (f x + g (L x - r)) := by
  obtain ⟨vStar, hvStar⟩ := attouch_brezis_duality_banach hf hg L r hqual hμ_bot
  let v_bar : G := (InnerProductSpace.toDual ℝ G).symm vStar
  have hv_eq : vStar = InnerProductSpace.toDual ℝ G v_bar :=
    ((InnerProductSpace.toDual ℝ G).apply_symm_apply vStar).symm
  rw [hv_eq, toDual_comp_eq_adjoint_inner L v_bar, ← map_neg,
    fenchelConjugate_topDualPairing_toDual_eq, fenchelConjugate_topDualPairing_toDual_eq,
    InnerProductSpace.toDual_apply_apply] at hvStar
  obtain ⟨x₀, hfx₀⟩ := hf.exists_ne_top
  obtain ⟨y₀, hgy₀⟩ := hg.exists_ne_top
  exact ⟨v_bar, neg_sub_sub_coe_eq_neg_add (TauCeti.fenchelConjugate_ne_bot (innerₗ H) hfx₀ _)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ G) hgy₀ _) ⟪v_bar, r⟫_ℝ hμ_bot hvStar⟩

/-- **Attouch–Brezis composite subdifferential sum/chain rule in Hilbert spaces.** Let $H$ and $G$
be real Hilbert spaces, $f \in \Gamma_0(H)$, $g \in \Gamma_0(G)$, $L : H \to_L G$, and $r \in G$.
If $r \in \mathrm{sri}(L(\mathrm{dom}\,f) - \mathrm{dom}\,g)$, then at every $x \in H$,
$\partial(u \mapsto f(u) + g(L u - r))(x) = \partial f(x) + L^*(\partial g(L x - r))$. -/
theorem attouch_brezis_subdifferential_add_comp_hilbert {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {f : H → EReal} {g : G → EReal} (hf : InGamma0 f) (hg : InGamma0 g)
    (L : H →L[ℝ] G) (r : G)
    (hqual : r ∈ strongRelInterior {w : G | ∃ z : H, f z ≠ ⊤ ∧ ∃ y : G, g y ≠ ⊤ ∧ w = L z - y})
    (x : H) :
    subdifferential (innerₗ H) (fun u ↦ f u + g (L u - r)) x =
      {w : H | ∃ u ∈ subdifferential (innerₗ H) f x,
        ∃ v ∈ subdifferential (innerₗ G) g (L x - r), w = u + L.adjoint v} := by
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · have hsum_top : f x + g (L x - r) ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (f := fun u ↦ f u + g (L u - r)) hw
    have hfx_top : f x ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.top_add_of_ne_bot (hg.ne_bot _))
    have hgx_top : g (L x - r) ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.add_top_of_ne_bot (hf.ne_bot x))
    let ft : H → EReal := fun z ↦ f z + ((⟪z, -w⟫_ℝ + 0 : ℝ) : EReal)
    have hft_gamma : InGamma0 ft := hf.add_affine (-w) 0
    have hft_dom : ∀ z : H, ft z ≠ ⊤ ↔ f z ≠ ⊤ := fun z ↦
      ⟨fun h ht ↦ h (by dsimp only [ft]; rw [ht, EReal.top_add_coe]),
        fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩
    have hqual_ft : r ∈ strongRelInterior
        {q : G | ∃ z : H, ft z ≠ ⊤ ∧ ∃ y : G, g y ≠ ⊤ ∧ q = L z - y} := by
      simpa only [hft_dom] using hqual
    have hmin : ∀ z : H, ft x + g (L x - r) ≤ ft z + g (L z - r) := fun z ↦ by
      rcases eq_or_ne (f z) ⊤ with hfz | hfz
      · have hftz : ft z = ⊤ := not_ne_iff.1 (mt (hft_dom z).1 (not_not.2 hfz))
        rw [hftz, EReal.top_add_of_ne_bot (hg.ne_bot _)]; exact le_top
      rcases eq_or_ne (g (L z - r)) ⊤ with hgz | hgz
      · rw [hgz, EReal.add_top_of_ne_bot (hft_gamma.ne_bot z)]; exact le_top
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H)
        (f := fun u ↦ f u + g (L u - r)) hw z
      rw [innerₗ_apply_apply, inner_sub_left] at hsub; dsimp only [ft]
      rw [← EReal.coe_toReal hfx_top (hf.ne_bot x), ← EReal.coe_toReal hgx_top (hg.ne_bot _),
        ← EReal.coe_toReal hfz (hf.ne_bot z), ← EReal.coe_toReal hgz (hg.ne_bot _)] at hsub ⊢
      simp only [inner_neg_right, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub ⊢
      linarith
    have hinf_eq : (⨅ z : H, (ft z + g (L z - r))) = ft x + g (L x - r) :=
      le_antisymm (iInf_le (fun z ↦ ft z + g (L z - r)) x) (le_iInf hmin)
    have hμ_bot : (⨅ z : H, (ft z + g (L z - r))) ≠ ⊥ := by
      rw [hinf_eq]; exact EReal.add_ne_bot_iff.2 ⟨hft_gamma.ne_bot x, hg.ne_bot _⟩
    obtain ⟨v_bar, hv_bar⟩ := attouch_brezis_duality_hilbert hft_gamma hg L r hqual_ft hμ_bot
    rw [hinf_eq] at hv_bar
    have hft_conj : fenchelConjugate (innerₗ H) ft (-L.adjoint v_bar) =
        fenchelConjugate (innerₗ H) f (w - L.adjoint v_bar) := by
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      refine iSup_congr fun z ↦ ?_
      simp only [ft, add_zero, innerₗ_apply_apply, inner_neg_right, inner_sub_right]
      induction hfz : f z with
      | bot => exact (hf.ne_bot z hfz).elim
      | top => simp
      | coe c => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
    rw [hft_conj] at hv_bar
    set u : H := w - L.adjoint v_bar
    have hu_bot : fenchelConjugate (innerₗ H) f u ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ H) hfx_top u
    have hv_bot : fenchelConjugate (innerₗ G) g v_bar ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ G) hgx_top v_bar
    have hu_top : fenchelConjugate (innerₗ H) f u ≠ ⊤ := fun ht ↦ hμ_bot <| by
      rw [hinf_eq, ← hv_bar, ht, EReal.top_add_of_ne_bot hv_bot, EReal.top_add_coe, EReal.neg_top]
    have hv_top : fenchelConjugate (innerₗ G) g v_bar ≠ ⊤ := fun ht ↦ hμ_bot <| by
      rw [hinf_eq, ← hv_bar, ht, EReal.add_top_of_ne_bot hu_bot, EReal.top_add_coe, EReal.neg_top]
    have hfy_f := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hfx_top hu_top
    have hfy_g := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ G) hgx_top hv_top
    rw [innerₗ_apply_apply] at hfy_f hfy_g
    have hgap_real : -((fenchelConjugate (innerₗ H) f u).toReal +
        (fenchelConjugate (innerₗ G) g v_bar).toReal + ⟪v_bar, r⟫_ℝ) =
        (f x).toReal - ⟪x, w⟫_ℝ + (g (L x - r)).toReal := by
      dsimp only [ft] at hv_bar
      rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_toReal hv_top hv_bot,
        ← EReal.coe_toReal hfx_top (hf.ne_bot x), ← EReal.coe_toReal hgx_top (hg.ne_bot _)]
        at hv_bar
      simp only [inner_neg_right, add_zero, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_eq_coe_iff] at hv_bar; linarith
    have hadj_rel : ⟪x, u⟫_ℝ + ⟪L x - r, v_bar⟫_ℝ = ⟪x, w⟫_ℝ - ⟪v_bar, r⟫_ℝ := by
      dsimp [u]; rw [inner_sub_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm r v_bar]; ring
    refine ⟨u, ?_, v_bar, ?_, by simp [u]⟩
    · rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
        ← EReal.coe_toReal hfx_top (hf.ne_bot x), ← EReal.coe_toReal hu_top hu_bot,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]; linarith
    · rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
        ← EReal.coe_toReal hgx_top (hg.ne_bot _), ← EReal.coe_toReal hv_top hv_bot,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]; linarith
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, hg.ne_bot _⟩,
      EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential _ hu)
        (TauCeti.ne_top_of_mem_subdifferential _ hv), fun x' ↦ ?_⟩
    have h₁ := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hu x'
    have h₂ := TauCeti.add_le_of_mem_subdifferential (innerₗ G) hv (L x' - r)
    have hlin : (L x' - r) - (L x - r) = L (x' - x) := by rw [map_sub]; abel
    rw [innerₗ_apply_apply, hlin, ← ContinuousLinearMap.adjoint_inner_right] at h₂
    rw [innerₗ_apply_apply] at h₁
    rw [innerₗ_apply_apply, inner_add_right, EReal.coe_add, add_add_add_comm]
    exact add_le_add h₁ h₂

/-! ### Finite-Sum Hilbert Product Corollary and Qualification Criteria -/

/-- The product domain-difference set
$\{(w_i)_{i \in \iota} \in \bigoplus_{i \in \iota}^{\ell^2} G_i \mid
\exists x \in \mathrm{dom}\,f,\, \forall i,\, w_i \in L_i x - \mathrm{dom}\,g_i\}$
governing Attouch–Brezis qualification for finite composite sums $f(x) + \sum_i g_i(L_i x - r_i)$.
-/
def compositeDomainDiff {ι H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (f : H → EReal) (g : ∀ i, G i → EReal) (L : ∀ i, H →L[ℝ] G i) : Set (PiLp 2 G) :=
  {w | ∃ x : H, f x ≠ ⊤ ∧ ∀ i, ∃ y : G i, g i y ≠ ⊤ ∧ w i = L i x - y}

theorem compositeDomainDiff_def {ι H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (f : H → EReal) (g : ∀ i, G i → EReal) (L : ∀ i, H →L[ℝ] G i) :
    compositeDomainDiff f g L =
      {w | ∃ x : H, f x ≠ ⊤ ∧ ∀ i, ∃ y : G i, g i y ≠ ⊤ ∧ w i = L i x - y} := rfl

@[simp, grind =]
theorem mem_compositeDomainDiff_iff {ι H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {f : H → EReal} {g : ∀ i, G i → EReal} {L : ∀ i, H →L[ℝ] G i} {w : PiLp 2 G} :
    w ∈ compositeDomainDiff f g L ↔
      ∃ x : H, f x ≠ ⊤ ∧ ∀ i, ∃ y : G i, g i y ≠ ⊤ ∧ w i = L i x - y := Iff.rfl

/-- Convexity of `compositeDomainDiff f g L` whenever `f` and every `g i` have convex real
epigraphs. -/
theorem convex_compositeDomainDiff {ι H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {f : H → EReal} {g : ∀ i, G i → EReal} (L : ∀ i, H →L[ℝ] G i)
    (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : ∀ i, Convex ℝ {p : G i × ℝ | g i p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (compositeDomainDiff f g L) := by
  rintro w₁ ⟨x₁, hx₁, hy₁⟩ w₂ ⟨x₂, hx₂, hy₂⟩ a b ha hb hab
  choose y₁ hgy₁ hw₁ using hy₁
  choose y₂ hgy₂ hw₂ using hy₂
  refine ⟨a • x₁ + b • x₂, TauCeti.convex_setOf_ne_top hf hx₁ hx₂ ha hb hab, fun i ↦
    ⟨a • y₁ i + b • y₂ i, TauCeti.convex_setOf_ne_top (hg i) (hgy₁ i) (hgy₂ i) ha hb hab, ?_⟩⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, hw₁ i, hw₂ i, map_add, map_smul, smul_sub]; abel

private lemma sum_ereal_coe {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, (a i : EReal)) = ((∑ i ∈ s, a i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, ← EReal.coe_add]

private lemma sum_ereal_ne_bot_univ {ι : Type*} [Fintype ι] {a : ι → EReal}
    (ha : ∀ i, a i ≠ ⊥) : (∑ i, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥) (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp)
    (fun i _ ↦ ha i)

private lemma sum_ereal_ne_top_iff_univ {ι : Type*} [Fintype ι] {a : ι → EReal}
    (hbot : ∀ i, a i ≠ ⊥) : (∑ i, a i) ≠ ⊤ ↔ ∀ i, a i ≠ ⊤ := by
  refine ⟨fun h i ht ↦ h ?_, fun h ↦
    Finset.sum_induction a (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp)
      (fun i _ ↦ h i)⟩
  classical
  rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i), ht]
  exact EReal.top_add_of_ne_bot <| Finset.sum_induction a (· ≠ ⊥)
    (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) (fun j _ ↦ hbot j)

private lemma inGamma0_piLp_sum {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) :
    InGamma0 (fun y : PiLp 2 G ↦ ∑ i, g i (y i)) := by
  choose y₀ hy₀ using fun i ↦ (hg i).exists_ne_top
  have hbot : ∀ y : PiLp 2 G, (∑ i, g i (y i)) ≠ ⊥ :=
    fun y ↦ sum_ereal_ne_bot_univ fun i ↦ (hg i).ne_bot (y i)
  have hlsc : LowerSemicontinuous (fun y : PiLp 2 G ↦ ∑ i, g i (y i)) := by
    classical
    suffices ∀ s : Finset ι, LowerSemicontinuous (fun y : PiLp 2 G ↦ ∑ i ∈ s, g i (y i)) ∧
        ∀ y : PiLp 2 G, (∑ i ∈ s, g i (y i)) ≠ ⊥ from (this Finset.univ).1
    intro s; induction s using Finset.induction with
    | empty => exact ⟨continuous_const.lowerSemicontinuous, fun _ ↦ by simp⟩
    | insert j t hj ih =>
      have hj_lsc : LowerSemicontinuous (fun y : PiLp 2 G ↦ g j (y j)) :=
        (hg j).lowerSemicontinuous.comp (PiLp.proj (𝕜 := ℝ) 2 G j).continuous
      refine ⟨by simpa only [Finset.sum_insert hj] using
        hj_lsc.add' ih.1 (fun y ↦ EReal.continuousAt_add (.inr (ih.2 y))
          (.inl ((hg j).ne_bot (y j)))), fun y ↦ ?_⟩
      rw [Finset.sum_insert hj]
      exact EReal.add_ne_bot_iff.2 ⟨(hg j).ne_bot (y j), ih.2 y⟩
  refine ⟨⟨hbot, WithLp.toLp 2 y₀,
    (sum_ereal_ne_top_iff_univ fun i ↦ (hg i).ne_bot (y₀ i)).2 hy₀⟩, hlsc, ?_⟩
  rintro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hfin {y : PiLp 2 G} {t : ℝ} (h : (∑ i, g i (y i)) ≤ (t : EReal)) :
      (∀ i, g i (y i) ≠ ⊤) ∧ ∑ i, (g i (y i)).toReal ≤ t := by
    have hf_i := (sum_ereal_ne_top_iff_univ fun i ↦ (hg i).ne_bot _).1
      (ne_top_of_le_ne_top (EReal.coe_ne_top t) h)
    have hcoe : (∑ i, g i (y i)) = ((∑ i, (g i (y i)).toReal : ℝ) : EReal) := by
      rw [← sum_ereal_coe]
      exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hf_i i) ((hg i).ne_bot _)).symm
    exact ⟨hf_i, EReal.coe_le_coe_iff.1 (hcoe ▸ h)⟩
  obtain ⟨hy₁_fin, hr₁⟩ := hfin h₁
  obtain ⟨hy₂_fin, hr₂⟩ := hfin h₂
  refine (Finset.sum_le_sum fun i _ ↦ TauCeti.le_coe_of_convex_epigraph (hg i).convex_epigraph
    (hy₁_fin i) (hy₂_fin i) ha hb hab).trans ?_
  rw [sum_ereal_coe, EReal.coe_le_coe_iff, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- **Attouch–Brezis subdifferential rule for finite composite sums in Hilbert spaces.** Let $H$
and $(G_i)_{i \in \iota}$ be real Hilbert spaces (`[Fintype ι]`), $f \in \Gamma_0(H)$,
$g_i \in \Gamma_0(G_i)$, $L_i : H \to_L G_i$, and $r \in \bigoplus_{i}^{\ell^2} G_i$. If
$r \in \mathrm{sri}(\mathrm{compositeDomainDiff}(f, g, L))$ and
$z \in \partial(x \mapsto f(x) + \sum_i g_i(L_i x - r_i))(\bar{x})$, then there exists
$v \in \bigoplus_{i}^{\ell^2} G_i$ such that $v_i \in \partial g_i(L_i \bar{x} - r_i)$ for all $i$
and $z - \sum_i L_i^* v_i \in \partial f(\bar{x})$. -/
theorem attouch_brezis_sum_comp_hilbert {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    [∀ i, CompleteSpace (G i)]
    {f : H → EReal} {g : ∀ i, G i → EReal} (hf : InGamma0 f) (hg : ∀ i, InGamma0 (g i))
    (L : ∀ i, H →L[ℝ] G i) (r : PiLp 2 G)
    (hqual : r ∈ strongRelInterior (compositeDomainDiff f g L)) {x_bar z : H}
    (hz : z ∈ subdifferential (innerₗ H) (fun x ↦ f x + ∑ i, g i (L i x - r i)) x_bar) :
    ∃ v : PiLp 2 G, (∀ i, v i ∈ subdifferential (innerₗ (G i)) (g i) (L i x_bar - r i)) ∧
      z - ∑ i, (L i).adjoint (v i) ∈ subdifferential (innerₗ H) f x_bar := by
  let G_prod : PiLp 2 G → EReal := fun y ↦ ∑ i, g i (y i)
  let L_prod : H →L[ℝ] PiLp 2 G :=
    (PiLp.continuousLinearEquiv 2 ℝ G).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi L)
  have hL_apply (x : H) (i : ι) : L_prod x i = L i x := rfl
  have hG_gamma : InGamma0 G_prod := inGamma0_piLp_sum hg
  have hdom_eq : {w : PiLp 2 G | ∃ x : H, f x ≠ ⊤ ∧
      ∃ y : PiLp 2 G, G_prod y ≠ ⊤ ∧ w = L_prod x - y} = compositeDomainDiff f g L := by
    ext w; constructor
    · rintro ⟨x, hfx, y, hGy, rfl⟩
      have hy := (sum_ereal_ne_top_iff_univ fun i ↦ (hg i).ne_bot (y i)).1 hGy
      exact ⟨x, hfx, fun i ↦ ⟨y i, hy i, rfl⟩⟩
    · rintro ⟨x, hfx, hy⟩
      choose y hgy hw using hy
      exact ⟨x, hfx, WithLp.toLp 2 y,
        (sum_ereal_ne_top_iff_univ fun i ↦ (hg i).ne_bot (y i)).2 hgy, by ext i; exact hw i⟩
  have hadj_prod (v : PiLp 2 G) : L_prod.adjoint v = ∑ i, (L i).adjoint (v i) := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (ContinuousLinearMap.adjoint_inner_right (L i) x (v i)).symm
  have hsub_eq := attouch_brezis_subdifferential_add_comp_hilbert hf hG_gamma L_prod r
    (hdom_eq.symm ▸ hqual) x_bar
  have hz' : z ∈ subdifferential (innerₗ H) (fun u ↦ f u + G_prod (L_prod u - r)) x_bar := hz
  rw [hsub_eq] at hz'; rcases hz' with ⟨u, hu, v, hv, rfl⟩
  have hy_top : ∀ i, g i (L i x_bar - r i) ≠ ⊤ :=
    (sum_ereal_ne_top_iff_univ fun i ↦ (hg i).ne_bot _).1
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ (PiLp 2 G)) hv)
  refine ⟨v, fun i₀ ↦ ?_, by rw [hadj_prod v, add_sub_cancel_right]; exact hu⟩
  classical
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨(hg i₀).ne_bot _, hy_top i₀, fun y' ↦ ?_⟩
  rcases eq_or_ne (g i₀ y') ⊤ with hy'_top | hy'_top
  · rw [hy'_top]; exact le_top
  let w' : PiLp 2 G := WithLp.toLp 2 (Function.update (fun i ↦ L i x_bar - r i) i₀ y')
  have hw'_i₀ : w' i₀ = y' := Function.update_self i₀ y' (fun i ↦ L i x_bar - r i)
  have hw'_ne {j : ι} (hj : j ≠ i₀) : w' j = L j x_bar - r j :=
    Function.update_of_ne hj y' (fun i ↦ L i x_bar - r i)
  have hw'_top : ∀ i, g i (w' i) ≠ ⊤ := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; rwa [hw'_i₀]
    · rw [hw'_ne hi]; exact hy_top i
  have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ (PiLp 2 G)) hv w'
  have hsum1 : G_prod (L_prod x_bar - r) =
      ((∑ i, (g i (L i x_bar - r i)).toReal : ℝ) : EReal) := by
    rw [← sum_ereal_coe]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hy_top i) ((hg i).ne_bot _)).symm
  have hsum2 : G_prod w' = ((∑ i, (g i (w' i)).toReal : ℝ) : EReal) := by
    rw [← sum_ereal_coe]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hw'_top i) ((hg i).ne_bot _)).symm
  have hinner_w' : innerₗ (PiLp 2 G) (w' - (L_prod x_bar - r)) v =
      ⟪y' - (L i₀ x_bar - r i₀), v i₀⟫_ℝ := by
    rw [innerₗ_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i₀]
    · simp [hw'_i₀, hL_apply]
    · intro j _ hj; simp [hw'_ne hj, hL_apply]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  rw [hsum1, hsum2, hinner_w', ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hineq
  conv_rhs at hineq => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (g i (w' i)).toReal =
      ∑ i ∈ Finset.univ.erase i₀, (g i (L i x_bar - r i)).toReal :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hw'_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, hw'_i₀] at hineq
  rw [innerₗ_apply_apply, ← EReal.coe_toReal (hy_top i₀) ((hg i₀).ne_bot _),
    ← EReal.coe_toReal hy'_top ((hg i₀).ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Fermat–Attouch–Brezis optimality condition for tilted finite composite sums.** Under
$r \in \mathrm{sri}(\mathrm{compositeDomainDiff}(f, g, L))$, any global minimizer $\bar{x} \in H$
of $x \mapsto f(x) + \sum_i g_i(L_i x - r_i) - \langle x, z \rangle$ admits dual multipliers
$v_i \in \partial g_i(L_i \bar{x} - r_i)$ with $z - \sum_i L_i^* v_i \in \partial f(\bar{x})$. -/
theorem attouch_brezis_sum_comp_hilbert_of_isMinOn {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    [∀ i, CompleteSpace (G i)]
    {f : H → EReal} {g : ∀ i, G i → EReal} (hf : InGamma0 f) (hg : ∀ i, InGamma0 (g i))
    (L : ∀ i, H →L[ℝ] G i) (r : PiLp 2 G)
    (hqual : r ∈ strongRelInterior (compositeDomainDiff f g L)) {x_bar z : H}
    (hmin : IsMinOn (fun x ↦ f x + (∑ i, g i (L i x - r i)) - (⟪x, z⟫_ℝ : EReal)) Set.univ
      x_bar) :
    ∃ v : PiLp 2 G, (∀ i, v i ∈ subdifferential (innerₗ (G i)) (g i) (L i x_bar - r i)) ∧
      z - ∑ i, (L i).adjoint (v i) ∈ subdifferential (innerₗ H) f x_bar := by
  apply attouch_brezis_sum_comp_hilbert hf hg L r hqual
  rcases strongRelInterior_subset _ hqual with ⟨x₀, hfx₀, hy₀⟩
  have hsum_x₀ : (∑ i, g i (L i x₀ - r i)) ≠ ⊤ :=
    (sum_ereal_ne_top_iff_univ fun i ↦ (hg i).ne_bot _).2 fun i ↦ by
      rcases hy₀ i with ⟨y, hgy, heq⟩; exact (show L i x₀ - r i = y by rw [heq]; abel) ▸ hgy
  have hobj_x₀ : f x₀ + (∑ i, g i (L i x₀ - r i)) - (⟪x₀, z⟫_ℝ : EReal) ≠ ⊤ := by
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top (EReal.add_ne_top hfx₀ hsum_x₀) (EReal.coe_ne_top _)
  have hbar_sub_top := ne_top_of_le_ne_top hobj_x₀ (isMinOn_iff.1 hmin x₀ (mem_univ x₀))
  have hbar_top : f x_bar + (∑ i, g i (L i x_bar - r i)) ≠ ⊤ := fun ht ↦ hbar_sub_top <| by
    rw [ht, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
  have hbar_bot : f x_bar + (∑ i, g i (L i x_bar - r i)) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x_bar, sum_ereal_ne_bot_univ fun i ↦ (hg i).ne_bot _⟩
  rw [TauCeti.mem_subdifferential_iff]; refine ⟨hbar_bot, hbar_top, fun x' ↦ ?_⟩
  have h'_bot : f x' + (∑ i, g i (L i x' - r i)) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x', sum_ereal_ne_bot_univ fun i ↦ (hg i).ne_bot _⟩
  rcases eq_or_ne (f x' + (∑ i, g i (L i x' - r i))) ⊤ with h'_top | h'_top
  · rw [h'_top]; exact le_top
  have hineq := isMinOn_iff.1 hmin x' (mem_univ x')
  rw [innerₗ_apply_apply, inner_sub_left]
  rw [← EReal.coe_toReal hbar_top hbar_bot, ← EReal.coe_toReal h'_top h'_bot] at hineq ⊢
  simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq ⊢; linarith

/-- **Full-domain qualification criterion**: whenever $f \in \Gamma_0(H)$ and every $g_i$ has full
effective domain ($g_i(y) \neq +\infty$ for all $i, y$), `compositeDomainDiff f g L = Set.univ` and
$r \in \mathrm{sri}(\mathrm{compositeDomainDiff}(f, g, L))$ holds unconditionally. -/
theorem mem_strongRelInterior_compositeDomainDiff_of_forall_ne_top {ι H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {G : ι → Type*} [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {f : H → EReal} {g : ∀ i, G i → EReal} (L : ∀ i, H →L[ℝ] G i)
    (hf : InGamma0 f) (hg_dom : ∀ i y, g i y ≠ ⊤) (r : PiLp 2 G) :
    compositeDomainDiff f g L = Set.univ ∧
      r ∈ strongRelInterior (compositeDomainDiff f g L) := by
  obtain ⟨x₀, hfx₀⟩ := hf.exists_ne_top
  have huniv : compositeDomainDiff f g L = Set.univ :=
    eq_univ_of_forall fun w ↦ ⟨x₀, hfx₀, fun i ↦ ⟨L i x₀ - w i, hg_dom i _, by abel⟩⟩
  exact ⟨huniv, by rw [huniv, strongRelInterior_univ]; exact mem_univ r⟩

/-- **Finite-dimensional relative-interior qualification criterion**: on finite-dimensional normed
spaces $H$ and $(G_i)_{i \in \iota}$ (`[Finite ι]`), if $f \in \Gamma_0(H)$,
$g_i \in \Gamma_0(G_i)$, and there exists $x_0 \in \mathrm{ri}(\mathrm{dom}\,f)$ with
$L_i x_0 - r_i \in \mathrm{ri}(\mathrm{dom}\,g_i)$ for all $i$, then
$r \in \mathrm{sri}(\mathrm{compositeDomainDiff}(f, g, L))$. -/
theorem mem_strongRelInterior_compositeDomainDiff_of_mem_intrinsicInterior {ι H : Type*}
    [Finite ι] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    [∀ i, FiniteDimensional ℝ (G i)]
    {f : H → EReal} {g : ∀ i, G i → EReal} (L : ∀ i, H →L[ℝ] G i)
    (hf : InGamma0 f) (hg : ∀ i, InGamma0 (g i)) (r : PiLp 2 G)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x : H | f x ≠ ⊤},
      ∀ i, L i x₀ - r i ∈ intrinsicInterior ℝ {y : G i | g i y ≠ ⊤}) :
    r ∈ strongRelInterior (compositeDomainDiff f g L) := by
  cases nonempty_fintype ι
  obtain ⟨x₀, hx₀_ri, hy₀_ri⟩ := hri
  have hx₀_sri : x₀ ∈ strongRelInterior {x : H | f x ≠ ⊤} :=
    intrinsicInterior_subset_strongRelInterior _ hx₀_ri
  have hy₀_sri : ∀ i, L i x₀ - r i ∈ strongRelInterior {y : G i | g i y ≠ ⊤} :=
    fun i ↦ intrinsicInterior_subset_strongRelInterior _ (hy₀_ri i)
  have hr_mem : r ∈ compositeDomainDiff f g L :=
    ⟨x₀, hx₀_sri.1, fun i ↦ ⟨L i x₀ - r i, (hy₀_sri i).1, by abel⟩⟩
  let D : Set (PiLp 2 G) := compositeDomainDiff f g L
  have hD_conv : Convex ℝ D :=
    convex_compositeDomainDiff L hf.convex_epigraph (fun i ↦ (hg i).convex_epigraph)
  have h0_Dr : (0 : PiLp 2 G) ∈ (· - r) '' D := ⟨r, hr_mem, sub_self r⟩
  have _ : FiniteDimensional ℝ (PiLp 2 G) :=
    LinearEquiv.finiteDimensional (PiLp.continuousLinearEquiv 2 ℝ G).symm.toLinearEquiv
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (PiLp 2 G), (V : Set (PiLp 2 G)) = posConeGen ((· - r) '' D) :=
    (exists_submodule_eq_posConeGen_iff (convex_image_sub_const hD_conv r) h0_Dr).2 <| by
      rintro _ ⟨w, ⟨x₁, hx₁, hy₁⟩, rfl⟩; choose y₁ hgy₁ hw₁ using hy₁
      rcases mem_strongRelInterior_iff.1 hx₀_sri with ⟨hfx₀, Vx, _, hVx⟩
      have h0x : (0 : H) ∈ (· - x₀) '' {x : H | f x ≠ ⊤} := ⟨x₀, hfx₀, sub_self x₀⟩
      obtain ⟨δx, hδx, x', hx', hx'_eq⟩ := (exists_submodule_eq_posConeGen_iff
        (convex_image_sub_const (TauCeti.convex_setOf_ne_top hf.convex_epigraph) x₀) h0x).1
        ⟨Vx, hVx⟩ (x₁ - x₀) ⟨x₁, hx₁, rfl⟩
      have hdy_sym : ∀ i, ∃ δy : ℝ, 0 < δy ∧
          (-δy) • (y₁ i - (L i x₀ - r i)) ∈ (· - (L i x₀ - r i)) '' {y : G i | g i y ≠ ⊤} :=
        fun i ↦ by
          rcases mem_strongRelInterior_iff.1 (hy₀_sri i) with ⟨hgy₀_i, Vy, _, hVy⟩
          have h0y : (0 : G i) ∈ (· - (L i x₀ - r i)) '' {y : G i | g i y ≠ ⊤} :=
            ⟨L i x₀ - r i, hgy₀_i, sub_self _⟩
          exact (exists_submodule_eq_posConeGen_iff
            (convex_image_sub_const (TauCeti.convex_setOf_ne_top (hg i).convex_epigraph) _) h0y).1
            ⟨Vy, hVy⟩ (y₁ i - (L i x₀ - r i)) ⟨y₁ i, hgy₁ i, rfl⟩
      choose δy hδy hδy_mem using hdy_sym
      set ε : ℝ := Finset.univ.fold min δx δy
      obtain ⟨hε_pos, hε_le_x⟩ : 0 < ε ∧ ε ≤ δx := by
        classical
        suffices ∀ s : Finset ι, 0 < s.fold min δx δy ∧ s.fold min δx δy ≤ δx from this Finset.univ
        intro s; induction s using Finset.induction with
        | empty => exact ⟨by simpa using hδx, by simp⟩
        | insert j t hj ih =>
          rw [Finset.fold_insert hj]
          exact ⟨lt_min (hδy j) ih.1, (min_le_right _ _).trans ih.2⟩
      have hε_le_y : ∀ i, ε ≤ δy i := fun i ↦ by
        classical
        dsimp [ε]
        rw [← Finset.insert_erase (Finset.mem_univ i),
          Finset.fold_insert (Finset.notMem_erase i _)]
        exact min_le_left _ _
      have hx_eps : x₀ - ε • (x₁ - x₀) ∈ {x : H | f x ≠ ⊤} :=
        convex_sub_smul_mem (TauCeti.convex_setOf_ne_top hf.convex_epigraph) hfx₀ hx' hε_pos hδx
          hε_le_x hx'_eq
      have hy_eps : ∀ i, (L i x₀ - r i) - ε • (y₁ i - (L i x₀ - r i)) ∈
          {y : G i | g i y ≠ ⊤} := fun i ↦ by
        rcases hδy_mem i with ⟨yi', hyi', hyi'_eq⟩
        exact convex_sub_smul_mem (TauCeti.convex_setOf_ne_top (hg i).convex_epigraph)
          (hy₀_sri i).1 hyi' hε_pos (hδy i) (hε_le_y i) hyi'_eq
      let w_eps : PiLp 2 G := WithLp.toLp 2 fun i ↦
        L i (x₀ - ε • (x₁ - x₀)) - ((L i x₀ - r i) - ε • (y₁ i - (L i x₀ - r i)))
      refine ⟨ε, hε_pos, w_eps, ⟨x₀ - ε • (x₁ - x₀), hx_eps, fun i ↦
        ⟨(L i x₀ - r i) - ε • (y₁ i - (L i x₀ - r i)), hy_eps i, rfl⟩⟩, ?_⟩
      ext i; dsimp only [w_eps]
      change (L i (x₀ - ε • (x₁ - x₀)) - ((L i x₀ - r i) - ε • (y₁ i - (L i x₀ - r i)))) - r i =
        (-ε) • (w i - r i)
      simp only [hw₁ i, map_sub, map_smul, neg_smul, smul_sub]; abel
  exact ⟨hr_mem, V, V.isClosed_of_finiteDimensional, hV⟩

/-! ### Non-Vacuity and Qualification-Sharpness Witnesses -/

/-- **Proper closed subspace witness in $\mathbb{R}^2$ with empty norm interior**: for the
horizontal line $K = \{x \in \mathbb{R}^2 \mid x_1 = 0\}$, $f = \delta_K + \frac{1}{2}\|\cdot\|^2$,
and $g_0 = \delta_K$, the domain-difference set has empty topological interior, yet
$0 \in \mathrm{sri}(\mathrm{compositeDomainDiff}(f, g, \mathrm{id}))$ and at $\bar{x} = (1, 0) \neq
0$ the subgradient $z = (1, 2) \in \partial(f + g_0)(\bar{x})$ decomposes via
`attouch_brezis_sum_comp_hilbert`. -/
theorem exists_hyperplane_strongRelInterior_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EReal)
      (L : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x_bar z : EuclideanSpace ℝ (Fin 2)),
      InGamma0 f ∧ (∀ i, InGamma0 (g i)) ∧ x_bar ≠ 0 ∧
      interior (compositeDomainDiff f g L) = ∅ ∧
      (0 : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) ∈
        strongRelInterior (compositeDomainDiff f g L) ∧
      z ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ f x + ∑ i, g i (L i x)) x_bar ∧
      ∃ v : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)),
        (∀ i, v i ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (g i) (L i x_bar)) ∧
        z - ∑ i, (L i).adjoint (v i) ∈
          subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f x_bar := by
  let H2 := EuclideanSpace ℝ (Fin 2)
  let proj1 : H2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  let K_sub : Submodule ℝ H2 := LinearMap.ker proj1.toLinearMap
  have hK_closed : IsClosed (K_sub : Set H2) := isClosed_eq proj1.continuous continuous_const
  have hK_gamma : InGamma0 (charIndicator (K_sub : Set H2)) :=
    inGamma0_charIndicator_iff.2 ⟨⟨0, K_sub.zero_mem⟩, hK_closed, K_sub.convex⟩
  let f : H2 → EReal := fun x ↦ charIndicator (K_sub : Set H2) x + halfNormSq x
  have hf_gamma : InGamma0 f := hK_gamma.add_halfNormSq
  let g : Fin 1 → H2 → EReal := fun _ ↦ charIndicator (K_sub : Set H2)
  let L : Fin 1 → H2 →L[ℝ] H2 := fun _ ↦ ContinuousLinearMap.id ℝ H2
  let V_prod : Submodule ℝ (PiLp 2 (fun _ : Fin 1 ↦ H2)) :=
    { carrier := {w | (w 0) 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by change a 0 1 + b 0 1 = 0; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by change c * (a 0 1) = 0; rw [ha, mul_zero] }
  have hD_eq : compositeDomainDiff f g L = (V_prod : Set _) := by
    ext w; refine ⟨?_, ?_⟩
    · rintro ⟨x, hfx, hy⟩; obtain ⟨y, hgy, hw⟩ := hy 0
      have hxK : x 1 = 0 := by
        by_contra hx; apply hfx; have hnot : x ∉ (K_sub : Set H2) := hx
        simp [f, charIndicator_of_notMem hnot]
      have hyK : y 1 = 0 := by
        by_contra hy0; apply hgy; have hnot : y ∉ (K_sub : Set H2) := hy0
        simp [g, charIndicator_of_notMem hnot]
      change (w 0) 1 = 0; rw [hw]; change x 1 - y 1 = 0; rw [hxK, hyK, sub_zero]
    · intro hw; have hw0 : w 0 ∈ K_sub := hw
      refine ⟨w 0, by simp [f, charIndicator_of_mem hw0, halfNormSq_ne_top],
        fun i ↦ ⟨0, by simp [g], ?_⟩⟩
      fin_cases i; simp [L]
  have hint_empty : interior (compositeDomainDiff f g L) = ∅ := by
    rw [hD_eq]; refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
    let e₂ : H2 := WithLp.toLp 2 ![0, ε / 2]
    let w' : PiLp 2 (fun _ : Fin 1 ↦ H2) := WithLp.toLp 2 (fun _ ↦ w 0 + e₂)
    have hw'_dist : dist w' w < ε := by
      have hsq : dist w' w ^ 2 = (ε / 2) ^ 2 := by
        rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_one]
        change dist (w 0 + e₂) (w 0) ^ 2 = (ε / 2) ^ 2
        rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [e₂, abs_of_pos hε]
      have hd_eq : dist w' w = ε / 2 := by nlinarith [dist_nonneg (x := w') (y := w), half_pos hε]
      linarith
    have hw'_mem : (w' 0) 1 = 0 := hball hw'_dist
    have hw0_mem : (w 0) 1 = 0 := interior_subset hw
    change (w 0) 1 + (ε / 2) = 0 at hw'_mem; linarith
  have h0_sri : (0 : PiLp 2 (fun _ : Fin 1 ↦ H2)) ∈
      strongRelInterior (compositeDomainDiff f g L) := by
    rw [hD_eq, mem_strongRelInterior_iff]
    refine ⟨V_prod.zero_mem, V_prod, V_prod.isClosed_of_finiteDimensional, ?_⟩
    have himg : (· - (0 : PiLp 2 (fun _ : Fin 1 ↦ H2))) '' (V_prod : Set _) = (V_prod : Set _) := by
      ext u; simp
    rw [himg]
    refine Subset.antisymm (subset_posConeGen _) fun u hu ↦ ?_
    rcases hu with ⟨t, _, s, hs, heq⟩; dsimp only at heq; rw [← heq]
    exact V_prod.smul_mem t hs
  let x_bar : H2 := WithLp.toLp 2 ![1, 0]
  let z : H2 := WithLp.toLp 2 ![1, 2]
  have hx_ne : x_bar ≠ 0 := fun h ↦ by
    have : x_bar 0 = 0 := by rw [h]; rfl
    norm_num [x_bar] at this
  have hx_K : x_bar ∈ K_sub := rfl
  have hz_sub : z ∈ subdifferential (innerₗ H2) (fun x ↦ f x + ∑ i, g i (L i x)) x_bar := by
    rw [TauCeti.mem_subdifferential_iff]
    have hval_bar : f x_bar + (∑ i, g i (L i x_bar)) = halfNormSq x_bar := by
      simp [f, g, L, charIndicator_of_mem hx_K]
    refine ⟨by rw [hval_bar]; exact halfNormSq_ne_bot x_bar,
      by rw [hval_bar]; exact halfNormSq_ne_top x_bar, fun x' ↦ ?_⟩
    by_cases hx' : x' ∈ K_sub
    · have hval' : f x' + (∑ i, g i (L i x')) = halfNormSq x' := by
        simp [f, g, L, charIndicator_of_mem hx']
      rw [hval_bar, hval', innerₗ_apply_apply]
      have hsub1 : (x' - x_bar) 1 = 0 := by
        have hx'1 : x' 1 = 0 := hx'; change x' 1 - x_bar 1 = 0; simp [x_bar, hx'1]
      have hinner_eq : ⟪x' - x_bar, z⟫_ℝ = ⟪x' - x_bar, x_bar⟫_ℝ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [x_bar, z, hsub1]
      rw [hinner_eq, ← innerₗ_apply_apply]
      have hq : x_bar ∈ subdifferential (innerₗ H2) halfNormSq x_bar := by
        rw [subdifferential_halfNormSq]; exact mem_singleton x_bar
      exact TauCeti.add_le_of_mem_subdifferential (innerₗ H2) hq x'
    · have hval_top : f x' + (∑ i, g i (L i x')) = ⊤ := by
        simp [f, g, L, charIndicator_of_notMem hx', EReal.top_add_of_ne_bot]
      rw [hval_top]; exact le_top
  obtain ⟨v, hv_g, hv_f⟩ := attouch_brezis_sum_comp_hilbert (f := f) (g := g) hf_gamma
    (fun _ ↦ hK_gamma) L 0 h0_sri (by simpa only [PiLp.zero_apply, sub_zero] using hz_sub)
  exact ⟨f, g, L, x_bar, z, hf_gamma, fun _ ↦ hK_gamma, hx_ne, hint_empty, h0_sri, hz_sub,
    v, fun i ↦ by simpa only [PiLp.zero_apply, sub_zero] using hv_g i, hv_f⟩

/-- **Sharpness of Attouch–Brezis qualification on $\mathbb{R}$**: for $f = \mathrm{negSqrtRay}
\in \Gamma_0(\mathbb{R})$ and $g = \mathrm{nonposIndicator} \in \Gamma_0(\mathbb{R})$,
$0 \in \mathrm{dom}\,f - \mathrm{dom}\,g = [0, +\infty)$, yet
$0 \notin \mathrm{sri}(\mathrm{dom}\,f - \mathrm{dom}\,g)$ and the Hilbert subdifferential sum
rule fails strictly at $0$. -/
theorem attouch_brezis_qualification_sharpness_real :
    InGamma0 TauCeti.negSqrtRay ∧ InGamma0 TauCeti.nonposIndicator ∧
    (0 : ℝ) ∈ {w : ℝ | ∃ x : ℝ, TauCeti.negSqrtRay x ≠ ⊤ ∧
      ∃ y : ℝ, TauCeti.nonposIndicator y ≠ ⊤ ∧ w = x - y} ∧
    (0 : ℝ) ∉ strongRelInterior {w : ℝ | ∃ x : ℝ, TauCeti.negSqrtRay x ≠ ⊤ ∧
      ∃ y : ℝ, TauCeti.nonposIndicator y ≠ ⊤ ∧ w = x - y} ∧
    {w : ℝ | ∃ u ∈ subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0,
      ∃ v ∈ subdifferential (innerₗ ℝ) TauCeti.nonposIndicator 0, w = u + v} = ∅ ∧
    subdifferential (innerₗ ℝ) (fun u : ℝ ↦ TauCeti.negSqrtRay u + TauCeti.nonposIndicator u) 0 =
      Set.univ := by
  have hf_gamma : InGamma0 TauCeti.negSqrtRay :=
    ⟨⟨TauCeti.isProper_negSqrtRay.ne_bot, TauCeti.isProper_negSqrtRay.exists_ne_top⟩,
      TauCeti.lowerSemicontinuous_negSqrtRay, TauCeti.convex_epigraph_negSqrtRay⟩
  have hg_gamma : InGamma0 TauCeti.nonposIndicator :=
    ⟨⟨TauCeti.isProper_nonposIndicator.ne_bot, TauCeti.isProper_nonposIndicator.exists_ne_top⟩,
      TauCeti.lowerSemicontinuous_nonposIndicator, TauCeti.convex_epigraph_nonposIndicator⟩
  have hD_eq : {w : ℝ | ∃ x : ℝ, TauCeti.negSqrtRay x ≠ ⊤ ∧
      ∃ y : ℝ, TauCeti.nonposIndicator y ≠ ⊤ ∧ w = x - y} = Ici (0 : ℝ) := by
    ext w; refine ⟨fun ⟨x, hx, y, hy, hw⟩ ↦ ?_, fun hw ↦
      ⟨w, by simp [TauCeti.negSqrtRay_of_nonneg (mem_Ici.1 hw)], 0, by simp, by ring⟩⟩
    have hx0 : 0 ≤ x := by by_contra h; exact hx (TauCeti.negSqrtRay_of_neg (not_le.1 h))
    have hy0 : y ≤ 0 := by by_contra h; exact hy (TauCeti.nonposIndicator_of_pos (not_le.1 h))
    exact mem_Ici.2 (by linarith)
  have h0_not_sri : (0 : ℝ) ∉ strongRelInterior (Ici (0 : ℝ)) := by
    rintro ⟨-, V, _, hV⟩
    have himg : (· - (0 : ℝ)) '' Ici (0 : ℝ) = Ici (0 : ℝ) := by ext z; simp
    rw [himg] at hV
    have h1 : (1 : ℝ) ∈ V :=
      SetLike.mem_coe.1 (hV.symm ▸ subset_posConeGen _ (mem_Ici.2 zero_le_one))
    rcases (hV ▸ SetLike.mem_coe.2 (V.neg_mem h1) : (-1 : ℝ) ∈ posConeGen (Ici (0 : ℝ))) with
      ⟨t, ht, s, hs, heq⟩
    simp only [smul_eq_mul] at heq; nlinarith [mem_Ici.1 hs]
  have hsub_f_empty : subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 = ∅ :=
    eq_empty_of_forall_notMem fun u hu ↦ by
      have hdual := TauCeti.mem_subdifferential_topDualPairing_toDual_iff.2 hu
      rwa [TauCeti.subdifferential_negSqrtRay_zero] at hdual
  have hsum_univ : subdifferential (innerₗ ℝ)
      (fun u : ℝ ↦ TauCeti.negSqrtRay u + TauCeti.nonposIndicator u) 0 = Set.univ := by
    ext w; simp only [mem_univ, iff_true, ← TauCeti.mem_subdifferential_topDualPairing_toDual_iff]
    change InnerProductSpace.toDual ℝ ℝ w ∈
      subdifferential (topDualPairing ℝ ℝ).flip (TauCeti.negSqrtRay + TauCeti.nonposIndicator) 0
    rw [TauCeti.subdifferential_negSqrtRay_add_nonposIndicator_zero]; exact mem_univ _
  refine ⟨hf_gamma, hg_gamma, hD_eq.symm ▸ mem_Ici.2 le_rfl, hD_eq.symm ▸ h0_not_sri, ?_,
    hsum_univ⟩
  rw [hsub_f_empty]; ext w; simp

end VariationalAnalysis
