/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.MetricRegularity.Subtransversality
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import Mathlib.Analysis.Convex.Cone.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Set-Valued Inclusion Cores, Closed Enlargements, Excess, and $C$-Concavity

This module develops foundational operators, semicontinuity predicates, and cone-concavity tools
for set-valued inclusion mappings $G(x) \subseteq C$:

1. **Upper preimage (core) of set-valued maps**: `SetValuedMap.core` ($G^{+1}(C)$), together with
   lattice and duality identities.
2. **Closed enlargements and one-sided Hausdorff excess**: `VariationalAnalysis.closedEnlargement`,
   cone subadditivity/homogeneity/absorption for `VariationalAnalysis.eExcess`
   (`eExcess_add_le_cone`, `eExcess_smul_cone`, `eExcess_add_cone_eq`), Minkowski excess
   subadditivity (`eExcess_add_le_add`), $C$-boundedness (`VariationalAnalysis.IsCBounded`), and
   Hausdorff $C$-upper semicontinuity (`VariationalAnalysis.IsHausdorffCUSCAt`,
   `VariationalAnalysis.IsHausdorffCUSC`).
3. **$C$-concavity and convexity of cores and excess**: `VariationalAnalysis.IsCConcaveOn`,
   `VariationalAnalysis.IsCConcave`, `VariationalAnalysis.IsCConcaveMap`, and convexity of
   solution-core slices, intersections, graphs, and excess epigraphs
   (`eExcess_convex_of_isCConcave`).
4. **Non-vacuity witnesses on $\mathbb{R}$**: concrete evaluations and positive/negative witnesses.

## Main declarations

- `SetValuedMap.core`, `SetValuedMap.core_def`, `SetValuedMap.mem_core_iff`,
  `SetValuedMap.core_univ`, `SetValuedMap.core_empty`, `SetValuedMap.core_mono`,
  `SetValuedMap.core_anti`, `SetValuedMap.core_inter`, `SetValuedMap.core_compl`.
- `VariationalAnalysis.closedEnlargement`, `VariationalAnalysis.closedEnlargement_triangle`,
  `VariationalAnalysis.closedEnlargement_add_closedBall`.
- `VariationalAnalysis.eExcess_triangle`, `VariationalAnalysis.eExcess_add_le_cone`,
  `VariationalAnalysis.eExcess_smul_cone`, `VariationalAnalysis.eExcess_add_cone_eq`,
  `VariationalAnalysis.eExcess_add_le_add`.
- `VariationalAnalysis.IsCBounded`, `VariationalAnalysis.eExcess_lt_top_of_isCBounded`,
  `VariationalAnalysis.IsHausdorffCUSCAt`, `VariationalAnalysis.IsHausdorffCUSC`.
- `VariationalAnalysis.IsCConcaveOn`, `VariationalAnalysis.IsCConcave`,
  `VariationalAnalysis.IsCConcaveMap`, `VariationalAnalysis.IsCConcaveMap.isCConcave_add_cone`,
  `VariationalAnalysis.IsCConcave.image_family`, `VariationalAnalysis.IsCConcave.convex_core_slice`,
  `VariationalAnalysis.IsCConcaveOn.convex_core_inter`,
  `VariationalAnalysis.IsCConcave.convex_graph_core`,
  `VariationalAnalysis.eExcess_convex_of_isCConcave`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal Pointwise Topology

namespace SetValuedMap

section Core

variable {X Y : Type*}

/-- The upper preimage (core) $G^{+1}(C) = \{x \in X \mid G(x) \subseteq C\}$ of `C : Set Y` under
a set-valued map `G : X → Set Y`. -/
def core (G : X → Set Y) (C : Set Y) : Set X := {x : X | G x ⊆ C}

lemma core_def (G : X → Set Y) (C : Set Y) : core G C = {x : X | G x ⊆ C} := by rfl

@[simp, grind =] lemma mem_core_iff {G : X → Set Y} {C : Set Y} {x : X} :
    x ∈ core G C ↔ G x ⊆ C := by rfl

@[simp] lemma core_univ (G : X → Set Y) : core G Set.univ = Set.univ := by ext x; simp

@[simp] lemma core_empty (G : X → Set Y) : core G ∅ = (dom G)ᶜ := by
  ext x; simp [Set.Nonempty, Set.eq_empty_iff_forall_notMem]

/-- Monotonicity of `SetValuedMap.core` with respect to target inclusion. -/
lemma core_mono {G : X → Set Y} {C₁ C₂ : Set Y} (hC : C₁ ⊆ C₂) : core G C₁ ⊆ core G C₂ :=
  fun _ hx ↦ (mem_core_iff.mp hx).trans hC

/-- Antitonicity of `SetValuedMap.core` with respect to pointwise map inclusion. -/
lemma core_anti {G₁ G₂ : X → Set Y} (hG : ∀ x, G₁ x ⊆ G₂ x) (C : Set Y) :
    core G₂ C ⊆ core G₁ C := fun x hx ↦ (hG x).trans (mem_core_iff.mp hx)

/-- `SetValuedMap.core` commutes with binary intersections. -/
lemma core_inter (G : X → Set Y) (C₁ C₂ : Set Y) :
    core G (C₁ ∩ C₂) = core G C₁ ∩ core G C₂ := by
  ext x; simp [Set.subset_inter_iff]

/-- Duality between upper preimage `core` and lower preimage `preimage`:
`G^{+1}(Cᶜ) = (G⁻¹(C))ᶜ`. -/
lemma core_compl (G : X → Set Y) (C : Set Y) : core G Cᶜ = (preimage G C)ᶜ := by
  ext x; simp [Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
    Set.not_nonempty_iff_eq_empty]

end Core

end SetValuedMap

namespace VariationalAnalysis

/-! ### Closed Enlargements and One-Sided Hausdorff Excess -/

section ClosedEnlargement

variable {Y : Type*}

section PseudoEMetric

variable [PseudoEMetricSpace Y]

/-- Closed `r`-enlargement of `S : Set Y`, defined as
`{y | 0 ≤ r ∧ Metric.infEDist y S ≤ ENNReal.ofReal r}`. For `r < 0` or `S = ∅` this evaluates
to `∅`; for `r = 0` it equals `closure S`; for `S = {z}` in a pseudometric space it equals
`Metric.closedBall z r`. -/
def closedEnlargement (S : Set Y) (r : ℝ) : Set Y :=
  {y : Y | 0 ≤ r ∧ infEDist y S ≤ ENNReal.ofReal r}

lemma closedEnlargement_def (S : Set Y) (r : ℝ) :
    closedEnlargement S r = {y : Y | 0 ≤ r ∧ infEDist y S ≤ ENNReal.ofReal r} := by rfl

@[simp, grind =] lemma mem_closedEnlargement_iff {S : Set Y} {r : ℝ} {y : Y} :
    y ∈ closedEnlargement S r ↔ 0 ≤ r ∧ infEDist y S ≤ ENNReal.ofReal r := by rfl

@[simp] lemma closedEnlargement_empty_left (r : ℝ) : closedEnlargement (∅ : Set Y) r = ∅ := by
  ext y; simp [ENNReal.ofReal_ne_top]

/-- For negative radius `r < 0`, `closedEnlargement S r` is empty. -/
lemma closedEnlargement_of_neg (S : Set Y) {r : ℝ} (hr : r < 0) :
    closedEnlargement S r = ∅ := by ext y; simp [hr.not_ge]

/-- For `0 ≤ r`, `closedEnlargement S r` coincides with `Metric.cthickening r S`. -/
lemma closedEnlargement_eq_cthickening_of_nonneg (S : Set Y) {r : ℝ} (hr : 0 ≤ r) :
    closedEnlargement S r = cthickening r S := by ext y; simp [hr, cthickening]

@[simp] lemma closedEnlargement_zero (S : Set Y) : closedEnlargement S 0 = closure S := by
  rw [closedEnlargement_eq_cthickening_of_nonneg S le_rfl, cthickening_zero]

/-- Every closed enlargement is closed in `Y`. -/
theorem isClosed_closedEnlargement (S : Set Y) (r : ℝ) : IsClosed (closedEnlargement S r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedEnlargement_of_neg S hr]; exact isClosed_empty
  · rw [closedEnlargement_eq_cthickening_of_nonneg S hr]; exact isClosed_cthickening

/-- For `0 ≤ r`, `S ⊆ closedEnlargement S r`. -/
lemma subset_closedEnlargement {S : Set Y} {r : ℝ} (hr : 0 ≤ r) :
    S ⊆ closedEnlargement S r := fun _ hy ↦
  mem_closedEnlargement_iff.mpr ⟨hr, by simp [infEDist_zero_of_mem hy]⟩

/-- Monotonicity of `closedEnlargement` in the set argument. -/
lemma closedEnlargement_mono_left {S₁ S₂ : Set Y} (hS : S₁ ⊆ S₂) (r : ℝ) :
    closedEnlargement S₁ r ⊆ closedEnlargement S₂ r := fun _ hy ↦
  mem_closedEnlargement_iff.mpr
    ⟨(mem_closedEnlargement_iff.mp hy).1,
      (infEDist_anti hS).trans (mem_closedEnlargement_iff.mp hy).2⟩

/-- Monotonicity of `closedEnlargement` in the radius argument. -/
lemma closedEnlargement_mono_right (S : Set Y) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedEnlargement S r₁ ⊆ closedEnlargement S r₂ := fun _ hy ↦
  mem_closedEnlargement_iff.mpr
    ⟨(mem_closedEnlargement_iff.mp hy).1.trans hr,
      (mem_closedEnlargement_iff.mp hy).2.trans (ENNReal.ofReal_le_ofReal hr)⟩

/-- Triangle inclusion for iterated closed enlargements:
`closedEnlargement (closedEnlargement S r₁) r₂ ⊆ closedEnlargement S (r₁ + r₂)`. -/
theorem closedEnlargement_triangle (S : Set Y) (r₁ r₂ : ℝ) :
    closedEnlargement (closedEnlargement S r₁) r₂ ⊆ closedEnlargement S (r₁ + r₂) := by
  intro z hz_mem
  obtain ⟨hr₂, hz⟩ := mem_closedEnlargement_iff.mp hz_mem
  have hne : (closedEnlargement S r₁).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, infEDist_empty] at hz
    exact hz.not_gt ENNReal.ofReal_lt_top
  obtain ⟨w₀, hw₀⟩ := hne
  have hr₁ : 0 ≤ r₁ := (mem_closedEnlargement_iff.mp hw₀).1
  refine mem_closedEnlargement_iff.mpr ⟨add_nonneg hr₁ hr₂, ENNReal.le_of_forall_pos_le_add ?_⟩
  intro ε hε _
  have hlt : infEDist z (closedEnlargement S r₁) <
      infEDist z (closedEnlargement S r₁) + ε :=
    ENNReal.lt_add_right (hz.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨w, hw, hzw⟩ := infEDist_lt_iff.mp hlt
  calc
    infEDist z S ≤ edist z w + infEDist w S := infEDist_le_edist_add_infEDist
    _ ≤ (infEDist z (closedEnlargement S r₁) + ε) + ENNReal.ofReal r₁ :=
        add_le_add hzw.le (mem_closedEnlargement_iff.mp hw).2
    _ ≤ (ENNReal.ofReal r₂ + ε) + ENNReal.ofReal r₁ := by gcongr
    _ = (ENNReal.ofReal r₁ + ENNReal.ofReal r₂) + ε := by ac_rfl
    _ = ENNReal.ofReal (r₁ + r₂) + ε := by rw [← ENNReal.ofReal_add hr₁ hr₂]

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace Y]

/-- On a singleton `{z}`, `closedEnlargement {z} r` equals `Metric.closedBall z r` for all
`r : ℝ`. -/
@[simp] lemma closedEnlargement_singleton (z : Y) (r : ℝ) :
    closedEnlargement ({z} : Set Y) r = closedBall z r := by
  ext y
  rcases lt_or_ge r 0 with hr | hr
  · simp [hr.not_ge, mem_closedBall, hr.trans_le dist_nonneg]
  · simp [hr, edist_dist, ENNReal.ofReal_le_ofReal_iff hr, mem_closedBall]

end PseudoMetric

section Seminormed

variable [SeminormedAddCommGroup Y]

/-- Adding `Metric.closedBall 0 r` to `S` stays inside `closedEnlargement S r`. -/
lemma add_closedBall_subset_closedEnlargement (S : Set Y) (r : ℝ) :
    S + closedBall (0 : Y) r ⊆ closedEnlargement S r := by
  rintro _ ⟨s, hs, w, hw, rfl⟩
  rw [mem_closedBall, dist_zero_right] at hw
  refine mem_closedEnlargement_iff.mpr
    ⟨(norm_nonneg w).trans hw, (infEDist_le_edist_of_mem hs).trans ?_⟩
  rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
  exact ENNReal.ofReal_le_ofReal hw

/-- Adding a closed ball around `0` enlarges the radius additively:
`closedEnlargement S r₁ + Metric.closedBall 0 r₂ ⊆ closedEnlargement S (r₁ + r₂)`. -/
theorem closedEnlargement_add_closedBall (S : Set Y) (r₁ r₂ : ℝ) :
    closedEnlargement S r₁ + closedBall (0 : Y) r₂ ⊆ closedEnlargement S (r₁ + r₂) := by
  rintro _ ⟨y, hy_mem, w, hw, rfl⟩
  obtain ⟨hr₁, hy⟩ := mem_closedEnlargement_iff.mp hy_mem
  rw [mem_closedBall, dist_zero_right] at hw
  have hr₂ : 0 ≤ r₂ := (norm_nonneg w).trans hw
  refine mem_closedEnlargement_iff.mpr ⟨add_nonneg hr₁ hr₂, ?_⟩
  calc
    infEDist (y + w) S ≤ edist (y + w) y + infEDist y S := infEDist_le_edist_add_infEDist
    _ = ENNReal.ofReal ‖w‖ + infEDist y S := by rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
    _ ≤ ENNReal.ofReal r₂ + ENNReal.ofReal r₁ := add_le_add (ENNReal.ofReal_le_ofReal hw) hy
    _ = ENNReal.ofReal (r₁ + r₂) := by rw [add_comm, ENNReal.ofReal_add hr₁ hr₂]

end Seminormed

end ClosedEnlargement

section Excess

variable {Y : Type*}

section PseudoEMetric

variable [PseudoEMetricSpace Y]

/-- Strict lower-bound characterization of `eExcess A B`. -/
lemma lt_eExcess_iff {A B : Set Y} {r : ℝ≥0∞} :
    r < eExcess A B ↔ ∃ a ∈ A, r < infEDist a B := by
  simp only [eExcess_def, lt_iSup_iff, exists_prop]

/-- Lower-bound characterization of `eExcess A B`. -/
lemma le_eExcess_iff {A B : Set Y} {r : ℝ≥0∞} :
    r ≤ eExcess A B ↔ ∀ s < r, ∃ a ∈ A, s < infEDist a B :=
  ⟨fun hr _ hs ↦ lt_eExcess_iff.mp (hs.trans_le hr),
    fun h ↦ le_of_forall_lt_imp_le_of_dense fun s hs ↦ (lt_eExcess_iff.mpr (h s hs)).le⟩

/-- `eExcess A B = 0` if and only if `A ⊆ closure B`. -/
lemma eExcess_eq_zero_iff_subset_closure {A B : Set Y} : eExcess A B = 0 ↔ A ⊆ closure B := by
  rw [← nonpos_iff_eq_zero, eExcess_le_iff]
  simp only [nonpos_iff_eq_zero, ← mem_closure_iff_infEDist_zero, subset_def]

@[simp] lemma eExcess_self (A : Set Y) : eExcess A A = 0 :=
  eExcess_eq_zero_iff_subset_closure.mpr subset_closure

/-- Pointwise excess triangle bound: `infEDist a C ≤ infEDist a B + eExcess B C`. -/
lemma infEDist_le_infEDist_add_eExcess (a : Y) (B C : Set Y) :
    infEDist a C ≤ infEDist a B + eExcess B C := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hlt : infEDist a B < infEDist a B + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right (ENNReal.add_lt_top.mp htop).1.ne (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨b, hb, hab⟩ := infEDist_lt_iff.mp hlt
  calc
    infEDist a C ≤ edist a b + infEDist b C := infEDist_le_edist_add_infEDist
    _ ≤ (infEDist a B + ε) + eExcess B C := add_le_add hab.le (infEDist_le_eExcess hb)
    _ = infEDist a B + eExcess B C + ε := by ac_rfl

/-- Triangle inequality for the one-sided Hausdorff excess:
`eExcess A C ≤ eExcess A B + eExcess B C`. -/
theorem eExcess_triangle (A B C : Set Y) : eExcess A C ≤ eExcess A B + eExcess B C :=
  eExcess_le_iff.mpr fun a ha ↦
    (infEDist_le_infEDist_add_eExcess a B C).trans (add_le_add (infEDist_le_eExcess ha) le_rfl)

/-- Characterization of `eExcess A B ≤ ENNReal.ofReal r` via `closedEnlargement` for `0 ≤ r`. -/
lemma eExcess_le_ofReal_iff_subset_closedEnlargement {A B : Set Y} {r : ℝ} (hr : 0 ≤ r) :
    eExcess A B ≤ ENNReal.ofReal r ↔ A ⊆ closedEnlargement B r := by
  simp [eExcess_le_iff, subset_def, hr]

/-- Strict excess bound `eExcess A B < ENNReal.ofReal r` implies `A ⊆ closedEnlargement B r` for
`0 ≤ r`. -/
lemma subset_closedEnlargement_of_eExcess_lt_ofReal {A B : Set Y} {r : ℝ} (hr : 0 ≤ r)
    (hlt : eExcess A B < ENNReal.ofReal r) : A ⊆ closedEnlargement B r :=
  (eExcess_le_ofReal_iff_subset_closedEnlargement hr).mp hlt.le

/-- The Hausdorff edistance equals `max (eExcess A B) (eExcess B A)`. -/
lemma hausdorffEDist_eq_max_eExcess (A B : Set Y) :
    hausdorffEDist A B = max (eExcess A B) (eExcess B A) := by
  rw [hausdorffEDist_def, eExcess_def, eExcess_def]

end PseudoEMetric

section SeminormedExcess

variable [SeminormedAddCommGroup Y]

/-- Minkowski sum subadditivity for one-sided Hausdorff excess:
`eExcess (U₁ + U₂) (V₁ + V₂) ≤ eExcess U₁ V₁ + eExcess U₂ V₂`. -/
theorem eExcess_add_le_add (U₁ U₂ V₁ V₂ : Set Y) :
    eExcess (U₁ + U₂) (V₁ + V₂) ≤ eExcess U₁ V₁ + eExcess U₂ V₂ := by
  rw [eExcess_le_iff]; rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := by simpa [pos_iff_ne_zero] using hε
  obtain ⟨v₁, hv₁, huv₁⟩ := infEDist_lt_iff.mp
    ((infEDist_le_eExcess hu₁).trans_lt (ENNReal.lt_add_right (ENNReal.add_lt_top.mp htop).1.ne
      hε2.ne'))
  obtain ⟨v₂, hv₂, huv₂⟩ := infEDist_lt_iff.mp
    ((infEDist_le_eExcess hu₂).trans_lt (ENNReal.lt_add_right (ENNReal.add_lt_top.mp htop).2.ne
      hε2.ne'))
  calc
    infEDist (u₁ + u₂) (V₁ + V₂) ≤ edist (u₁ + u₂) (v₁ + v₂) :=
      infEDist_le_edist_of_mem (Set.add_mem_add hv₁ hv₂)
    _ ≤ edist u₁ v₁ + edist u₂ v₂ := by
        simp only [edist_dist, dist_eq_norm]
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          calc ‖u₁ + u₂ - (v₁ + v₂)‖ = ‖(u₁ - v₁) + (u₂ - v₂)‖ := by congr 1; abel
            _ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := norm_add_le _ _)
    _ ≤ (eExcess U₁ V₁ + ε / 2) + (eExcess U₂ V₂ + ε / 2) := add_le_add huv₁.le huv₂.le
    _ = eExcess U₁ V₁ + eExcess U₂ V₂ + ε := by rw [add_add_add_comm, ENNReal.add_halves]

end SeminormedExcess

section ConeExcess

variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma add_mem_of_convex_cone {C : Set Y} (hconv : Convex ℝ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) {c₁ c₂ : Y} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    c₁ + c₂ ∈ C := by
  have hmid : (2⁻¹ : ℝ) • c₁ + (2⁻¹ : ℝ) • c₂ ∈ C :=
    hconv hc₁ hc₂ (by positivity) (by positivity) (by norm_num)
  have htwo := hcone 2 (by positivity) _ hmid
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at htwo

/-- Subadditivity of `eExcess (·) C` over Minkowski sums when `C` is a convex cone. -/
theorem eExcess_add_le_cone (A B : Set Y) {C : Set Y} (hconv : Convex ℝ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    eExcess (A + B) C ≤ eExcess A C + eExcess B C := by
  have hCC : C + C ⊆ C := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩; exact add_mem_of_convex_cone hconv hcone hc₁ hc₂
  exact (eExcess_antitone_right hCC).trans (eExcess_add_le_add A B C C)

/-- Positive homogeneity of `eExcess (·) C` when `C` is a cone containing `0`. -/
theorem eExcess_smul_cone (A : Set Y) {C : Set Y} (h0 : (0 : Y) ∈ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) {t : ℝ} (ht : 0 ≤ t) :
    eExcess (t • A) C = ENNReal.ofReal t * eExcess A C := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ENNReal.ofReal_zero, zero_mul]
    rw [← nonpos_iff_eq_zero, eExcess_le_iff]
    rintro _ ⟨a, _, rfl⟩
    simp [infEDist_zero_of_mem h0]
  · have h_inf_le : ∀ {s : ℝ} (hs : 0 < s) (b : Y),
        infEDist (s • b) C ≤ ENNReal.ofReal s * infEDist b C := by
      intro s hs b
      have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
      rw [← ENNReal.inv_mul_le_iff hs0 ENNReal.ofReal_ne_top, le_infEDist]
      intro c hc
      rw [ENNReal.inv_mul_le_iff hs0 ENNReal.ofReal_ne_top]
      refine (infEDist_le_edist_of_mem (hcone s hs.le c hc)).trans_eq ?_
      rw [edist_dist, dist_smul₀, Real.norm_of_nonneg hs.le, ENNReal.ofReal_mul hs.le, ← edist_dist]
    have h_exc_le : ∀ {s : ℝ} (hs : 0 < s) (S : Set Y),
        eExcess (s • S) C ≤ ENNReal.ofReal s * eExcess S C := by
      intro s hs S
      rw [eExcess_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact (h_inf_le hs a).trans (mul_le_mul_of_nonneg_left (infEDist_le_eExcess ha) zero_le)
    refine le_antisymm (h_exc_le ht_pos A) ?_
    have hback := h_exc_le (inv_pos.mpr ht_pos) (t • A)
    rw [inv_smul_smul₀ ht_pos.ne'] at hback
    calc
      ENNReal.ofReal t * eExcess A C
        ≤ ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * eExcess (t • A) C) :=
          mul_le_mul_of_nonneg_left hback zero_le
      _ = (ENNReal.ofReal t * ENNReal.ofReal t⁻¹) * eExcess (t • A) C := (mul_assoc _ _ _).symm
      _ = eExcess (t • A) C := by
          rw [← ENNReal.ofReal_mul ht, mul_inv_cancel₀ ht_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Cone absorption for excess: `eExcess (A + C) C = eExcess A C` when `C` is a convex cone
containing `0`. -/
theorem eExcess_add_cone_eq (A : Set Y) {C : Set Y} (hconv : Convex ℝ C) (h0 : (0 : Y) ∈ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) : eExcess (A + C) C = eExcess A C :=
  eExcess_add_right_of_cone A h0 (by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩; exact add_mem_of_convex_cone hconv hcone hc₁ hc₂)

end ConeExcess

end Excess

section CBoundedAndHausdorffCUSC

variable {Y : Type*}

/-- A subset `S : Set Y` is $C$-bounded (relative to `C : Set Y`) if `S \ C` is bornologically
bounded. -/
def IsCBounded [Bornology Y] (C S : Set Y) : Prop := Bornology.IsBounded (S \ C)

lemma isCBounded_def [Bornology Y] (C S : Set Y) :
    IsCBounded C S = Bornology.IsBounded (S \ C) := by rfl

@[simp, grind =] lemma isCBounded_iff [Bornology Y] {C S : Set Y} :
    IsCBounded C S ↔ Bornology.IsBounded (S \ C) := by rfl

/-- Any subset of `C` is $C$-bounded. -/
lemma isCBounded_subset [Bornology Y] {C S : Set Y} (hSC : S ⊆ C) : IsCBounded C S := by
  simp [IsCBounded, Set.sdiff_eq_empty.mpr hSC]

/-- Any bornologically bounded set is $C$-bounded. -/
lemma isCBounded_of_isBounded [Bornology Y] {C S : Set Y} (hS : Bornology.IsBounded S) :
    IsCBounded C S := hS.subset Set.sdiff_subset

/-- If `(0 : Y) ∈ C` and `S` is $C$-bounded, then `eExcess S C < ⊤`. -/
theorem eExcess_lt_top_of_isCBounded [PseudoMetricSpace Y] [Zero Y] {C S : Set Y}
    (h0 : (0 : Y) ∈ C) (hS : IsCBounded C S) : eExcess S C < ⊤ := by
  obtain ⟨r, hr⟩ := isBounded_iff_subset_closedBall (0 : Y) |>.mp (isCBounded_iff.mp hS)
  refine lt_of_le_of_lt (eExcess_le_iff.mpr fun s hs ↦ ?_) (ENNReal.ofReal_lt_top (r := max r 0))
  by_cases hsC : s ∈ C
  · simp [infEDist_zero_of_mem hsC]
  · have hdist : dist s 0 ≤ max r 0 := (mem_closedBall.mp (hr ⟨hs, hsC⟩)).trans (le_max_left r 0)
    exact (infEDist_le_edist_of_mem h0).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist)

/-- A set-valued map `G : P → Set Y` is Hausdorff $C$-upper semicontinuous ($C$-USC) at `p₀` if
for every `ε > 0`, eventually `eExcess (G p) (G p₀ + C) ≤ ENNReal.ofReal ε` as `p → p₀`. -/
def IsHausdorffCUSCAt {P : Type*} [TopologicalSpace P] [PseudoMetricSpace Y] [Add Y]
    (G : P → Set Y) (C : Set Y) (p₀ : P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, eExcess (G p) (G p₀ + C) ≤ ENNReal.ofReal ε

lemma isHausdorffCUSCAt_def {P : Type*} [TopologicalSpace P] [PseudoMetricSpace Y] [Add Y]
    (G : P → Set Y) (C : Set Y) (p₀ : P) : IsHausdorffCUSCAt G C p₀ =
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, eExcess (G p) (G p₀ + C) ≤ ENNReal.ofReal ε := by rfl

@[simp, grind =] lemma isHausdorffCUSCAt_iff {P : Type*} [TopologicalSpace P] [PseudoMetricSpace Y]
    [Add Y] {G : P → Set Y} {C : Set Y} {p₀ : P} : IsHausdorffCUSCAt G C p₀ ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, eExcess (G p) (G p₀ + C) ≤ ENNReal.ofReal ε := by rfl

/-- A set-valued map `G : P → Set Y` is Hausdorff $C$-upper semicontinuous if it is Hausdorff
$C$-USC at every point `p₀ : P`. -/
def IsHausdorffCUSC {P : Type*} [TopologicalSpace P] [PseudoMetricSpace Y] [Add Y]
    (G : P → Set Y) (C : Set Y) : Prop := ∀ p₀ : P, IsHausdorffCUSCAt G C p₀

lemma isHausdorffCUSC_def {P : Type*} [TopologicalSpace P] [PseudoMetricSpace Y] [Add Y]
    (G : P → Set Y) (C : Set Y) :
    IsHausdorffCUSC G C = ∀ p₀ : P, IsHausdorffCUSCAt G C p₀ := by rfl

@[simp, grind =] lemma isHausdorffCUSC_iff {P : Type*} [TopologicalSpace P] [PseudoMetricSpace Y]
    [Add Y] {G : P → Set Y} {C : Set Y} :
    IsHausdorffCUSC G C ↔ ∀ p₀ : P, IsHausdorffCUSCAt G C p₀ := by rfl

/-- Closed-enlargement characterization of Hausdorff $C$-upper semicontinuity at `p₀`. -/
theorem isHausdorffCUSCAt_iff_closedEnlargement {P : Type*} [TopologicalSpace P]
    [PseudoMetricSpace Y] [Add Y] {G : P → Set Y} {C : Set Y} {p₀ : P} :
    IsHausdorffCUSCAt G C p₀ ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 p₀, G p ⊆ closedEnlargement (G p₀ + C) ε := by
  rw [isHausdorffCUSCAt_iff]
  refine forall₂_congr fun ε hε ↦ ?_
  simp only [eExcess_le_ofReal_iff_subset_closedEnlargement hε.le]

/-- Equivalence between `IsHausdorffCUSCAt G C p₀` and `Tendsto` of `eExcess` to `0`. -/
theorem isHausdorffCUSCAt_iff_tendsto_eExcess {P : Type*} [TopologicalSpace P]
    [PseudoMetricSpace Y] [Add Y] {G : P → Set Y} {C : Set Y} {p₀ : P} :
    IsHausdorffCUSCAt G C p₀ ↔ Tendsto (fun p ↦ eExcess (G p) (G p₀ + C)) (𝓝 p₀) (𝓝 0) := by
  rw [isHausdorffCUSCAt_iff, ENNReal.tendsto_nhds_zero]
  refine ⟨fun h δ hδ ↦ ?_, fun h ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)⟩
  obtain ⟨ε, _, hε_pos, hεδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  exact (h ε (ENNReal.ofReal_pos.mp hε_pos)).mono fun _ hp ↦ hp.trans hεδ.le

/-- `Tendsto` of `eExcess (G p) (G p₀ + C)` to `0` implies `IsHausdorffCUSCAt G C p₀`. -/
theorem isHausdorffCUSCAt_of_tendsto_eExcess {P : Type*} [TopologicalSpace P]
    [PseudoMetricSpace Y] [Add Y] {G : P → Set Y} {C : Set Y} {p₀ : P}
    (h : Tendsto (fun p ↦ eExcess (G p) (G p₀ + C)) (𝓝 p₀) (𝓝 0)) : IsHausdorffCUSCAt G C p₀ :=
  isHausdorffCUSCAt_iff_tendsto_eExcess.mpr h

end CBoundedAndHausdorffCUSC

/-! ### $C$-Concavity, Solution Cores, and Convexity of Excess -/

section CConcave

variable {E Y : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid Y] [Module ℝ Y]

/-- A set-valued map `G : E → Set Y` is $C$-concave on `A : Set E` if for all `x₁, x₂ ∈ A` and
`t ∈ [0, 1]`, `G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C`. -/
def IsCConcaveOn (G : E → Set Y) (C : Set Y) (A : Set E) : Prop :=
  ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C

lemma isCConcaveOn_def (G : E → Set Y) (C : Set Y) (A : Set E) :
    IsCConcaveOn G C A = (∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C) := by rfl

@[simp, grind =] lemma isCConcaveOn_iff {G : E → Set Y} {C : Set Y} {A : Set E} :
    IsCConcaveOn G C A ↔ ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C := by simp [IsCConcaveOn]

/-- A set-valued map `G : E → Set Y` is globally $C$-concave if for all `x₁, x₂ : E` and
`t ∈ [0, 1]`, `G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C`. -/
def IsCConcave (G : E → Set Y) (C : Set Y) : Prop :=
  ∀ x₁ x₂ : E, ∀ t ∈ Set.Icc (0 : ℝ) 1, G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C

lemma isCConcave_def (G : E → Set Y) (C : Set Y) : IsCConcave G C =
    (∀ x₁ x₂ : E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C) := by rfl

@[simp, grind =] lemma isCConcave_iff {G : E → Set Y} {C : Set Y} :
    IsCConcave G C ↔ ∀ x₁ x₂ : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C := by simp [IsCConcave]

/-- Global $C$-concavity coincides with $C$-concavity on `Set.univ`. -/
lemma isCConcave_iff_isCConcaveOn_univ {G : E → Set Y} {C : Set Y} :
    IsCConcave G C ↔ IsCConcaveOn G C Set.univ := by simp

/-- A single-valued map `g : E → Y` is $C$-concave if for all `x₁, x₂ : E` and `t ∈ [0, 1]`,
`g (t • x₁ + (1 - t) • x₂) ∈ t • {g x₁} + (1 - t) • {g x₂} + C`. -/
def IsCConcaveMap (g : E → Y) (C : Set Y) : Prop :=
  ∀ x₁ x₂ : E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    g (t • x₁ + (1 - t) • x₂) ∈ t • ({g x₁} : Set Y) + (1 - t) • ({g x₂} : Set Y) + C

lemma isCConcaveMap_def (g : E → Y) (C : Set Y) : IsCConcaveMap g C =
    (∀ x₁ x₂ : E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g (t • x₁ + (1 - t) • x₂) ∈ t • ({g x₁} : Set Y) + (1 - t) • ({g x₂} : Set Y) + C) := by
  rfl

@[simp, grind =] lemma isCConcaveMap_iff {g : E → Y} {C : Set Y} :
    IsCConcaveMap g C ↔ ∀ x₁ x₂ : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ c ∈ C, g (t • x₁ + (1 - t) • x₂) = t • g x₁ + (1 - t) • g x₂ + c := by
  simp only [IsCConcaveMap, Set.mem_Icc, and_imp]
  refine forall₅_congr fun x₁ x₂ t _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, c, hc, h⟩
    rw [Set.mem_singleton_iff] at hy₁ hy₂; subst hy₁ hy₂; exact ⟨c, hc, h.symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨t • g x₁ + (1 - t) • g x₂,
      Set.add_mem_add ⟨g x₁, rfl, rfl⟩ ⟨g x₂, rfl, rfl⟩, c, hc, h.symm⟩

/-- Difference characterization of `IsCConcaveMap` in an additive commutative group. -/
lemma isCConcaveMap_iff_sub_mem {Y' : Type*} [AddCommGroup Y'] [Module ℝ Y']
    {g : E → Y'} {C : Set Y'} : IsCConcaveMap g C ↔
      ∀ x₁ x₂ : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        g (t • x₁ + (1 - t) • x₂) - (t • g x₁ + (1 - t) • g x₂) ∈ C := by
  rw [isCConcaveMap_iff]
  refine forall₅_congr fun x₁ x₂ t _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩; simpa [h] using hc
  · intro h; exact ⟨g (t • x₁ + (1 - t) • x₂) - (t • g x₁ + (1 - t) • g x₂), h, by abel⟩

/-- If `g : E → Y` is $C$-concave and `C` is a convex cone containing `0`, then
`x ↦ {g x} + C` is $C$-concave. -/
theorem IsCConcaveMap.isCConcave_add_cone {g : E → Y} {C : Set Y}
    (hg : IsCConcaveMap g C) (hconv : Convex ℝ C) (h0 : (0 : Y) ∈ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    IsCConcave (fun x ↦ ({g x} : Set Y) + C) C := by
  rw [isCConcave_iff]
  intro x₁ x₂ t ht0 ht1 y hy
  rcases hy with ⟨_, rfl, c₀, hc₀, rfl⟩
  obtain ⟨c₁, hc₁, hceq⟩ := (isCConcaveMap_iff.mp hg) x₁ x₂ t ht0 ht1
  have hmid : (2⁻¹ : ℝ) • c₁ + (2⁻¹ : ℝ) • c₀ ∈ C :=
    hconv hc₁ hc₀ (by positivity) (by positivity) (by norm_num)
  have hadd : c₁ + c₀ ∈ C := by
    have htwo := hcone 2 (by positivity) _ hmid
    rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at htwo
  refine ⟨t • g x₁ + (1 - t) • g x₂, ?_, c₁ + c₀, hadd, by dsimp only; rw [hceq]; ac_rfl⟩
  exact Set.add_mem_add ⟨g x₁, ⟨g x₁, rfl, 0, h0, add_zero _⟩, rfl⟩
    ⟨g x₂, ⟨g x₂, rfl, 0, h0, add_zero _⟩, rfl⟩

/-- Pointwise image of a family of $C$-concave maps `g · ω` over `ω ∈ Ω₀` is $C$-concave. -/
theorem IsCConcave.image_family {Ω : Type*} {g : E → Ω → Y} {C : Set Y} {Ω₀ : Set Ω}
    (hg : ∀ ω ∈ Ω₀, IsCConcaveMap (fun x ↦ g x ω) C) :
    IsCConcave (fun x ↦ (fun ω ↦ g x ω) '' Ω₀) C := by
  rw [isCConcave_iff]
  rintro x₁ x₂ t ht0 ht1 _ ⟨ω, hω, rfl⟩
  obtain ⟨c, hc, hceq⟩ := (isCConcaveMap_iff.mp (hg ω hω)) x₁ x₂ t ht0 ht1
  exact ⟨t • g x₁ ω + (1 - t) • g x₂ ω,
    Set.add_mem_add ⟨g x₁ ω, ⟨ω, hω, rfl⟩, rfl⟩ ⟨g x₂ ω, ⟨ω, hω, rfl⟩, rfl⟩, c, hc, hceq.symm⟩

/-- Pointwise Minkowski sum of two $C$-concave maps is $C$-concave when `C` is a convex cone. -/
theorem isCConcave_add {G₁ G₂ : E → Set Y} {C : Set Y}
    (h1 : IsCConcave G₁ C) (h2 : IsCConcave G₂ C) (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    IsCConcave (fun x ↦ G₁ x + G₂ x) C := by
  rw [isCConcave_iff] at h1 h2 ⊢
  rintro x₁ x₂ t ht0 ht1 _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rcases h1 x₁ x₂ t ht0 ht1 hy₁ with ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨b₁, hb₁, rfl⟩, rfl⟩, c₁, hc₁, rfl⟩
  rcases h2 x₁ x₂ t ht0 ht1 hy₂ with ⟨_, ⟨_, ⟨a₂, ha₂, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩, c₂, hc₂, rfl⟩
  have hadd : c₁ + c₂ ∈ C := by
    have htwo := hCcone 2 (by positivity) _ (hCconv hc₁ hc₂ (a := 2⁻¹) (b := 2⁻¹)
      (by positivity) (by positivity) (by norm_num))
    rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at htwo
  refine ⟨t • (a₁ + a₂) + (1 - t) • (b₁ + b₂),
    Set.add_mem_add ⟨a₁ + a₂, Set.add_mem_add ha₁ ha₂, rfl⟩
      ⟨b₁ + b₂, Set.add_mem_add hb₁ hb₂, rfl⟩, c₁ + c₂, hadd, ?_⟩
  simp only [smul_add]; ac_rfl

/-- If `G` is $C$-concave on a convex set `A` and `C` is a convex cone, then
`SetValuedMap.core G C ∩ A` is convex. -/
theorem IsCConcaveOn.convex_core_inter {G : E → Set Y} {C : Set Y} {A : Set E}
    (hG : IsCConcaveOn G C A) (hA : Convex ℝ A) (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    Convex ℝ (SetValuedMap.core G C ∩ A) := by
  rintro x₁ ⟨hx₁G, hx₁A⟩ x₂ ⟨hx₂G, hx₂A⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  refine ⟨SetValuedMap.mem_core_iff.mpr fun y hy ↦ ?_, hA hx₁A hx₂A ha hb hab⟩
  rcases (isCConcaveOn_iff.mp hG) x₁ hx₁A x₂ hx₂A a ha ha1 hy with
    ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, c, hc, rfl⟩
  have h12 : a • y₁ + (1 - a) • y₂ ∈ C :=
    hCconv (SetValuedMap.mem_core_iff.mp hx₁G hy₁) (SetValuedMap.mem_core_iff.mp hx₂G hy₂) ha hb hab
  have htwo := hCcone 2 (by positivity) _ (hCconv h12 hc (a := 2⁻¹) (b := 2⁻¹)
    (by positivity) (by positivity) (by norm_num))
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul] at htwo

/-- When `G` is $C$-concave and `C` is a convex cone, `SetValuedMap.core G C` is convex. -/
theorem IsCConcave.convex_core_slice {G : E → Set Y} {C : Set Y}
    (hG : IsCConcave G C) (hconv : Convex ℝ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    Convex ℝ (SetValuedMap.core G C) := by
  simpa using (isCConcave_iff_isCConcaveOn_univ.mp hG).convex_core_inter convex_univ hconv hcone

/-- When `(p, x) ↦ F p x` is $C$-concave on `P × X` and `C` is a convex cone, the graph of
`p ↦ SetValuedMap.core (F p) C` is convex in `P × X`. -/
theorem IsCConcave.convex_graph_core {P X : Type*} [AddCommMonoid P] [Module ℝ P]
    [AddCommMonoid X] [Module ℝ X] {F : P → X → Set Y} {C : Set Y}
    (hF : IsCConcave (fun q : P × X ↦ F q.1 q.2) C) (hconv : Convex ℝ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    Convex ℝ (SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C)) := by
  have hEq : SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C) =
      SetValuedMap.core (fun q : P × X ↦ F q.1 q.2) C := by
    ext ⟨p, x⟩; simp [SetValuedMap.mem_graph_iff, SetValuedMap.mem_core_iff]
  rw [hEq]
  exact IsCConcave.convex_core_slice hF hconv hcone

/-- `ProperCone ℝ Y` specialization of `IsCConcave.convex_core_slice`. -/
lemma IsCConcave.convex_core_slice_properCone {Y' : Type*} [AddCommMonoid Y'] [TopologicalSpace Y']
    [Module ℝ Y'] {G : E → Set Y'} (C : ProperCone ℝ Y') (hG : IsCConcave G (C : Set Y')) :
    Convex ℝ (SetValuedMap.core G (C : Set Y')) :=
  hG.convex_core_slice C.convex fun _ ht _ hc ↦ C.smul_mem hc ht

end CConcave

section ExcessConvex

variable {E Y : Type*} [AddCommMonoid E] [Module ℝ E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `G : E → Set Y` is $C$-concave and `C` is a convex cone containing `0`, then the
epigraph of `x ↦ (eExcess (G x) C : EReal)` in `E × ℝ` is convex. -/
theorem eExcess_convex_of_isCConcave {G : E → Set Y} {C : Set Y}
    (hG : IsCConcave G C) (hconv : Convex ℝ C) (h0 : (0 : Y) ∈ C)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    Convex ℝ {q : E × ℝ | (eExcess (G q.1) C : EReal) ≤ (q.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hr₁0 : 0 ≤ r₁ := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hx₁)
  have hr₂0 : 0 ≤ r₂ := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hx₂)
  have h1 : eExcess (G x₁) C ≤ ENNReal.ofReal r₁ := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr₁0]
    exact hx₁
  have h2 : eExcess (G x₂) C ≤ ENNReal.ofReal r₂ := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr₂0]
    exact hx₂
  have hcomb : eExcess (G (a • x₁ + (1 - a) • x₂)) C ≤
      ENNReal.ofReal (a * r₁ + (1 - a) * r₂) := by
    calc
      eExcess (G (a • x₁ + (1 - a) • x₂)) C
        ≤ eExcess (a • G x₁ + (1 - a) • G x₂ + C) C :=
          eExcess_mono_left ((isCConcave_iff.mp hG) x₁ x₂ a ha ha1)
      _ = eExcess (a • G x₁ + (1 - a) • G x₂) C := eExcess_add_cone_eq _ hconv h0 hcone
      _ ≤ eExcess (a • G x₁) C + eExcess ((1 - a) • G x₂) C := eExcess_add_le_cone _ _ hconv hcone
      _ = ENNReal.ofReal a * eExcess (G x₁) C + ENNReal.ofReal (1 - a) * eExcess (G x₂) C := by
          rw [eExcess_smul_cone (G x₁) h0 hcone ha, eExcess_smul_cone (G x₂) h0 hcone hb]
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal r₁ + ENNReal.ofReal (1 - a) * ENNReal.ofReal r₂ := by
          gcongr
      _ = ENNReal.ofReal (a * r₁ + (1 - a) * r₂) := by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha hr₁0) (mul_nonneg hb hr₂0)]
  change (eExcess (G (a • x₁ + (1 - a) • x₂)) C : EReal) ≤
      ((a * r₁ + (1 - a) * r₂ : ℝ) : EReal)
  calc
    (eExcess (G (a • x₁ + (1 - a) • x₂)) C : EReal)
      ≤ ((ENNReal.ofReal (a * r₁ + (1 - a) * r₂) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hcomb
    _ = ((a * r₁ + (1 - a) * r₂ : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal,
          max_eq_left (add_nonneg (mul_nonneg ha hr₁0) (mul_nonneg hb hr₂0))]

end ExcessConvex

/-! ### Non-Vacuity Witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma infEDist_Ici_real (y a : ℝ) : infEDist y (Ici a) = ENNReal.ofReal (a - y) := by
  refine le_antisymm ?_ ?_
  · rcases le_total a y with hay | hya
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hay), infEDist_zero_of_mem hay]
    · exact (infEDist_le_edist_of_mem (le_rfl : a ∈ Ici a)).trans_eq
        (by rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hya), neg_sub])
  · refine le_infEDist.mpr fun z hz ↦ ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_right hz y).trans
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)))

private lemma Ici_add_Ici_zero_real (a : ℝ) : Ici a + Ici (0 : ℝ) = Ici a := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨a, le_rfl, z - a, sub_nonneg.mpr hz, by ring⟩⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  exact le_add_of_le_of_nonneg hx hy

/-- Concrete excess witness on `ℝ`: `eExcess (closedBall 0 3) (closedBall 0 1) = 2`. -/
theorem eExcess_closedBall_witness :
    eExcess (closedBall (0 : ℝ) 3) (closedBall (0 : ℝ) 1) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [eExcess_le_iff]
    intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hx
    rcases le_total (-1) x with hx1 | hx1
    · rcases le_total x 1 with hx2 | hx2
      · have hx_ball : x ∈ closedBall (0 : ℝ) 1 := by
          rw [mem_closedBall, Real.dist_eq, sub_zero]; exact abs_le.mpr ⟨hx1, hx2⟩
        simp [infEDist_zero_of_mem hx_ball]
      · refine (infEDist_le_edist_of_mem (by
          rw [mem_closedBall, Real.dist_eq, sub_zero, abs_one] : (1 : ℝ) ∈ closedBall 0 1)).trans ?_
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx2)]
        have hle : x - 1 ≤ 2 := by linarith [(abs_le.mp hx).2]
        simpa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using ENNReal.ofReal_le_ofReal hle
    · refine (infEDist_le_edist_of_mem (by
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_one] :
          (-1 : ℝ) ∈ closedBall 0 1)).trans ?_
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub]
      have hle : -1 - x ≤ 2 := by linarith [(abs_le.mp hx).1]
      simpa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using ENNReal.ofReal_le_ofReal hle
  · refine le_trans ?_ (infEDist_le_eExcess (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]; norm_num : (3 : ℝ) ∈ closedBall 0 3))
    rw [le_infEDist]
    intro z hz
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hz
    have hz1 : z ≤ 1 := (abs_le.mp hz).2
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
    simpa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using
      ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ 3 - z)

/-- Positive witness for `IsCBounded`: `Ici (-2)` is `[0, ∞)`-bounded in `ℝ`. -/
theorem isCBounded_Ici_witness : IsCBounded (Ici (0 : ℝ)) (Ici (-2 : ℝ)) := by
  rw [isCBounded_iff, isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Set.mem_sdiff, mem_Ici, mem_Ici, not_le] at hx
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_neg hx.2]
  linarith [hx.1]

/-- Negative witness for `IsCBounded`: `Set.univ` is not `[0, ∞)`-bounded in `ℝ`. -/
theorem not_isCBounded_Ici_univ : ¬ IsCBounded (Ici (0 : ℝ)) (univ : Set ℝ) := by
  rw [isCBounded_iff, isBounded_iff_subset_closedBall (0 : ℝ)]
  rintro ⟨r, hr⟩
  have hmem : min (-1 : ℝ) (-r - 1) ∈ (univ : Set ℝ) \ Ici 0 :=
    ⟨trivial, by simp only [mem_Ici, not_le]; linarith [min_le_left (-1 : ℝ) (-r - 1)]⟩
  have hball := hr hmem
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_neg
    (by linarith [min_le_left (-1 : ℝ) (-r - 1)])] at hball
  linarith [min_le_right (-1 : ℝ) (-r - 1)]

/-- Positive witness for `IsHausdorffCUSC`: `p ↦ [p, ∞)` is Hausdorff `[0, ∞)`-USC on `ℝ`. -/
theorem isHausdorffCUSC_Ici_real : IsHausdorffCUSC (fun p : ℝ ↦ Ici p) (Ici (0 : ℝ)) := by
  rw [isHausdorffCUSC_iff]
  intro p₀
  rw [isHausdorffCUSCAt_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds p₀ hε] with p hp
  rw [eExcess_le_iff]
  intro y hy
  rw [Ici_add_Ici_zero_real, infEDist_Ici_real]
  rw [Metric.mem_ball, Real.dist_eq] at hp
  have hle : p₀ - y ≤ ε := by
    have hpy : p₀ - p < ε := (le_abs_self (p₀ - p)).trans_lt (by simpa [abs_sub_comm] using hp)
    linarith [mem_Ici.mp hy]
  exact ENNReal.ofReal_le_ofReal hle

/-- Negative witness for `IsHausdorffCUSCAt`: a downward jump fails Hausdorff `{0}`-USC. -/
theorem not_isHausdorffCUSCAt_jump_real :
    ¬ IsHausdorffCUSCAt (fun p : ℝ ↦ if p = 0 then ({0} : Set ℝ) else {1}) {0} 0 := by
  intro h
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhds_iff.mp ((isHausdorffCUSCAt_iff.mp h) (1 / 2) (by norm_num))
  have hp_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  have hp_ne : δ / 2 ≠ 0 := (half_pos hδ).ne'
  have hle := hsub hp_mem
  simp only [Set.mem_ofPred_eq, ↓reduceIte, singleton_add_singleton, zero_add] at hle
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp_ne] at hle
  have h1 : infEDist (1 : ℝ) ({0} : Set ℝ) ≤ ENNReal.ofReal (1 / 2) :=
    (infEDist_le_eExcess (by simp : (1 : ℝ) ∈ ({1} : Set ℝ))).trans hle
  rw [infEDist_singleton, edist_dist, Real.dist_eq, sub_zero, abs_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  linarith

/-- Concrete $C$-concavity witness: `(p, x) ↦ [p - x, ∞)` is `[0, ∞)`-concave on `ℝ × ℝ`. -/
theorem isCConcave_Ici_sub_real :
    IsCConcave (fun q : ℝ × ℝ ↦ Ici (q.1 - q.2)) (Ici (0 : ℝ)) := by
  rw [isCConcave_iff]
  rintro ⟨p₁, x₁⟩ ⟨p₂, x₂⟩ t _ _ y hy
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mem_Ici] at hy
  refine ⟨t * (p₁ - x₁) + (1 - t) * (p₂ - x₂),
    add_mem_add ⟨p₁ - x₁, le_rfl, rfl⟩ ⟨p₂ - x₂, le_rfl, rfl⟩,
    y - (t * (p₁ - x₁) + (1 - t) * (p₂ - x₂)), ?_, by ring⟩
  rw [mem_Ici]; linarith

/-- Negative $C$-concavity witness: `x ↦ {x ^ 2}` is not `[0, ∞)`-concave on `ℝ`. -/
theorem not_isCConcave_sq_real :
    ¬ IsCConcave (fun x : ℝ ↦ ({x ^ 2} : Set ℝ)) (Ici (0 : ℝ)) := by
  intro h
  have hmem := (isCConcave_iff.mp h) (-1) 1 (1 / 2) (by norm_num) (by norm_num) rfl
  rcases hmem with ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, c, hc, hceq⟩
  rw [mem_singleton_iff] at hy₁ hy₂; rw [mem_Ici] at hc; subst hy₁ hy₂
  norm_num at hceq; linarith

end Witnesses

end VariationalAnalysis
