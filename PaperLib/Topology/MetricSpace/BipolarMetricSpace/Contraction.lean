module

public import PaperLib.Topology.MetricSpace.BipolarMetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Covariant and Contravariant Mappings, Cauchy Criteria, and Banach Fixed Points

Building on `PaperLib.Topology.MetricSpace.BipolarMetricSpace.Basic`, this module develops the
theory of covariant and contravariant self-mappings on bipolar metric spaces $(E, P, \vartheta)$,
sequential continuity, Picard-continuity, quantitative geometric-decay Cauchy bisequence criteria,
and the Mutlu–Gürdal covariant and contravariant Banach fixed-point theorems:

1. **Covariant and contravariant maps, sequential continuity, and Picard-continuity**:
   `PaperLib.BipolarMetric.IsCovariantMap`, `PaperLib.BipolarMetric.IsContravariantMap`,
   `PaperLib.BipolarMetric.IsCovariantContinuous`,
   `PaperLib.BipolarMetric.IsContravariantContinuous`,
   `PaperLib.BipolarMetric.IsPicardContinuous`, equivalence with `Continuous` on
   `(univ, univ, dist)`, central fixed-point extraction along convergent Picard orbits, and the
   discontinuous Picard-continuous separating witness `PaperLib.BipolarMetric.picardDiscontStep` on
   $[0, 1]$.
2. **Geometric-decay Cauchy bisequence criteria**: explicit quantitative tail bounds
   `PaperLib.BipolarMetric.IsBipolarMetric.geom_decay_left_add_le` and
   `PaperLib.BipolarMetric.IsBipolarMetric.geom_decay_right_add_le`, covariant Cauchy criterion
   `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_of_geom_decay`, contravariant Cauchy
   criterion `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_of_contravariant_geom_decay`
   (via bipolar duality), and central diagonal step criterion
   `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_diag_of_step_geom_decay`.
3. **Mutlu–Gürdal covariant and contravariant Banach contractions**:
   `PaperLib.BipolarMetric.IsCovariantBanachContraction` and
   `PaperLib.BipolarMetric.IsContravariantBanachContraction`, automatic sequential continuity,
   global uniqueness of fixed points on $E \cup P$, existence of a central fixed point in
   $E \cap P$ with biconvergence of all Picard bisequences on complete bipolar metric spaces, and
   concrete instantiations on $((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$.

## Main declarations

- `PaperLib.BipolarMetric.IsCovariantMap`, `PaperLib.BipolarMetric.IsContravariantMap`,
  `PaperLib.BipolarMetric.IsCovariantContinuous`,
  `PaperLib.BipolarMetric.IsContravariantContinuous`, `PaperLib.BipolarMetric.IsPicardContinuous`,
  `PaperLib.BipolarMetric.isCovariantContinuous_univ_dist_iff`,
  `PaperLib.BipolarMetric.isContravariantContinuous_univ_dist_iff`.
- `PaperLib.BipolarMetric.IsBipolarMetric.isFixedPt_of_isPicardContinuous`,
  `PaperLib.BipolarMetric.IsBipolarMetric.isFixedPt_of_isContravariantContinuous`,
  `PaperLib.BipolarMetric.picardDiscontStep`,
  `PaperLib.BipolarMetric.exists_isPicardContinuous_not_isCovariantContinuous`.
- `PaperLib.BipolarMetric.IsBipolarMetric.geom_decay_left_add_le`,
  `PaperLib.BipolarMetric.IsBipolarMetric.geom_decay_right_add_le`,
  `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_of_geom_decay`,
  `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_of_contravariant_geom_decay`,
  `PaperLib.BipolarMetric.IsBipolarMetric.isCauchyBiseq_diag_of_step_geom_decay`.
- `PaperLib.BipolarMetric.IsCovariantBanachContraction`,
  `PaperLib.BipolarMetric.IsCovariantBanachContraction.isCovariantContinuous`,
  `PaperLib.BipolarMetric.IsCovariantBanachContraction.exists_fixedPt`,
  `PaperLib.BipolarMetric.IsContravariantBanachContraction`,
  `PaperLib.BipolarMetric.IsContravariantBanachContraction.isContravariantContinuous`,
  `PaperLib.BipolarMetric.IsContravariantBanachContraction.exists_fixedPt`,
  `PaperLib.BipolarMetric.isCovariantBanachContraction_asymBipolarDist_div_three`,
  `PaperLib.BipolarMetric.isContravariantBanachContraction_asymBipolarDist_neg_div_three`.

## References

* Gopinath Janardhanan, Gunaseelan Mani, Nancy Delaila John Kennedy, Yaé Ulrich Gaba, *On Fixed
  Point Theorems in Bipolar Metric Spaces Involving Polynomial-Type Contractions*,
  arXiv:2508.05566 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.BipolarMetric

/-! ### Covariant and Contravariant Maps, Sequential Continuity, and Picard-Continuity -/

section MapsAndContinuity

variable {X : Type*}

/-- A mapping $F : X \to X$ is *covariant* on $(E, P)$ if $F(E) \subseteq E$ and
$F(P) \subseteq P$. -/
@[expose]
def IsCovariantMap (E P : Set X) (F : X → X) : Prop := MapsTo F E E ∧ MapsTo F P P

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsCovariantMap`. -/
lemma isCovariantMap_def (E P : Set X) (F : X → X) :
    IsCovariantMap E P F = (MapsTo F E E ∧ MapsTo F P P) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsCovariantMap`. -/
@[grind =]
lemma isCovariantMap_iff {E P : Set X} {F : X → X} :
    IsCovariantMap E P F ↔ MapsTo F E E ∧ MapsTo F P P := Iff.rfl

/-- A covariant map preserves the left pole $E$. -/
lemma IsCovariantMap.mapsTo_left {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F) :
    MapsTo F E E := hF.1

/-- A covariant map preserves the right pole $P$. -/
lemma IsCovariantMap.mapsTo_right {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F) :
    MapsTo F P P := hF.2

/-- A covariant map preserves the central intersection $E \cap P$. -/
lemma IsCovariantMap.mapsTo_inter {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F) :
    MapsTo F (E ∩ P) (E ∩ P) := hF.1.inter_inter hF.2

/-- A covariant map preserves the union $E \cup P$. -/
lemma IsCovariantMap.mapsTo_union {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F) :
    MapsTo F (E ∪ P) (E ∪ P) := hF.1.union_union hF.2

/-- Every iterate $F^{[n]}$ of a covariant map on $(E, P)$ is covariant on $(E, P)$. -/
theorem IsCovariantMap.iterate {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F) (n : ℕ) :
    IsCovariantMap E P (F^[n]) := ⟨hF.1.iterate n, hF.2.iterate n⟩

/-- Swapping the poles $(E, P)$ preserves `PaperLib.BipolarMetric.IsCovariantMap`. -/
lemma IsCovariantMap.dual {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F) :
    IsCovariantMap P E F := ⟨hF.2, hF.1⟩

/-- For a covariant map $F$ on $(E, P)$ and initial points $g_0 \in E$ and $h_0 \in P$, the Picard
iterates $(F^{[n]}(g_0), F^{[n]}(h_0))$ form a bisequence on $(E, P)$. -/
theorem IsCovariantMap.isBiseq_iterate {E P : Set X} {F : X → X} (hF : IsCovariantMap E P F)
    {g₀ h₀ : X} (hg₀ : g₀ ∈ E) (hh₀ : h₀ ∈ P) :
    IsBiseq E P (fun n ↦ F^[n] g₀) (fun n ↦ F^[n] h₀) :=
  isBiseq_iff.mpr ⟨fun n ↦ (hF.1.iterate n) hg₀, fun n ↦ (hF.2.iterate n) hh₀⟩

/-- A mapping $F : X \to X$ is *contravariant* on $(E, P)$ if $F(E) \subseteq P$ and
$F(P) \subseteq E$. -/
@[expose]
def IsContravariantMap (E P : Set X) (F : X → X) : Prop := MapsTo F E P ∧ MapsTo F P E

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsContravariantMap`. -/
lemma isContravariantMap_def (E P : Set X) (F : X → X) :
    IsContravariantMap E P F = (MapsTo F E P ∧ MapsTo F P E) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsContravariantMap`. -/
@[grind =]
lemma isContravariantMap_iff {E P : Set X} {F : X → X} :
    IsContravariantMap E P F ↔ MapsTo F E P ∧ MapsTo F P E := Iff.rfl

/-- A contravariant map sends the left pole $E$ into the right pole $P$. -/
lemma IsContravariantMap.mapsTo_left {E P : Set X} {F : X → X} (hF : IsContravariantMap E P F) :
    MapsTo F E P := hF.1

/-- A contravariant map sends the right pole $P$ into the left pole $E$. -/
lemma IsContravariantMap.mapsTo_right {E P : Set X} {F : X → X} (hF : IsContravariantMap E P F) :
    MapsTo F P E := hF.2

/-- A contravariant map preserves the central intersection $E \cap P$. -/
lemma IsContravariantMap.mapsTo_inter {E P : Set X} {F : X → X} (hF : IsContravariantMap E P F) :
    MapsTo F (E ∩ P) (E ∩ P) := fun _ hx ↦ ⟨hF.2 hx.2, hF.1 hx.1⟩

/-- A contravariant map preserves the union $E \cup P$. -/
lemma IsContravariantMap.mapsTo_union {E P : Set X} {F : X → X} (hF : IsContravariantMap E P F) :
    MapsTo F (E ∪ P) (E ∪ P) :=
  fun _ hx ↦ hx.elim (fun hE ↦ Or.inr (hF.1 hE)) (fun hP ↦ Or.inl (hF.2 hP))

/-- Swapping the poles $(E, P)$ preserves `PaperLib.BipolarMetric.IsContravariantMap`. -/
lemma IsContravariantMap.dual {E P : Set X} {F : X → X} (hF : IsContravariantMap E P F) :
    IsContravariantMap P E F := ⟨hF.2, hF.1⟩

/-- The square $F^{[2]}$ of any contravariant map on $(E, P)$ is covariant on $(E, P)$. -/
theorem IsContravariantMap.isCovariantMap_sq {E P : Set X} {F : X → X}
    (hF : IsContravariantMap E P F) : IsCovariantMap E P (F^[2]) :=
  ⟨hF.2.comp hF.1, hF.1.comp hF.2⟩

/-- Even iterates $F^{[2n]}(g_0)$ of a contravariant map starting at $g_0 \in E$ remain in $E$. -/
theorem IsContravariantMap.mem_left_even {E P : Set X} {F : X → X}
    (hF : IsContravariantMap E P F) {g₀ : X} (hg₀ : g₀ ∈ E) (n : ℕ) :
    F^[2 * n] g₀ ∈ E := by
  rw [Function.iterate_mul]
  exact (hF.isCovariantMap_sq.mapsTo_left.iterate n) hg₀

/-- Odd iterates $F^{[2n+1]}(g_0)$ of a contravariant map starting at $g_0 \in E$ lie in $P$. -/
theorem IsContravariantMap.mem_right_odd {E P : Set X} {F : X → X}
    (hF : IsContravariantMap E P F) {g₀ : X} (hg₀ : g₀ ∈ E) (n : ℕ) :
    F^[2 * n + 1] g₀ ∈ P := by
  rw [Function.iterate_succ_apply']; exact hF.1 (hF.mem_left_even hg₀ n)

/-- Alternating Picard bisequence starting at $g_0 \in E$ for a contravariant map $F$. -/
theorem IsContravariantMap.isBiseq_alt_left {E P : Set X} {F : X → X}
    (hF : IsContravariantMap E P F) {g₀ : X} (hg₀ : g₀ ∈ E) :
    IsBiseq E P (fun n ↦ F^[2 * n] g₀) (fun n ↦ F^[2 * n + 1] g₀) :=
  isBiseq_iff.mpr ⟨hF.mem_left_even hg₀, hF.mem_right_odd hg₀⟩

/-- Alternating Picard bisequence starting at $h_0 \in P$ for a contravariant map $F$. -/
theorem IsContravariantMap.isBiseq_alt_right {E P : Set X} {F : X → X}
    (hF : IsContravariantMap E P F) {h₀ : X} (hh₀ : h₀ ∈ P) :
    IsBiseq E P (fun n ↦ F^[2 * n + 1] h₀) (fun n ↦ F^[2 * n] h₀) :=
  (hF.dual.isBiseq_alt_left hh₀).dual

/-- Every fixed point in $E \cup P$ of a contravariant map on $(E, P)$ automatically belongs to the
central intersection $E \cap P$. -/
theorem IsContravariantMap.fixedPt_mem_inter {E P : Set X} {F : X → X}
    (hF : IsContravariantMap E P F) {z : X} (hz : z ∈ E ∪ P) (hfix : Function.IsFixedPt F z) :
    z ∈ E ∩ P := by
  rcases hz with hzE | hzP
  · exact ⟨hzE, hfix.eq ▸ hF.1 hzE⟩
  · exact ⟨hfix.eq ▸ hF.2 hzP, hzP⟩

/-- A map $F : X \to X$ is *covariantly continuous* on $(E, P, \vartheta)$ if $F$ is covariant on
$(E, P)$, preserves left convergence of sequences in $E$ to points in $P$, and preserves right
convergence of sequences in $P$ to points in $E$. -/
@[expose]
def IsCovariantContinuous (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) : Prop :=
  IsCovariantMap E P F ∧
    (∀ g : ℕ → X, (∀ n, g n ∈ E) → ∀ ⦃v⦄, v ∈ P →
      LeftConvergesTo ϑ g v → LeftConvergesTo ϑ (fun n ↦ F (g n)) (F v)) ∧
    ∀ h : ℕ → X, (∀ n, h n ∈ P) → ∀ ⦃u⦄, u ∈ E →
      RightConvergesTo ϑ h u → RightConvergesTo ϑ (fun n ↦ F (h n)) (F u)

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsCovariantContinuous`. -/
lemma isCovariantContinuous_def (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) :
    IsCovariantContinuous E P ϑ F =
      (IsCovariantMap E P F ∧
        (∀ g : ℕ → X, (∀ n, g n ∈ E) → ∀ ⦃v⦄, v ∈ P →
          LeftConvergesTo ϑ g v → LeftConvergesTo ϑ (fun n ↦ F (g n)) (F v)) ∧
        ∀ h : ℕ → X, (∀ n, h n ∈ P) → ∀ ⦃u⦄, u ∈ E →
          RightConvergesTo ϑ h u → RightConvergesTo ϑ (fun n ↦ F (h n)) (F u)) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsCovariantContinuous`. -/
@[grind =]
lemma isCovariantContinuous_iff {E P : Set X} {ϑ : X → X → ℝ} {F : X → X} :
    IsCovariantContinuous E P ϑ F ↔
      IsCovariantMap E P F ∧
        (∀ g : ℕ → X, (∀ n, g n ∈ E) → ∀ ⦃v⦄, v ∈ P →
          LeftConvergesTo ϑ g v → LeftConvergesTo ϑ (fun n ↦ F (g n)) (F v)) ∧
        ∀ h : ℕ → X, (∀ n, h n ∈ P) → ∀ ⦃u⦄, u ∈ E →
          RightConvergesTo ϑ h u → RightConvergesTo ϑ (fun n ↦ F (h n)) (F u) := Iff.rfl

/-- Underlying covariant map property of a covariantly continuous mapping. -/
lemma IsCovariantContinuous.isCovariantMap {E P : Set X} {ϑ : X → X → ℝ} {F : X → X}
    (hF : IsCovariantContinuous E P ϑ F) : IsCovariantMap E P F := hF.1

/-- Duality of covariant continuity under `Function.swap ϑ`. -/
theorem IsCovariantContinuous.dual {E P : Set X} {ϑ : X → X → ℝ} {F : X → X}
    (hF : IsCovariantContinuous E P ϑ F) : IsCovariantContinuous P E (Function.swap ϑ) F := by
  refine ⟨hF.1.dual, fun h hh u hu hlim ↦ ?_, fun g hg v hv hlim ↦ ?_⟩
  · rw [leftConvergesTo_swap_iff] at hlim ⊢; exact hF.2.2 h hh hu hlim
  · rw [rightConvergesTo_swap_iff] at hlim ⊢; exact hF.2.1 g hg hv hlim

/-- On a metric space $(X, \mathrm{dist})$ over $(\mathrm{univ}, \mathrm{univ})$, covariant
continuity coincides with standard topological continuity `Continuous F`. -/
theorem isCovariantContinuous_univ_dist_iff [MetricSpace X] {F : X → X} :
    IsCovariantContinuous Set.univ Set.univ (dist : X → X → ℝ) F ↔ Continuous F := by
  refine ⟨fun hF ↦ continuous_iff_seqContinuous.mpr fun g v hgv ↦ ?_, fun hF ↦ ?_⟩
  · exact leftConvergesTo_dist_iff.mp
      (hF.2.1 g (fun _ ↦ mem_univ _) (mem_univ v) (leftConvergesTo_dist_iff.mpr hgv))
  · refine ⟨⟨mapsTo_univ _ _, mapsTo_univ _ _⟩, fun g _ v _ hgv ↦ ?_, fun h _ u _ hhu ↦ ?_⟩
    · exact leftConvergesTo_dist_iff.mpr ((hF.tendsto v).comp (leftConvergesTo_dist_iff.mp hgv))
    · exact rightConvergesTo_dist_iff.mpr ((hF.tendsto u).comp (rightConvergesTo_dist_iff.mp hhu))

/-- A map $F : X \to X$ is *contravariantly continuous* on $(E, P, \vartheta)$ if $F$ is
contravariant on $(E, P)$, maps left-convergent sequences in $E$ (to $v \in P$) to right-convergent
sequences in $P$ (to $F(v) \in E$), and maps right-convergent sequences in $P$ (to $u \in E$) to
left-convergent sequences in $E$ (to $F(u) \in P$). -/
@[expose]
def IsContravariantContinuous (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) : Prop :=
  IsContravariantMap E P F ∧
    (∀ g : ℕ → X, (∀ n, g n ∈ E) → ∀ ⦃v⦄, v ∈ P →
      LeftConvergesTo ϑ g v → RightConvergesTo ϑ (fun n ↦ F (g n)) (F v)) ∧
    ∀ h : ℕ → X, (∀ n, h n ∈ P) → ∀ ⦃u⦄, u ∈ E →
      RightConvergesTo ϑ h u → LeftConvergesTo ϑ (fun n ↦ F (h n)) (F u)

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsContravariantContinuous`. -/
lemma isContravariantContinuous_def (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) :
    IsContravariantContinuous E P ϑ F =
      (IsContravariantMap E P F ∧
        (∀ g : ℕ → X, (∀ n, g n ∈ E) → ∀ ⦃v⦄, v ∈ P →
          LeftConvergesTo ϑ g v → RightConvergesTo ϑ (fun n ↦ F (g n)) (F v)) ∧
        ∀ h : ℕ → X, (∀ n, h n ∈ P) → ∀ ⦃u⦄, u ∈ E →
          RightConvergesTo ϑ h u → LeftConvergesTo ϑ (fun n ↦ F (h n)) (F u)) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsContravariantContinuous`. -/
@[grind =]
lemma isContravariantContinuous_iff {E P : Set X} {ϑ : X → X → ℝ} {F : X → X} :
    IsContravariantContinuous E P ϑ F ↔
      IsContravariantMap E P F ∧
        (∀ g : ℕ → X, (∀ n, g n ∈ E) → ∀ ⦃v⦄, v ∈ P →
          LeftConvergesTo ϑ g v → RightConvergesTo ϑ (fun n ↦ F (g n)) (F v)) ∧
        ∀ h : ℕ → X, (∀ n, h n ∈ P) → ∀ ⦃u⦄, u ∈ E →
          RightConvergesTo ϑ h u → LeftConvergesTo ϑ (fun n ↦ F (h n)) (F u) := Iff.rfl

/-- Underlying contravariant map property of a contravariantly continuous mapping. -/
lemma IsContravariantContinuous.isContravariantMap {E P : Set X} {ϑ : X → X → ℝ} {F : X → X}
    (hF : IsContravariantContinuous E P ϑ F) : IsContravariantMap E P F := hF.1

/-- Duality of contravariant continuity under `Function.swap ϑ`. -/
theorem IsContravariantContinuous.dual {E P : Set X} {ϑ : X → X → ℝ} {F : X → X}
    (hF : IsContravariantContinuous E P ϑ F) :
    IsContravariantContinuous P E (Function.swap ϑ) F := by
  refine ⟨hF.1.dual, fun h hh u hu hlim ↦ ?_, fun g hg v hv hlim ↦ ?_⟩
  · rw [leftConvergesTo_swap_iff] at hlim; rw [rightConvergesTo_swap_iff]; exact hF.2.2 h hh hu hlim
  · rw [rightConvergesTo_swap_iff] at hlim; rw [leftConvergesTo_swap_iff]; exact hF.2.1 g hg hv hlim

/-- On a metric space $(X, \mathrm{dist})$ over $(\mathrm{univ}, \mathrm{univ})$, contravariant
continuity coincides with standard topological continuity `Continuous F`. -/
theorem isContravariantContinuous_univ_dist_iff [MetricSpace X] {F : X → X} :
    IsContravariantContinuous Set.univ Set.univ (dist : X → X → ℝ) F ↔ Continuous F := by
  refine ⟨fun hF ↦ continuous_iff_seqContinuous.mpr fun g v hgv ↦ ?_, fun hF ↦ ?_⟩
  · exact rightConvergesTo_dist_iff.mp
      (hF.2.1 g (fun _ ↦ mem_univ _) (mem_univ v) (leftConvergesTo_dist_iff.mpr hgv))
  · refine ⟨⟨mapsTo_univ _ _, mapsTo_univ _ _⟩, fun g _ v _ hgv ↦ ?_, fun h _ u _ hhu ↦ ?_⟩
    · exact rightConvergesTo_dist_iff.mpr ((hF.tendsto v).comp (leftConvergesTo_dist_iff.mp hgv))
    · exact leftConvergesTo_dist_iff.mpr ((hF.tendsto u).comp (rightConvergesTo_dist_iff.mp hhu))

/-- A mapping $F : X \to X$ is *Picard-continuous* on $(E, P, \vartheta)$ if for every $g \in E$
and $h \in P$, left convergence $\vartheta(F^{[n]}(g), h) \to 0$ implies
$\vartheta(F(F^{[n]}(g)), F(h)) \to 0$. -/
@[expose]
def IsPicardContinuous (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) : Prop :=
  ∀ ⦃g⦄, g ∈ E → ∀ ⦃h⦄, h ∈ P →
    LeftConvergesTo ϑ (fun n ↦ F^[n] g) h → LeftConvergesTo ϑ (fun n ↦ F (F^[n] g)) (F h)

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsPicardContinuous`. -/
lemma isPicardContinuous_def (E P : Set X) (ϑ : X → X → ℝ) (F : X → X) :
    IsPicardContinuous E P ϑ F =
      (∀ ⦃g⦄, g ∈ E → ∀ ⦃h⦄, h ∈ P →
        LeftConvergesTo ϑ (fun n ↦ F^[n] g) h →
          LeftConvergesTo ϑ (fun n ↦ F (F^[n] g)) (F h)) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsPicardContinuous`. -/
@[grind =]
lemma isPicardContinuous_iff {E P : Set X} {ϑ : X → X → ℝ} {F : X → X} :
    IsPicardContinuous E P ϑ F ↔
      ∀ ⦃g⦄, g ∈ E → ∀ ⦃h⦄, h ∈ P →
        LeftConvergesTo ϑ (fun n ↦ F^[n] g) h →
          LeftConvergesTo ϑ (fun n ↦ F (F^[n] g)) (F h) := Iff.rfl

/-- Every covariantly continuous mapping on $(E, P, \vartheta)$ is Picard-continuous. -/
theorem IsCovariantContinuous.isPicardContinuous {E P : Set X} {ϑ : X → X → ℝ} {F : X → X}
    (hF : IsCovariantContinuous E P ϑ F) : IsPicardContinuous E P ϑ F :=
  fun _ hg _ hh hlim ↦ hF.2.1 (fun n ↦ F^[n] _) (fun n ↦ (hF.1.1.iterate n) hg) hh hlim

/-- If $F$ is a covariant, Picard-continuous map on a bipolar metric space $(E, P, \vartheta)$ and
a Picard orbit $(F^{[n]}(g_0))_{n \in \mathbb{N}}$ starting at $g_0 \in E$ left-converges to a
central point $u \in E \cap P$, then $u$ is a fixed point of $F$. -/
theorem IsBipolarMetric.isFixedPt_of_isPicardContinuous {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {F : X → X} {g₀ u : X} (hcov : IsCovariantMap E P F)
    (hpic : IsPicardContinuous E P ϑ F) (hg₀ : g₀ ∈ E) (hu : u ∈ E ∩ P)
    (hlim : LeftConvergesTo ϑ (fun n ↦ F^[n] g₀) u) : Function.IsFixedPt F u := by
  have hshift : LeftConvergesTo ϑ (fun n ↦ F (F^[n] g₀)) u := by
    simpa only [Function.iterate_succ_apply'] using hlim.shift 1
  have himg : LeftConvergesTo ϑ (fun n ↦ F (F^[n] g₀)) (F u) := hpic hg₀ hu.2 hlim
  have hmem : ∀ n, F (F^[n] g₀) ∈ E := fun n ↦ hcov.1 ((hcov.1.iterate n) hg₀)
  exact (hϑ.eq_of_leftConvergesTo_central hmem hu (hcov.2 hu.2) hshift himg).symm

/-- If $F$ is contravariantly continuous on a bipolar metric space $(E, P, \vartheta)$ and the
alternating Picard bisequence $(F^{[2n]}(g_0), F^{[2n+1]}(g_0))$ starting at $g_0 \in E$
biconverges to $u \in E \cap P$, then $u$ is a fixed point of $F$. -/
theorem IsBipolarMetric.isFixedPt_of_isContravariantContinuous {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {F : X → X} {g₀ u : X}
    (hcont : IsContravariantContinuous E P ϑ F) (hg₀ : g₀ ∈ E) (hu : u ∈ E ∩ P)
    (hbi : BiconvergesTo E P ϑ (fun n ↦ F^[2 * n] g₀) (fun n ↦ F^[2 * n + 1] g₀) u) :
    Function.IsFixedPt F u := by
  have himg : RightConvergesTo ϑ (fun n ↦ F^[2 * n + 1] g₀) (F u) := by
    simpa only [Function.iterate_succ_apply'] using
      hcont.2.1 (fun n ↦ F^[2 * n] g₀) (hcont.1.mem_left_even hg₀) hu.2 hbi.leftConvergesTo
  exact (hϑ.eq_of_rightConvergesTo_central (hcont.1.mem_right_odd hg₀) hu (hcont.1.2 hu.2)
    hbi.rightConvergesTo himg).symm

end MapsAndContinuity

/-! ### Discontinuous Picard-Continuous Separating Witness on $[0, 1]$ -/

/-- Discontinuous step map on $\mathbb{R}$ sending $1 \mapsto \frac{1}{3}$ and all $x \ne 1$ to
$0$, witnessing that Picard-continuity is strictly weaker than covariant sequential continuity on
$([0, 1], [0, 1], \mathrm{dist})$. -/
@[expose]
noncomputable def picardDiscontStep (x : ℝ) : ℝ := if x = 1 then 1 / 3 else 0

/-- Definitional unfolding of `PaperLib.BipolarMetric.picardDiscontStep`. -/
lemma picardDiscontStep_def (x : ℝ) : picardDiscontStep x = if x = 1 then 1 / 3 else 0 := rfl

/-- Pointwise evaluation of `PaperLib.BipolarMetric.picardDiscontStep`. -/
@[simp, grind =]
lemma picardDiscontStep_apply (x : ℝ) : picardDiscontStep x = if x = 1 then 1 / 3 else 0 := rfl

/-- Every iterate of `picardDiscontStep` of order $n + 2$ vanishes identically. -/
private lemma picardDiscontStep_iterate_add_two (x : ℝ) (n : ℕ) :
    picardDiscontStep^[n + 2] x = 0 := by
  have hne : picardDiscontStep x ≠ 1 := by
    simp only [picardDiscontStep_apply]; split_ifs <;> norm_num
  induction n with
  | zero =>
    rw [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_one, picardDiscontStep_apply,
      ite_eq_right hne]
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply', ih]
    norm_num [picardDiscontStep_apply]

/-- `PaperLib.BipolarMetric.picardDiscontStep` is covariant on $([0, 1], [0, 1])$. -/
theorem isCovariantMap_picardDiscontStep :
    IsCovariantMap (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) picardDiscontStep := by
  have hmaps : MapsTo picardDiscontStep (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
    intro x _; simp only [picardDiscontStep_apply, mem_Icc]; split_ifs <;> norm_num
  exact ⟨hmaps, hmaps⟩

/-- `PaperLib.BipolarMetric.picardDiscontStep` is Picard-continuous on
$([0, 1], [0, 1], \mathrm{dist})$. -/
theorem isPicardContinuous_picardDiscontStep :
    IsPicardContinuous (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) dist picardDiscontStep := by
  intro g _ h _ hlim
  have hshift : Tendsto (fun n ↦ picardDiscontStep^[n + 2] g) atTop (nhds h) :=
    leftConvergesTo_dist_iff.mp (hlim.shift 2)
  have hzero : Tendsto (fun n ↦ picardDiscontStep^[n + 2] g) atTop (nhds 0) := by
    simpa only [picardDiscontStep_iterate_add_two] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hh0 : h = 0 := tendsto_nhds_unique hshift hzero
  subst hh0
  rw [leftConvergesTo_dist_iff]
  have hev : ∀ᶠ n in atTop, picardDiscontStep (picardDiscontStep^[n] g) = picardDiscontStep 0 := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep : picardDiscontStep (picardDiscontStep^[k + 1] g) =
        picardDiscontStep^[k + 2] g :=
      (Function.iterate_succ_apply' picardDiscontStep (k + 1) g).symm
    rw [hstep, picardDiscontStep_iterate_add_two]
    norm_num [picardDiscontStep_apply]
  exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)

/-- `PaperLib.BipolarMetric.picardDiscontStep` is not covariantly continuous on
$([0, 1], [0, 1], \mathrm{dist})$. -/
theorem not_isCovariantContinuous_picardDiscontStep :
    ¬ IsCovariantContinuous (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) dist picardDiscontStep := by
  intro hcont
  let g : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hg_mem : ∀ n, g n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hg_ne : ∀ n, g n ≠ 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [g]; linarith
  have hg_lim : LeftConvergesTo dist g 1 := by
    rw [leftConvergesTo_dist_iff, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hsub : g n - 1 = -(1 / ((n : ℝ) + 2)) := by dsimp only [g]; ring
    rw [Real.dist_eq, hsub, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc
      1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
        one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 2)
      _ < ε := by
        rw [div_lt_iff₀ hN_pos]
        have hmul := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (N : ℝ) + 2)
        linarith
  have himg :=
    leftConvergesTo_dist_iff.mp (hcont.2.1 g hg_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hg_lim)
  have himg0 : Tendsto (fun n ↦ picardDiscontStep (g n)) atTop (nhds 0) := by
    have heq : (fun n ↦ picardDiscontStep (g n)) = fun _ ↦ (0 : ℝ) := by
      ext n; simp [picardDiscontStep_apply, hg_ne n]
    rw [heq]; exact tendsto_const_nhds
  have hcontra : picardDiscontStep 1 = 0 := tendsto_nhds_unique himg himg0
  norm_num [picardDiscontStep_apply] at hcontra

/-- Separating witness: there exists a covariant self-map on $([0, 1], [0, 1], \mathrm{dist})$ that
is Picard-continuous but not covariantly continuous. -/
theorem exists_isPicardContinuous_not_isCovariantContinuous :
    ∃ F : ℝ → ℝ,
      IsCovariantMap (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) F ∧
        IsPicardContinuous (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) dist F ∧
        ¬ IsCovariantContinuous (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) dist F :=
  ⟨picardDiscontStep, isCovariantMap_picardDiscontStep, isPicardContinuous_picardDiscontStep,
    not_isCovariantContinuous_picardDiscontStep⟩

/-! ### Quantitative Geometric-Decay Cauchy Bisequence Criteria -/

section CauchyCriteria

variable {X : Type*}

/-- Quantitative left-ahead geometric tail bound in a bipolar metric space: if
$\vartheta(g_n, h_{n+1}) \le C_1 r^n$ and $\vartheta(g_n, h_n) \le C_2 r^n$ with $r \in [0, 1)$,
then $\vartheta(g_{n+k}, h_n) \le \frac{C_1 + 2 C_2}{1 - r} r^n$ for all $n, k \in \mathbb{N}$. -/
theorem IsBipolarMetric.geom_decay_left_add_le {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    {r C₁ C₂ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ n, ϑ (g n) (h (n + 1)) ≤ C₁ * r ^ n)
    (hdiag : ∀ n, ϑ (g n) (h n) ≤ C₂ * r ^ n) (n k : ℕ) :
    ϑ (g (n + k)) (h n) ≤ (C₁ + 2 * C₂) / (1 - r) * r ^ n := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
  let K : ℝ := (C₁ + 2 * C₂) / (1 - r)
  change ϑ (g (n + k)) (h n) ≤ K * r ^ n
  induction k generalizing n with
  | zero =>
    have hCK : C₂ ≤ K := by rw [le_div_iff₀ h1mr]; nlinarith
    exact (hdiag n).trans (mul_le_mul_of_nonneg_right hCK (pow_nonneg hr₀ n))
  | succ k ih =>
    have hrew : n + (k + 1) = (n + 1) + k := by omega
    rw [hrew]
    have hq := hϑ.quad_ineq (hbi.left_mem (n + 1 + k)) (hbi.left_mem n)
      (hbi.right_mem (n + 1)) (hbi.right_mem n)
    have hih := ih (n + 1); have hst := hstep n; have hdg := hdiag n
    have hK_id : (1 - r) * K = C₁ + 2 * C₂ := mul_div_cancel₀ _ h1mr.ne'
    have hcoef : K * r + C₁ + C₂ ≤ K := by nlinarith
    have hpow : K * r ^ (n + 1) + C₁ * r ^ n + C₂ * r ^ n = (K * r + C₁ + C₂) * r ^ n := by
      rw [pow_succ]; ring
    calc
      ϑ (g (n + 1 + k)) (h n)
        ≤ ϑ (g (n + 1 + k)) (h (n + 1)) + ϑ (g n) (h (n + 1)) + ϑ (g n) (h n) := hq
      _ ≤ K * r ^ (n + 1) + C₁ * r ^ n + C₂ * r ^ n := by linarith
      _ = (K * r + C₁ + C₂) * r ^ n := hpow
      _ ≤ K * r ^ n := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr₀ n)

/-- Quantitative right-ahead geometric tail bound in a bipolar metric space: if
$\vartheta(g_n, h_{n+1}) \le C_1 r^n$ and $\vartheta(g_n, h_n) \le C_2 r^n$ with $r \in [0, 1)$,
then $\vartheta(g_n, h_{n+k}) \le \frac{C_1 + 2 C_2}{1 - r} r^n$ for all $n, k \in \mathbb{N}$. -/
theorem IsBipolarMetric.geom_decay_right_add_le {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    {r C₁ C₂ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ n, ϑ (g n) (h (n + 1)) ≤ C₁ * r ^ n)
    (hdiag : ∀ n, ϑ (g n) (h n) ≤ C₂ * r ^ n) (n k : ℕ) :
    ϑ (g n) (h (n + k)) ≤ (C₁ + 2 * C₂) / (1 - r) * r ^ n := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
  let K : ℝ := (C₁ + 2 * C₂) / (1 - r)
  change ϑ (g n) (h (n + k)) ≤ K * r ^ n
  induction k generalizing n with
  | zero =>
    have hCK : C₂ ≤ K := by rw [le_div_iff₀ h1mr]; nlinarith
    exact (hdiag n).trans (mul_le_mul_of_nonneg_right hCK (pow_nonneg hr₀ n))
  | succ k ih =>
    have hrew : n + (k + 1) = (n + 1) + k := by omega
    rw [hrew]
    have hq := hϑ.quad_ineq (hbi.left_mem n) (hbi.left_mem (n + 1))
      (hbi.right_mem (n + 1)) (hbi.right_mem (n + 1 + k))
    have hih := ih (n + 1); have hst := hstep n
    have hdg : ϑ (g (n + 1)) (h (n + 1)) ≤ C₂ * r ^ n :=
      (hdiag (n + 1)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁.le (Nat.le_succ n)) hC₂)
    have hK_id : (1 - r) * K = C₁ + 2 * C₂ := mul_div_cancel₀ _ h1mr.ne'
    have hcoef : C₁ + C₂ + K * r ≤ K := by nlinarith
    have hpow : C₁ * r ^ n + C₂ * r ^ n + K * r ^ (n + 1) = (C₁ + C₂ + K * r) * r ^ n := by
      rw [pow_succ]; ring
    calc
      ϑ (g n) (h (n + 1 + k))
        ≤ ϑ (g n) (h (n + 1)) + ϑ (g (n + 1)) (h (n + 1)) + ϑ (g (n + 1)) (h (n + 1 + k)) := hq
      _ ≤ C₁ * r ^ n + C₂ * r ^ n + K * r ^ (n + 1) := by linarith
      _ = (C₁ + C₂ + K * r) * r ^ n := hpow
      _ ≤ K * r ^ n := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr₀ n)

/-- Covariant geometric-decay Cauchy criterion: if a bisequence $(g, h)$ on $(E, P)$ satisfies
$\vartheta(g_n, h_{n+1}) \le C_1 r^n$ and $\vartheta(g_n, h_n) \le C_2 r^n$ with $r \in [0, 1)$,
then $(g, h)$ is a Cauchy bisequence. -/
theorem IsBipolarMetric.isCauchyBiseq_of_geom_decay {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    {r C₁ C₂ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ n, ϑ (g n) (h (n + 1)) ≤ C₁ * r ^ n)
    (hdiag : ∀ n, ϑ (g n) (h n) ≤ C₂ * r ^ n) : IsCauchyBiseq ϑ g h := by
  rw [isCauchyBiseq_iff]
  intro ε hε
  let K : ℝ := (C₁ + 2 * C₂) / (1 - r)
  have hK_nonneg : 0 ≤ K := div_nonneg (by linarith) (sub_nonneg.mpr hr₁.le)
  have hlim : Tendsto (fun N ↦ K * r ^ N) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hKN : K * r ^ N < ε := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nonneg (pow_nonneg hr₀ N))] at hdist
    exact hdist
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    calc
      ϑ (g (m + k)) (h m) ≤ K * r ^ m :=
        hϑ.geom_decay_left_add_le hbi hr₀ hr₁ hC₁ hC₂ hstep hdiag m k
      _ ≤ K * r ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁.le hm) hK_nonneg
      _ < ε := hKN
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    calc
      ϑ (g n) (h (n + k)) ≤ K * r ^ n :=
        hϑ.geom_decay_right_add_le hbi hr₀ hr₁ hC₁ hC₂ hstep hdiag n k
      _ ≤ K * r ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁.le hn) hK_nonneg
      _ < ε := hKN

/-- Contravariant geometric-decay Cauchy criterion: if a bisequence $(g, h)$ on $(E, P)$ satisfies
$\vartheta(g_{n+1}, h_n) \le C_1 r^{2n+1}$ and $\vartheta(g_n, h_n) \le C_2 r^{2n}$ with
$r \in [0, 1)$, then $(g, h)$ is a Cauchy bisequence. -/
theorem IsBipolarMetric.isCauchyBiseq_of_contravariant_geom_decay {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {g h : ℕ → X} (hbi : IsBiseq E P g h)
    {r C₁ C₂ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ n, ϑ (g (n + 1)) (h n) ≤ C₁ * r ^ (2 * n + 1))
    (hdiag : ∀ n, ϑ (g n) (h n) ≤ C₂ * r ^ (2 * n)) : IsCauchyBiseq ϑ g h := by
  refine isCauchyBiseq_swap_iff.mp
    (hϑ.dual.isCauchyBiseq_of_geom_decay hbi.dual (sq_nonneg r)
      (pow_lt_one₀ hr₀ hr₁ (by norm_num)) (mul_nonneg hC₁ hr₀) hC₂ ?_ ?_)
  · intro n; dsimp only [Function.swap]
    exact (hstep n).trans_eq (by rw [pow_succ, pow_mul]; ring)
  · intro n; dsimp only [Function.swap]
    exact (hdiag n).trans_eq (by rw [pow_mul])

/-- Central step geometric-decay Cauchy criterion: if a central sequence $z_n \in E \cap P$
satisfies $\vartheta(z_n, z_{n+1}) \le C r^n$ with $r \in [0, 1)$, then $(z, z)$ is a Cauchy
bisequence. -/
theorem IsBipolarMetric.isCauchyBiseq_diag_of_step_geom_decay {E P : Set X} {ϑ : X → X → ℝ}
    (hϑ : IsBipolarMetric E P ϑ) {z : ℕ → X} (hz : ∀ n, z n ∈ E ∩ P)
    {r C : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ n, ϑ (z n) (z (n + 1)) ≤ C * r ^ n) : IsCauchyBiseq ϑ z z :=
  hϑ.isCauchyBiseq_of_geom_decay (isBiseq_iff.mpr ⟨fun n ↦ (hz n).1, fun n ↦ (hz n).2⟩)
    hr₀ hr₁ hC le_rfl hstep fun n ↦ by simp [hϑ.self_central (hz n)]

end CauchyCriteria

/-! ### Mutlu–Gürdal Covariant and Contravariant Banach Contractions -/

section BanachContractions

variable {X : Type*}

/-- A map $F : X \to X$ is a *covariant Banach contraction* with constant $k$ on $(E, P, \vartheta)$
if $k \in [0, 1)$, $F$ is covariant on $(E, P)$, and $\vartheta(F(e), F(f)) \le k \vartheta(e, f)$
for all $e \in E$ and $f \in P$. -/
@[expose]
def IsCovariantBanachContraction (E P : Set X) (ϑ : X → X → ℝ) (k : ℝ) (F : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ IsCovariantMap E P F ∧ ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ (F e) (F f) ≤ k * ϑ e f

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsCovariantBanachContraction`. -/
lemma isCovariantBanachContraction_def (E P : Set X) (ϑ : X → X → ℝ) (k : ℝ) (F : X → X) :
    IsCovariantBanachContraction E P ϑ k F =
      (0 ≤ k ∧ k < 1 ∧ IsCovariantMap E P F ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ (F e) (F f) ≤ k * ϑ e f) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsCovariantBanachContraction`. -/
@[grind =]
lemma isCovariantBanachContraction_iff {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ} {F : X → X} :
    IsCovariantBanachContraction E P ϑ k F ↔
      0 ≤ k ∧ k < 1 ∧ IsCovariantMap E P F ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ (F e) (F f) ≤ k * ϑ e f := Iff.rfl

/-- Underlying covariant map property of a covariant Banach contraction. -/
lemma IsCovariantBanachContraction.isCovariantMap {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ}
    {F : X → X} (hF : IsCovariantBanachContraction E P ϑ k F) : IsCovariantMap E P F := hF.2.2.1

/-- Duality of covariant Banach contractions under `Function.swap ϑ`. -/
theorem IsCovariantBanachContraction.dual {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ} {F : X → X}
    (hF : IsCovariantBanachContraction E P ϑ k F) :
    IsCovariantBanachContraction P E (Function.swap ϑ) k F :=
  ⟨hF.1, hF.2.1, hF.2.2.1.dual, fun _ he _ hf ↦ hF.2.2.2 hf he⟩

/-- Every covariant Banach contraction on a bipolar metric space $(E, P, \vartheta)$ is
covariantly continuous. -/
theorem IsCovariantBanachContraction.isCovariantContinuous {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsCovariantBanachContraction E P ϑ k F) : IsCovariantContinuous E P ϑ F := by
  refine ⟨hF.isCovariantMap, fun g hg v hv hlim ↦ ?_, fun h hh u hu hlim ↦ ?_⟩
  · rw [leftConvergesTo_iff] at hlim ⊢
    exact squeeze_zero (fun n ↦ hϑ.nonneg (hF.isCovariantMap.1 (hg n)) (hF.isCovariantMap.2 hv))
      (fun n ↦ hF.2.2.2 (hg n) hv) (by simpa using tendsto_const_nhds.mul hlim)
  · rw [rightConvergesTo_iff] at hlim ⊢
    exact squeeze_zero (fun n ↦ hϑ.nonneg (hF.isCovariantMap.1 hu) (hF.isCovariantMap.2 (hh n)))
      (fun n ↦ hF.2.2.2 hu (hh n)) (by simpa using tendsto_const_nhds.mul hlim)

/-- Any left fixed point $e \in E$ and right fixed point $f \in P$ of a covariant Banach contraction
must coincide. -/
theorem IsCovariantBanachContraction.eq_of_isFixedPt_left_right {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsCovariantBanachContraction E P ϑ k F) {e f : X} (he : e ∈ E) (hf : f ∈ P)
    (hfix_e : Function.IsFixedPt F e) (hfix_f : Function.IsFixedPt F f) : e = f := by
  have hle : ϑ e f ≤ k * ϑ e f := by simpa [hfix_e.eq, hfix_f.eq] using hF.2.2.2 he hf
  have hnn : 0 ≤ ϑ e f := hϑ.nonneg he hf
  have hk1 : k < 1 := hF.2.1
  exact (hϑ.eq_zero_iff he hf).mp (by nlinarith)

/-- Any central fixed point $u \in E \cap P$ of a covariant Banach contraction equals every fixed
point $w \in E \cup P$. -/
theorem IsCovariantBanachContraction.eq_of_isFixedPt_central {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsCovariantBanachContraction E P ϑ k F) {u w : X} (hu : u ∈ E ∩ P) (hw : w ∈ E ∪ P)
    (hfix_u : Function.IsFixedPt F u) (hfix_w : Function.IsFixedPt F w) : w = u := by
  rcases hw with hwE | hwP
  · exact hF.eq_of_isFixedPt_left_right hϑ hwE hu.2 hfix_w hfix_u
  · exact (hF.eq_of_isFixedPt_left_right hϑ hu.1 hwP hfix_u hfix_w).symm

/-- Iterated contraction bound for a covariant Banach contraction. -/
private lemma iterate_le_of_isCovariantBanachContraction {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hF : IsCovariantBanachContraction E P ϑ k F) {e f : X}
    (he : e ∈ E) (hf : f ∈ P) (n : ℕ) :
    ϑ (F^[n] e) (F^[n] f) ≤ ϑ e f * k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      ϑ (F (F^[n] e)) (F (F^[n] f))
        ≤ k * ϑ (F^[n] e) (F^[n] f) :=
          hF.2.2.2 ((hF.isCovariantMap.1.iterate n) he) ((hF.isCovariantMap.2.iterate n) hf)
      _ ≤ k * (ϑ e f * k ^ n) := mul_le_mul_of_nonneg_left ih hF.1
      _ = ϑ e f * k ^ (n + 1) := by rw [pow_succ]; ring

/-- Every Picard bisequence $(F^{[n]}(g_0), F^{[n]}(h_0))$ ($g_0 \in E, h_0 \in P$) of a covariant
Banach contraction on a bipolar metric space is a Cauchy bisequence. -/
theorem IsCovariantBanachContraction.isCauchyBiseq_iterate {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsCovariantBanachContraction E P ϑ k F) {g₀ h₀ : X} (hg₀ : g₀ ∈ E) (hh₀ : h₀ ∈ P) :
    IsCauchyBiseq ϑ (fun n ↦ F^[n] g₀) (fun n ↦ F^[n] h₀) := by
  refine hϑ.isCauchyBiseq_of_geom_decay (hF.isCovariantMap.isBiseq_iterate hg₀ hh₀)
    hF.1 hF.2.1 (hϑ.nonneg hg₀ (hF.isCovariantMap.2 hh₀)) (hϑ.nonneg hg₀ hh₀)
    (fun n ↦ by
      rw [Function.iterate_succ, Function.comp_apply]
      exact iterate_le_of_isCovariantBanachContraction hF hg₀ (hF.isCovariantMap.2 hh₀) n)
    (fun n ↦ iterate_le_of_isCovariantBanachContraction hF hg₀ hh₀ n)

/-- **Mutlu–Gürdal Covariant Banach Fixed-Point Theorem**: on a complete bipolar metric space
$(E, P, \vartheta)$, every covariant Banach contraction $F$ admits a unique fixed point
$u \in E \cup P$; moreover $u \in E \cap P$, and for all $g_0 \in E$ and $h_0 \in P$ the Picard
bisequence $(F^{[n]}(g_0), F^{[n]}(h_0))$ biconverges to $u$. -/
theorem IsCovariantBanachContraction.exists_fixedPt {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ}
    {F : X → X} (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsCovariantBanachContraction E P ϑ k F) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
      (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      ∀ ⦃g₀⦄, g₀ ∈ E → ∀ ⦃h₀⦄, h₀ ∈ P →
        BiconvergesTo E P ϑ (fun n ↦ F^[n] g₀) (fun n ↦ F^[n] h₀) u := by
  rcases hϑ.left_nonempty with ⟨g₁, hg₁⟩
  rcases hϑ.right_nonempty with ⟨h₁, hh₁⟩
  rcases isComplete_iff.mp hcomp (fun n ↦ F^[n] g₁) (fun n ↦ F^[n] h₁)
    (hF.isCovariantMap.isBiseq_iterate hg₁ hh₁)
    (hF.isCauchyBiseq_iterate hϑ hg₁ hh₁) with ⟨u, hu_conv⟩
  have hu_mem : u ∈ E ∩ P := hu_conv.mem_inter
  have hu_fix : Function.IsFixedPt F u :=
    hϑ.isFixedPt_of_isPicardContinuous hF.isCovariantMap
      (hF.isCovariantContinuous hϑ).isPicardContinuous hg₁ hu_mem hu_conv.leftConvergesTo
  have hu_uniq : ∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u :=
    fun w hw hfw ↦ hF.eq_of_isFixedPt_central hϑ hu_mem hw hu_fix hfw
  refine ⟨u, hu_mem, hu_fix, hu_uniq, fun g₀ hg₀ h₀ hh₀ ↦ ?_⟩
  rcases isComplete_iff.mp hcomp (fun n ↦ F^[n] g₀) (fun n ↦ F^[n] h₀)
    (hF.isCovariantMap.isBiseq_iterate hg₀ hh₀)
    (hF.isCauchyBiseq_iterate hϑ hg₀ hh₀) with ⟨u', hu'_conv⟩
  have hu'_fix : Function.IsFixedPt F u' :=
    hϑ.isFixedPt_of_isPicardContinuous hF.isCovariantMap
      (hF.isCovariantContinuous hϑ).isPicardContinuous hg₀ hu'_conv.mem_inter
      hu'_conv.leftConvergesTo
  have heq : u' = u := hu_uniq u' (Or.inl hu'_conv.mem_inter.1) hu'_fix
  exact heq ▸ hu'_conv

/-- Global uniqueness of fixed points on $E \cup P$ for a covariant Banach contraction on a
complete bipolar metric space. -/
theorem IsCovariantBanachContraction.eq_of_isFixedPt {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ}
    {F : X → X} (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsCovariantBanachContraction E P ϑ k F) {z₁ z₂ : X} (hz₁ : z₁ ∈ E ∪ P)
    (hz₂ : z₂ ∈ E ∪ P) (hfix₁ : Function.IsFixedPt F z₁) (hfix₂ : Function.IsFixedPt F z₂) :
    z₁ = z₂ := by
  rcases hF.exists_fixedPt hϑ hcomp with ⟨u, _, _, huniq, _⟩
  exact (huniq z₁ hz₁ hfix₁).trans (huniq z₂ hz₂ hfix₂).symm

/-- A map $F : X \to X$ is a *contravariant Banach contraction* with constant $k$ on
$(E, P, \vartheta)$ if $k \in [0, 1)$, $F$ is contravariant on $(E, P)$, and
$\vartheta(F(f), F(e)) \le k \vartheta(e, f)$ for all $e \in E$ and $f \in P$. -/
@[expose]
def IsContravariantBanachContraction (E P : Set X) (ϑ : X → X → ℝ) (k : ℝ) (F : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ IsContravariantMap E P F ∧
    ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ (F f) (F e) ≤ k * ϑ e f

/-- Definitional unfolding of `PaperLib.BipolarMetric.IsContravariantBanachContraction`. -/
lemma isContravariantBanachContraction_def (E P : Set X) (ϑ : X → X → ℝ) (k : ℝ) (F : X → X) :
    IsContravariantBanachContraction E P ϑ k F =
      (0 ≤ k ∧ k < 1 ∧ IsContravariantMap E P F ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ (F f) (F e) ≤ k * ϑ e f) := rfl

/-- Unfolding characterization of `PaperLib.BipolarMetric.IsContravariantBanachContraction`. -/
@[grind =]
lemma isContravariantBanachContraction_iff {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ} {F : X → X} :
    IsContravariantBanachContraction E P ϑ k F ↔
      0 ≤ k ∧ k < 1 ∧ IsContravariantMap E P F ∧
        ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ P → ϑ (F f) (F e) ≤ k * ϑ e f := Iff.rfl

/-- Underlying contravariant map property of a contravariant Banach contraction. -/
lemma IsContravariantBanachContraction.isContravariantMap {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ}
    {F : X → X} (hF : IsContravariantBanachContraction E P ϑ k F) :
    IsContravariantMap E P F := hF.2.2.1

/-- Duality of contravariant Banach contractions under `Function.swap ϑ`. -/
theorem IsContravariantBanachContraction.dual {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ} {F : X → X}
    (hF : IsContravariantBanachContraction E P ϑ k F) :
    IsContravariantBanachContraction P E (Function.swap ϑ) k F :=
  ⟨hF.1, hF.2.1, hF.2.2.1.dual, fun _ he _ hf ↦ hF.2.2.2 hf he⟩

/-- Every contravariant Banach contraction on a bipolar metric space $(E, P, \vartheta)$ is
contravariantly continuous. -/
theorem IsContravariantBanachContraction.isContravariantContinuous {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsContravariantBanachContraction E P ϑ k F) : IsContravariantContinuous E P ϑ F := by
  refine ⟨hF.isContravariantMap, fun g hg v hv hlim ↦ ?_, fun h hh u hu hlim ↦ ?_⟩
  · rw [leftConvergesTo_iff] at hlim; rw [rightConvergesTo_iff]
    exact squeeze_zero
      (fun n ↦ hϑ.nonneg (hF.isContravariantMap.2 hv) (hF.isContravariantMap.1 (hg n)))
      (fun n ↦ hF.2.2.2 (hg n) hv) (by simpa using tendsto_const_nhds.mul hlim)
  · rw [rightConvergesTo_iff] at hlim; rw [leftConvergesTo_iff]
    exact squeeze_zero
      (fun n ↦ hϑ.nonneg (hF.isContravariantMap.2 (hh n)) (hF.isContravariantMap.1 hu))
      (fun n ↦ hF.2.2.2 hu (hh n)) (by simpa using tendsto_const_nhds.mul hlim)

/-- Global uniqueness of fixed points on $E \cup P$ for a contravariant Banach contraction on any
bipolar metric space $(E, P, \vartheta)$. -/
theorem IsContravariantBanachContraction.eq_of_isFixedPt {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ}
    {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsContravariantBanachContraction E P ϑ k F) {z₁ z₂ : X} (hz₁ : z₁ ∈ E ∪ P)
    (hz₂ : z₂ ∈ E ∪ P) (hfix₁ : Function.IsFixedPt F z₁) (hfix₂ : Function.IsFixedPt F z₂) :
    z₁ = z₂ := by
  have hu₁ : z₁ ∈ E ∩ P := hF.isContravariantMap.fixedPt_mem_inter hz₁ hfix₁
  have hu₂ : z₂ ∈ E ∩ P := hF.isContravariantMap.fixedPt_mem_inter hz₂ hfix₂
  have hle : ϑ z₁ z₂ ≤ k * ϑ z₁ z₂ := by
    calc
      ϑ z₁ z₂ = ϑ (F z₁) (F z₂) := by rw [hfix₁.eq, hfix₂.eq]
      _ ≤ k * ϑ z₂ z₁ := hF.2.2.2 hu₂.1 hu₁.2
      _ = k * ϑ z₁ z₂ := by rw [hϑ.central_symm hu₂ hu₁]
  have hnn : 0 ≤ ϑ z₁ z₂ := hϑ.nonneg hu₁.1 hu₂.2
  have hk1 : k < 1 := hF.2.1
  exact (hϑ.eq_zero_iff hu₁.1 hu₂.2).mp (by nlinarith)

/-- Alternating step and diagonal geometric-decay bounds for a contravariant Banach contraction. -/
private lemma alt_bounds_of_isContravariantBanachContraction {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hF : IsContravariantBanachContraction E P ϑ k F) {g₀ : X}
    (hg₀ : g₀ ∈ E) (n : ℕ) :
    ϑ (F^[2 * n] g₀) (F^[2 * n + 1] g₀) ≤ ϑ g₀ (F g₀) * k ^ (2 * n) ∧
      ϑ (F^[2 * (n + 1)] g₀) (F^[2 * n + 1] g₀) ≤ ϑ g₀ (F g₀) * k ^ (2 * n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    have h1 := hF.2.2.2 hg₀ (hF.isContravariantMap.1 hg₀)
    simpa [Function.iterate_succ_apply', mul_comm] using h1
  | succ n ih =>
    have hp_n : F^[2 * n + 1] g₀ ∈ P := hF.isContravariantMap.mem_right_odd hg₀ n
    have he_succ : F^[2 * (n + 1)] g₀ ∈ E := hF.isContravariantMap.mem_left_even hg₀ (n + 1)
    have hdiag_step : ϑ (F^[2 * (n + 1)] g₀) (F^[2 * (n + 1) + 1] g₀) ≤
        ϑ g₀ (F g₀) * k ^ (2 * (n + 1)) := by
      have heq_l : F (F^[2 * n + 1] g₀) = F^[2 * (n + 1)] g₀ := by
        rw [← Function.iterate_succ_apply' F (2 * n + 1) g₀]; congr 2
      have heq_r : F (F^[2 * (n + 1)] g₀) = F^[2 * (n + 1) + 1] g₀ :=
        (Function.iterate_succ_apply' F (2 * (n + 1)) g₀).symm
      calc
        ϑ (F^[2 * (n + 1)] g₀) (F^[2 * (n + 1) + 1] g₀)
          = ϑ (F (F^[2 * n + 1] g₀)) (F (F^[2 * (n + 1)] g₀)) := by rw [heq_l, heq_r]
        _ ≤ k * ϑ (F^[2 * (n + 1)] g₀) (F^[2 * n + 1] g₀) := hF.2.2.2 he_succ hp_n
        _ ≤ k * (ϑ g₀ (F g₀) * k ^ (2 * n + 1)) := mul_le_mul_of_nonneg_left ih.2 hF.1
        _ = ϑ g₀ (F g₀) * k ^ (2 * (n + 1)) := by
          have hexp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [hexp, pow_succ]; ring
    have hoff_step : ϑ (F^[2 * (n + 2)] g₀) (F^[2 * (n + 1) + 1] g₀) ≤
        ϑ g₀ (F g₀) * k ^ (2 * (n + 1) + 1) := by
      have hp_succ : F^[2 * (n + 1) + 1] g₀ ∈ P :=
        hF.isContravariantMap.mem_right_odd hg₀ (n + 1)
      have heq_l : F (F^[2 * (n + 1) + 1] g₀) = F^[2 * (n + 2)] g₀ := by
        rw [← Function.iterate_succ_apply' F (2 * (n + 1) + 1) g₀]; congr 2
      have heq_r : F (F^[2 * (n + 1)] g₀) = F^[2 * (n + 1) + 1] g₀ :=
        (Function.iterate_succ_apply' F (2 * (n + 1)) g₀).symm
      calc
        ϑ (F^[2 * (n + 2)] g₀) (F^[2 * (n + 1) + 1] g₀)
          = ϑ (F (F^[2 * (n + 1) + 1] g₀)) (F (F^[2 * (n + 1)] g₀)) := by rw [heq_l, heq_r]
        _ ≤ k * ϑ (F^[2 * (n + 1)] g₀) (F^[2 * (n + 1) + 1] g₀) := hF.2.2.2 he_succ hp_succ
        _ ≤ k * (ϑ g₀ (F g₀) * k ^ (2 * (n + 1))) := mul_le_mul_of_nonneg_left hdiag_step hF.1
        _ = ϑ g₀ (F g₀) * k ^ (2 * (n + 1) + 1) := by rw [pow_succ]; ring
    exact ⟨hdiag_step, hoff_step⟩

/-- For any $g_0 \in E$, the alternating Picard bisequence
$(F^{[2n]}(g_0), F^{[2n+1]}(g_0))$ of a contravariant Banach contraction is a Cauchy bisequence. -/
theorem IsContravariantBanachContraction.isCauchyBiseq_alt_left {E P : Set X} {ϑ : X → X → ℝ}
    {k : ℝ} {F : X → X} (hϑ : IsBipolarMetric E P ϑ)
    (hF : IsContravariantBanachContraction E P ϑ k F) {g₀ : X} (hg₀ : g₀ ∈ E) :
    IsCauchyBiseq ϑ (fun n ↦ F^[2 * n] g₀) (fun n ↦ F^[2 * n + 1] g₀) := by
  have hC : 0 ≤ ϑ g₀ (F g₀) := hϑ.nonneg hg₀ (hF.isContravariantMap.1 hg₀)
  exact hϑ.isCauchyBiseq_of_contravariant_geom_decay (hF.isContravariantMap.isBiseq_alt_left hg₀)
    hF.1 hF.2.1 hC hC
    (fun n ↦ (alt_bounds_of_isContravariantBanachContraction hF hg₀ n).2)
    (fun n ↦ (alt_bounds_of_isContravariantBanachContraction hF hg₀ n).1)

/-- **Mutlu–Gürdal Contravariant Banach Fixed-Point Theorem**: on a complete bipolar metric space
$(E, P, \vartheta)$, every contravariant Banach contraction $F$ admits a unique fixed point
$u \in E \cup P$; moreover $u \in E \cap P$, every left-started alternating Picard bisequence
$(F^{[2n]}(g_0), F^{[2n+1]}(g_0))$ ($g_0 \in E$) biconverges to $u$, and every right-started
alternating Picard bisequence $(F^{[2n+1]}(h_0), F^{[2n]}(h_0))$ ($h_0 \in P$) biconverges to
$u$. -/
theorem IsContravariantBanachContraction.exists_fixedPt {E P : Set X} {ϑ : X → X → ℝ} {k : ℝ}
    {F : X → X} (hϑ : IsBipolarMetric E P ϑ) (hcomp : IsComplete E P ϑ)
    (hF : IsContravariantBanachContraction E P ϑ k F) :
    ∃ u ∈ E ∩ P, Function.IsFixedPt F u ∧
      (∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u) ∧
      (∀ ⦃g₀⦄, g₀ ∈ E →
        BiconvergesTo E P ϑ (fun n ↦ F^[2 * n] g₀) (fun n ↦ F^[2 * n + 1] g₀) u) ∧
      ∀ ⦃h₀⦄, h₀ ∈ P →
        BiconvergesTo E P ϑ (fun n ↦ F^[2 * n + 1] h₀) (fun n ↦ F^[2 * n] h₀) u := by
  rcases hϑ.left_nonempty with ⟨g₁, hg₁⟩
  rcases isComplete_iff.mp hcomp (fun n ↦ F^[2 * n] g₁) (fun n ↦ F^[2 * n + 1] g₁)
    (hF.isContravariantMap.isBiseq_alt_left hg₁)
    (hF.isCauchyBiseq_alt_left hϑ hg₁) with ⟨u, hu_conv⟩
  have hu_mem : u ∈ E ∩ P := hu_conv.mem_inter
  have hu_fix : Function.IsFixedPt F u :=
    hϑ.isFixedPt_of_isContravariantContinuous (hF.isContravariantContinuous hϑ) hg₁ hu_mem hu_conv
  have hu_uniq : ∀ w ∈ E ∪ P, Function.IsFixedPt F w → w = u :=
    fun w hw hfw ↦ hF.eq_of_isFixedPt hϑ hw (Or.inl hu_mem.1) hfw hu_fix
  refine ⟨u, hu_mem, hu_fix, hu_uniq, fun g₀ hg₀ ↦ ?_, fun h₀ hh₀ ↦ ?_⟩
  · rcases isComplete_iff.mp hcomp (fun n ↦ F^[2 * n] g₀) (fun n ↦ F^[2 * n + 1] g₀)
      (hF.isContravariantMap.isBiseq_alt_left hg₀)
      (hF.isCauchyBiseq_alt_left hϑ hg₀) with ⟨u', hu'_conv⟩
    have hu'_fix : Function.IsFixedPt F u' :=
      hϑ.isFixedPt_of_isContravariantContinuous (hF.isContravariantContinuous hϑ)
        hg₀ hu'_conv.mem_inter hu'_conv
    exact hu_uniq u' (Or.inl hu'_conv.mem_inter.1) hu'_fix ▸ hu'_conv
  · rcases isComplete_iff.mp hcomp.dual (fun n ↦ F^[2 * n] h₀) (fun n ↦ F^[2 * n + 1] h₀)
      (hF.dual.isContravariantMap.isBiseq_alt_left hh₀)
      (hF.dual.isCauchyBiseq_alt_left hϑ.dual hh₀) with ⟨u', hu'_conv⟩
    have hu'_fix : Function.IsFixedPt F u' :=
      hϑ.dual.isFixedPt_of_isContravariantContinuous (hF.dual.isContravariantContinuous hϑ.dual)
        hh₀ hu'_conv.mem_inter hu'_conv
    have heq : u' = u := hu_uniq u' (Or.inr hu'_conv.mem_inter.1) hu'_fix
    exact biconvergesTo_swap_iff.mp (heq ▸ hu'_conv)

end BanachContractions

/-! ### Concrete Asymmetric Banach Contraction Instantiations -/

/-- The map $x \mapsto x / 3$ is a covariant Banach contraction with constant $k = \frac{1}{3}$ on
the asymmetric bipolar metric space $((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$. -/
theorem isCovariantBanachContraction_asymBipolarDist_div_three :
    IsCovariantBanachContraction (Set.Iic 0) (Set.Ici 0) asymBipolarDist (1 / 3)
      (fun x : ℝ ↦ x / 3) := by
  refine ⟨by norm_num, by norm_num, ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩, fun e he f hf ↦ ?_⟩
  · exact mem_Iic.mpr (by linarith [mem_Iic.mp he])
  · exact mem_Ici.mpr (by linarith [mem_Ici.mp hf])
  · simp only [asymBipolarDist_apply]; linarith

/-- Concrete instantiation of `IsCovariantBanachContraction.exists_fixedPt` for $x \mapsto x / 3$
on $((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$. -/
theorem exists_fixedPt_asymBipolarDist_div_three :
    ∃ u ∈ Set.Iic (0 : ℝ) ∩ Set.Ici 0,
      Function.IsFixedPt (fun x : ℝ ↦ x / 3) u ∧
        (∀ w ∈ Set.Iic (0 : ℝ) ∪ Set.Ici 0, Function.IsFixedPt (fun x : ℝ ↦ x / 3) w → w = u) ∧
        ∀ ⦃g₀⦄, g₀ ∈ Set.Iic (0 : ℝ) → ∀ ⦃h₀⦄, h₀ ∈ Set.Ici (0 : ℝ) →
          BiconvergesTo (Set.Iic 0) (Set.Ici 0) asymBipolarDist
            (fun n ↦ (fun x : ℝ ↦ x / 3)^[n] g₀) (fun n ↦ (fun x : ℝ ↦ x / 3)^[n] h₀) u :=
  isCovariantBanachContraction_asymBipolarDist_div_three.exists_fixedPt
    isBipolarMetric_asymBipolarDist isComplete_asymBipolarDist

/-- The map $x \mapsto -x / 3$ is a contravariant Banach contraction with constant
$k = \frac{2}{3}$ on the asymmetric bipolar metric space
$((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$. -/
theorem isContravariantBanachContraction_asymBipolarDist_neg_div_three :
    IsContravariantBanachContraction (Set.Iic 0) (Set.Ici 0) asymBipolarDist (2 / 3)
      (fun x : ℝ ↦ -x / 3) := by
  refine ⟨by norm_num, by norm_num, ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩, fun e he f hf ↦ ?_⟩
  · exact mem_Ici.mpr (by linarith [mem_Iic.mp he])
  · exact mem_Iic.mpr (by linarith [mem_Ici.mp hf])
  · have hf' : 0 ≤ f := mem_Ici.mp hf; simp only [asymBipolarDist_apply]; linarith

/-- Concrete instantiation of `IsContravariantBanachContraction.exists_fixedPt` for
$x \mapsto -x / 3$ on $((-\infty, 0], [0, \infty), \mathrm{asymBipolarDist})$. -/
theorem exists_fixedPt_asymBipolarDist_neg_div_three :
    ∃ u ∈ Set.Iic (0 : ℝ) ∩ Set.Ici 0,
      Function.IsFixedPt (fun x : ℝ ↦ -x / 3) u ∧
        (∀ w ∈ Set.Iic (0 : ℝ) ∪ Set.Ici 0, Function.IsFixedPt (fun x : ℝ ↦ -x / 3) w → w = u) ∧
        (∀ ⦃g₀⦄, g₀ ∈ Set.Iic (0 : ℝ) →
          BiconvergesTo (Set.Iic 0) (Set.Ici 0) asymBipolarDist
            (fun n ↦ (fun x : ℝ ↦ -x / 3)^[2 * n] g₀)
            (fun n ↦ (fun x : ℝ ↦ -x / 3)^[2 * n + 1] g₀) u) ∧
        ∀ ⦃h₀⦄, h₀ ∈ Set.Ici (0 : ℝ) →
          BiconvergesTo (Set.Iic 0) (Set.Ici 0) asymBipolarDist
            (fun n ↦ (fun x : ℝ ↦ -x / 3)^[2 * n + 1] h₀)
            (fun n ↦ (fun x : ℝ ↦ -x / 3)^[2 * n] h₀) u :=
  isContravariantBanachContraction_asymBipolarDist_neg_div_three.exists_fixedPt
    isBipolarMetric_asymBipolarDist isComplete_asymBipolarDist

end PaperLib.BipolarMetric
