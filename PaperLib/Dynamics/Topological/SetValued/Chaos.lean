module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
public import PaperLib.Dynamics.Topological.DevaneyChaos
public import PaperLib.Dynamics.Topological.GluingOrbit
public import PaperLib.Dynamics.Topological.SetValued.InverseLimit

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Transitivity, Sensitivity, Strong Sensitivity, Devaney Chaos, and Banks's Theorem

This module develops chaotic topological dynamics for both single-valued and set-valued discrete
dynamical systems, generalized inverse-limit descent, and Banks-type redundancy theorems, bridging
single-valued positive transitivity (`Dynamics.IsPositivelyTransitive`) and positive Devaney chaos
(`Dynamics.IsPositivelyDevaneyChaotic`) to the upstream canonical carriers
`Dynamics.IsTopologicallyTransitive`, `Dynamics.IsSensitive`, `Dynamics.HasSensitiveDependence`,
`Dynamics.IsDevaneyChaotic`, and `Dynamics.IsMetricDevaneyChaotic`:

1. **Definitions and single-valued bridges (`def:svd-chaos-definitions`)**:
   `Dynamics.IsPositivelyTransitive` (with bridges to `Dynamics.IsTopologicallyTransitive` under
   `[T2Space X]` for continuous maps and for `[PerfectSpace X]`),
   `Dynamics.isSensitive_iff_exists_ge_one` and `Dynamics.isSensitive_iff_hasSensitiveDependence`,
   `Dynamics.IsPositivelyDevaneyChaotic` (bridged to `Dynamics.IsDevaneyChaotic` and
   `Dynamics.IsMetricDevaneyChaotic`), together with `SetValuedMap.IsTransitive`,
   `SetValuedMap.IsSensitive`, `SetValuedMap.IsStronglySensitive`,
   `SetValuedMap.IsDevaneyChaotic`, `SetValuedMap.IsStronglyDevaneyChaotic`, and exact singleton
   bridges.
2. **Hierarchy, descent, obstructions, and all-periodic rigidity (`thm:svd-chaos-hierarchy`)**:
   - Strong sensitivity implies sensitivity (`SetValuedMap.IsStronglySensitive.isSensitive`), with
     pointwise-distance equivalence on compact nonempty iterates
     (`SetValuedMap.lt_infDist_iterate_iff`).
   - Any map satisfying $F(x) = X$ at some $x \in X$ fails strong sensitivity
     (`SetValuedMap.not_isStronglySensitive_of_apply_eq_univ`).
   - Under $F(X) = X$ and nonempty values, positive topological transitivity of the shift
     $\sigma : \varprojlim F \to \varprojlim F$ descends to transitivity of $F$
     (`SetValuedMap.isTransitive_of_isPositivelyTransitive_shift`).
   - If every orbit of every $x \in X$ under $F$ is periodic, every fiber $F(x)$ is a subsingleton
     and (for compact metric $X$ and upper hemicontinuous nonempty closed-valued $F$) every point
     of $\varprojlim F$ is $\sigma$-periodic, so the Baire category theorem rules out sensitivity of
     $\sigma$ (`SetValuedMap.not_isSensitive_shift_of_forall_isOrbit_isPeriodicOrbit`).
3. **Banks's theorem and Devaney chaos descent (`thm:svd-chaos-banks`)**:
   - Infinite set-valued Banks theorem (`SetValuedMap.isSensitive_of_lowerHemicontinuous`) and
     single-valued positive-transitivity derivation
     (`Dynamics.isSensitive_of_isPositivelyTransitive` via
     `Dynamics.hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts`).
   - Sharpness of the infinity hypothesis via `Dynamics.twoPointSwap` on `({0, 1} : Set ℝ)`
     (`SetValuedMap.exists_twoPoint_not_isSensitive`).
   - Complete descent of Devaney chaos from $\varprojlim F$ to $X$ for both infinite and finite
     compact metric spaces (`SetValuedMap.isDevaneyChaotic_of_isDevaneyChaotic_shift` and
     `SetValuedMap.isDevaneyChaotic_of_isMetricDevaneyChaotic_shift`).

## Main declarations

- `Dynamics.IsPositivelyTransitive`, `Dynamics.IsPositivelyTransitive.isTopologicallyTransitive`,
  `Dynamics.isPositivelyTransitive_iff_isTopologicallyTransitive_of_continuous`,
  `Dynamics.isPositivelyTransitive_iff_isTopologicallyTransitive_of_perfectSpace`: positive
  topological transitivity and Hausdorff bridges to `Dynamics.IsTopologicallyTransitive`.
- `Dynamics.isSensitive_iff_hasSensitiveDependence`, `Dynamics.isSensitive_iff_exists_ge_one`,
  `Dynamics.IsPositivelyDevaneyChaotic`,
  `Dynamics.isPositivelyDevaneyChaotic_iff_isMetricDevaneyChaotic`: sensitivity bridges and
  positive Devaney chaos bridged to `Dynamics.IsDevaneyChaotic` and
  `Dynamics.IsMetricDevaneyChaotic`.
- `SetValuedMap.IsTransitive`, `SetValuedMap.IsSensitive`, `SetValuedMap.IsStronglySensitive`,
  `SetValuedMap.IsDevaneyChaotic`, `SetValuedMap.IsStronglyDevaneyChaotic`: set-valued chaos
  notions and singleton bridges.
- `SetValuedMap.IsStronglySensitive.isSensitive`, `SetValuedMap.lt_infDist_iterate_iff`,
  `SetValuedMap.not_isStronglySensitive_of_apply_eq_univ`,
  `SetValuedMap.isTransitive_of_isPositivelyTransitive_shift`,
  `SetValuedMap.not_isSensitive_shift_of_forall_isOrbit_isPeriodicOrbit`: hierarchy, obstructions,
  surjective descent, and all-periodic rigidity.
- `SetValuedMap.isSensitive_of_lowerHemicontinuous`,
  `Dynamics.isSensitive_of_isPositivelyTransitive`,
  `SetValuedMap.exists_twoPoint_not_isSensitive`,
  `SetValuedMap.isDevaneyChaotic_of_isDevaneyChaotic_shift`,
  `SetValuedMap.isDevaneyChaotic_of_isMetricDevaneyChaotic_shift`: Banks's theorem and Devaney
  descent.

## References

* Yingcui Zhao, Lidong Wang, Nan Wang, *Devaney Chaos on a Set-valued Map and Its Inverse
  Limit*, arXiv:2210.13719 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

/-! ### Single-valued positive transitivity, sensitivity bridges, and Devaney chaos -/

namespace Dynamics

section SingleValuedChaos

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A single-valued map `f : X → X` is positively topologically transitive if for all nonempty
open subsets `U, V ⊆ X`, there exists `n ≥ 1` such that `f^[n] '' U ∩ V` is nonempty. -/
@[expose] def IsPositivelyTransitive (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧ (f^[n] '' U ∩ V).Nonempty

/-- Definitional unfolding of `Dynamics.IsPositivelyTransitive`. -/
lemma isPositivelyTransitive_def (f : X → X) :
    IsPositivelyTransitive f =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (f^[n] '' U ∩ V).Nonempty) :=
  rfl

/-- Logical characterization of `Dynamics.IsPositivelyTransitive`. -/
@[simp, grind =]
lemma isPositivelyTransitive_iff {f : X → X} :
    IsPositivelyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (f^[n] '' U ∩ V).Nonempty :=
  Iff.rfl

/-- Every positively topologically transitive map is topologically transitive
(`Dynamics.IsTopologicallyTransitive`). -/
lemma IsPositivelyTransitive.isTopologicallyTransitive {f : X → X}
    (hf : IsPositivelyTransitive f) :
    IsTopologicallyTransitive f :=
  fun U V hU hUne hV hVne ↦ let ⟨n, _, hn⟩ := hf U V hU hUne hV hVne; ⟨n, hn⟩

private lemma exists_ge_one_of_disjoint {f : X → X}
    (htr : IsTopologicallyTransitive f) {U V : Set X} (hU : IsOpen U) (hUne : U.Nonempty)
    (hV : IsOpen V) (hVne : V.Nonempty) (hdisj : Disjoint U V) :
    ∃ n : ℕ, 1 ≤ n ∧ (f^[n] '' U ∩ V).Nonempty := by
  obtain ⟨n, hn⟩ := isTopologicallyTransitive_iff.mp htr U V hU hUne hV hVne
  rcases n with _ | n
  · exfalso
    simp only [Function.iterate_zero, Set.image_id] at hn
    obtain ⟨x, hxU, hxV⟩ := hn
    exact hdisj.le_bot ⟨hxU, hxV⟩
  · exact ⟨n + 1, Nat.succ_pos n, hn⟩

/-- On any Hausdorff space without isolated points (`[T2Space X] [PerfectSpace X]`), positive
topological transitivity coincides with `Dynamics.IsTopologicallyTransitive` (without requiring
continuity of `f`). -/
theorem isPositivelyTransitive_iff_isTopologicallyTransitive_of_perfectSpace
    [T2Space X] [PerfectSpace X] {f : X → X} :
    IsPositivelyTransitive f ↔ IsTopologicallyTransitive f := by
  refine ⟨IsPositivelyTransitive.isTopologicallyTransitive, fun htr U V hU hUne hV hVne ↦ ?_⟩
  by_cases hdisj : Disjoint U V
  · exact exists_ge_one_of_disjoint htr hU hUne hV hVne hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨a, haU, haV⟩ := hdisj
    have hperf : ∀ x ∈ (Set.univ : Set X), ∀ U ∈ 𝓝 x, ∃ y ∈ U ∩ Set.univ, y ≠ x := by
      have h := ‹PerfectSpace X›
      rw [perfectSpace_def, preperfect_iff_nhds] at h
      exact h
    obtain ⟨b, hbUV, hba⟩ := hperf a trivial (U ∩ V) ((hU.inter hV).mem_nhds ⟨haU, haV⟩)
    obtain ⟨Oa, Ob, hOa, hOb, haOa, hbOb, hdisjO⟩ := t2_separation hba.symm
    obtain ⟨n, hn, z, ⟨x, hx, hzx⟩, hz⟩ :=
      exists_ge_one_of_disjoint htr ((hU.inter hV).inter hOa) ⟨a, ⟨haU, haV⟩, haOa⟩
        ((hU.inter hV).inter hOb) ⟨b, hbUV.1, hbOb⟩
        (hdisjO.mono Set.inter_subset_right Set.inter_subset_right)
    exact ⟨n, hn, z, ⟨x, hx.1.1, hzx⟩, hz.1.2⟩

/-- On any Hausdorff space `[T2Space X]`, positive topological transitivity coincides with
`Dynamics.IsTopologicallyTransitive` for every continuous self-map `f : X → X`. -/
theorem isPositivelyTransitive_iff_isTopologicallyTransitive_of_continuous
    [T2Space X] {f : X → X} (hf : Continuous f) :
    IsPositivelyTransitive f ↔ IsTopologicallyTransitive f := by
  refine ⟨IsPositivelyTransitive.isTopologicallyTransitive, fun htr U V hU hUne hV hVne ↦ ?_⟩
  by_cases hdisj : Disjoint U V
  · exact exists_ge_one_of_disjoint htr hU hUne hV hVne hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    by_cases hnt : (U ∩ V).Nontrivial
    · obtain ⟨a, ha, b, hb, hab⟩ := hnt
      obtain ⟨Oa, Ob, hOa, hOb, haOa, hbOb, hdisjO⟩ := t2_separation hab
      obtain ⟨n, hn, z, ⟨x, hx, hzx⟩, hz⟩ :=
        exists_ge_one_of_disjoint htr ((hU.inter hV).inter hOa) ⟨a, ha, haOa⟩
          ((hU.inter hV).inter hOb) ⟨b, hb, hbOb⟩
          (hdisjO.mono Set.inter_subset_right Set.inter_subset_right)
      exact ⟨n, hn, z, ⟨x, hx.1.1, hzx⟩, hz.1.2⟩
    · obtain ⟨a, haUV⟩ := hdisj
      have hUV_eq : U ∩ V = {a} := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ haUV⟩
        by_contra hyne
        exact hnt ⟨y, hy, a, haUV, hyne⟩
      have hopen_a : IsOpen ({a} : Set X) := hUV_eq ▸ hU.inter hV
      rcases subsingleton_or_nontrivial X with hsub | hntX
      · refine ⟨1, le_rfl, a, ⟨a, haUV.1, ?_⟩, haUV.2⟩
        simp only [Function.iterate_one]
        exact Subsingleton.elim (f a) a
      · obtain ⟨b, hba⟩ := exists_ne a
        have hopen_c : IsOpen ({a}ᶜ : Set X) := isClosed_singleton.isOpen_compl
        have hdisj_ca : Disjoint ({a}ᶜ : Set X) {a} := disjoint_compl_left
        obtain ⟨m, hm, z, ⟨w, _, hmw⟩, hz_a⟩ :=
          exists_ge_one_of_disjoint htr hopen_c ⟨b, hba⟩ hopen_a ⟨a, rfl⟩ hdisj_ca
        have hfw_eq : f^[m] w = a := hmw.trans (Set.mem_singleton_iff.mp hz_a)
        let W : Set X := f^[m] ⁻¹' {a}
        have hW_open : IsOpen W := hopen_a.preimage (hf.iterate m)
        have hW_ne : W.Nonempty := ⟨w, hfw_eq⟩
        by_cases haW : a ∈ W
        · exact ⟨m, hm, a, ⟨a, haUV.1, haW⟩, haUV.2⟩
        · have hdisj_aW : Disjoint ({a} : Set X) W := Set.disjoint_singleton_left.mpr haW
          obtain ⟨k, _, u, ⟨v, hv_a, hvk⟩, hu_W⟩ :=
            exists_ge_one_of_disjoint htr hopen_a ⟨a, rfl⟩ hW_open hW_ne hdisj_aW
          have hva : v = a := Set.mem_singleton_iff.mp hv_a
          have hfa_mk : f^[m + k] a = a := by
            conv_lhs => rw [Function.iterate_add_apply, ← hva, hvk]
            exact hu_W
          exact ⟨m + k, hm.trans (Nat.le_add_right m k), a, ⟨a, haUV.1, hfa_mk⟩, haUV.2⟩

end Topological

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- On any pseudometric space, `Dynamics.IsSensitive` coincides with
`Dynamics.HasSensitiveDependence`. -/
theorem isSensitive_iff_hasSensitiveDependence {f : X → X} :
    IsSensitive f ↔ HasSensitiveDependence f := by
  rw [isSensitive_iff, hasSensitiveDependence_iff_exists_gt]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h x ε hε <;> obtain ⟨y, hy, n, hn⟩ := h x ε hε <;>
    refine ⟨y, ?_, n, hn⟩
  · simpa [dist_comm] using hy
  · simpa [dist_comm] using hy

/-- On any pseudometric space, `Dynamics.IsSensitive` is equivalent to the positive-time
(`1 ≤ n`) sensitivity formulation with `y ∈ Metric.ball x ε`. -/
theorem isSensitive_iff_exists_ge_one {f : X → X} :
    IsSensitive f ↔
      ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ),
        ∃ y ∈ Metric.ball x ε, ∃ n : ℕ, 1 ≤ n ∧ δ < dist (f^[n] x) (f^[n] y) := by
  rw [isSensitive_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hy, n, hn⟩ := h x (min ε δ) (lt_min hε hδ)
    have hy_ball : y ∈ Metric.ball x ε :=
      Metric.mem_ball.mpr (hy.trans_le (min_le_left ε δ))
    rcases n with _ | n
    · exfalso
      simp only [Function.iterate_zero, id_eq] at hn
      rw [dist_comm] at hn
      exact not_lt_of_ge (min_le_right ε δ) (hn.trans hy)
    · exact ⟨y, hy_ball, n + 1, Nat.succ_pos n, hn⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hy, n, _, hn⟩ := h x ε hε
    exact ⟨y, Metric.mem_ball.mp hy, n, hn⟩

/-- A single-valued map `f : X → X` on a pseudometric space is positively Devaney chaotic if it is
positively topologically transitive, has dense periodic points `Function.periodicPts f`, and is
sensitive (`Dynamics.IsSensitive`). -/
@[expose] def IsPositivelyDevaneyChaotic (f : X → X) : Prop :=
  IsPositivelyTransitive f ∧ Dense (Function.periodicPts f) ∧ IsSensitive f

/-- Definitional unfolding of `Dynamics.IsPositivelyDevaneyChaotic`. -/
lemma isPositivelyDevaneyChaotic_def (f : X → X) :
    IsPositivelyDevaneyChaotic f =
      (IsPositivelyTransitive f ∧ Dense (Function.periodicPts f) ∧ IsSensitive f) :=
  rfl

/-- Logical characterization of `Dynamics.IsPositivelyDevaneyChaotic`. -/
@[simp, grind =]
lemma isPositivelyDevaneyChaotic_iff {f : X → X} :
    IsPositivelyDevaneyChaotic f ↔
      IsPositivelyTransitive f ∧ Dense (Function.periodicPts f) ∧ IsSensitive f :=
  Iff.rfl

/-- Positive transitivity component of `Dynamics.IsPositivelyDevaneyChaotic`. -/
lemma IsPositivelyDevaneyChaotic.isPositivelyTransitive {f : X → X}
    (hf : IsPositivelyDevaneyChaotic f) :
    IsPositivelyTransitive f :=
  hf.1

/-- Density of periodic points component of `Dynamics.IsPositivelyDevaneyChaotic`. -/
lemma IsPositivelyDevaneyChaotic.dense_periodicPts {f : X → X}
    (hf : IsPositivelyDevaneyChaotic f) :
    Dense (Function.periodicPts f) :=
  hf.2.1

/-- Sensitivity component of `Dynamics.IsPositivelyDevaneyChaotic`. -/
lemma IsPositivelyDevaneyChaotic.isSensitive {f : X → X}
    (hf : IsPositivelyDevaneyChaotic f) :
    IsSensitive f :=
  hf.2.2

/-- Every positively Devaney chaotic map satisfies `Dynamics.IsDevaneyChaotic`. -/
lemma IsPositivelyDevaneyChaotic.isDevaneyChaotic {f : X → X}
    (hf : IsPositivelyDevaneyChaotic f) :
    IsDevaneyChaotic f :=
  ⟨hf.isPositivelyTransitive.isTopologicallyTransitive, hf.dense_periodicPts⟩

/-- Every positively Devaney chaotic map satisfies `Dynamics.HasSensitiveDependence`. -/
lemma IsPositivelyDevaneyChaotic.hasSensitiveDependence {f : X → X}
    (hf : IsPositivelyDevaneyChaotic f) :
    HasSensitiveDependence f :=
  isSensitive_iff_hasSensitiveDependence.mp hf.isSensitive

end Metric

section MetricBridges

variable {X : Type*} [MetricSpace X]

/-- Every continuous positively Devaney chaotic map on a nonempty metric space satisfies
`Dynamics.IsMetricDevaneyChaotic`. -/
lemma IsPositivelyDevaneyChaotic.isMetricDevaneyChaotic [Nonempty X] {f : X → X}
    (hcont : Continuous f) (hf : IsPositivelyDevaneyChaotic f) :
    IsMetricDevaneyChaotic f :=
  ⟨inferInstance, hcont, hf.isPositivelyTransitive.isTopologicallyTransitive,
    hf.dense_periodicPts, hf.hasSensitiveDependence⟩

/-- Every `Dynamics.IsMetricDevaneyChaotic` map on a metric space is positively Devaney chaotic. -/
lemma IsMetricDevaneyChaotic.isPositivelyDevaneyChaotic {f : X → X}
    (hf : IsMetricDevaneyChaotic f) :
    IsPositivelyDevaneyChaotic f :=
  ⟨(isPositivelyTransitive_iff_isTopologicallyTransitive_of_continuous hf.continuous).mpr
      hf.isTopologicallyTransitive,
    hf.dense_periodicPts,
    isSensitive_iff_hasSensitiveDependence.mpr hf.hasSensitiveDependence⟩

/-- Equivalence between `Dynamics.IsPositivelyDevaneyChaotic` and `Dynamics.IsMetricDevaneyChaotic`
for continuous self-maps of nonempty metric spaces. -/
theorem isPositivelyDevaneyChaotic_iff_isMetricDevaneyChaotic [Nonempty X] {f : X → X}
    (hcont : Continuous f) :
    IsPositivelyDevaneyChaotic f ↔ IsMetricDevaneyChaotic f :=
  ⟨fun hf ↦ hf.isMetricDevaneyChaotic hcont,
    fun hf ↦ hf.isPositivelyDevaneyChaotic⟩

end MetricBridges

end SingleValuedChaos

end Dynamics

/-! ### Set-valued transitivity, sensitivity, strong sensitivity, and Devaney chaos -/

namespace SetValuedMap

section SetValuedDefinitions

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A set-valued map `F : X → Set X` is transitive if for all nonempty open sets `U, V ⊆ X`,
there exist `n ≥ 1`, `x₀ ∈ U`, and a forward orbit `s` of `x₀` satisfying `s n ∈ V`. -/
@[expose] def IsTransitive (F : X → Set X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x₀ ∈ U, ∃ s : ℕ → X, IsOrbit F x₀ s ∧ s n ∈ V

/-- Definitional unfolding of `SetValuedMap.IsTransitive`. -/
lemma isTransitive_def (F : X → Set X) :
    IsTransitive F =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ x₀ ∈ U, ∃ s : ℕ → X, IsOrbit F x₀ s ∧ s n ∈ V) :=
  rfl

/-- Logical characterization of `SetValuedMap.IsTransitive`. -/
@[simp, grind =]
lemma isTransitive_iff {F : X → Set X} :
    IsTransitive F ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ x₀ ∈ U, ∃ s : ℕ → X, IsOrbit F x₀ s ∧ s n ∈ V :=
  Iff.rfl

/-- For a nonempty-valued map `F : X → Set X`, transitivity is equivalent to
`(SetValuedMap.image (SetValuedMap.iterate F n) U ∩ V).Nonempty` for some `n ≥ 1`. -/
lemma isTransitive_iff_image_iterate {F : X → Set X} (hF : ∀ x : X, (F x).Nonempty) :
    IsTransitive F ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (SetValuedMap.image (iterate F n) U ∩ V).Nonempty := by
  constructor
  · intro htr U V hU hUne hV hVne
    obtain ⟨n, hn, x₀, hx₀, s, hs, hsn⟩ := htr U V hU hUne hV hVne
    exact ⟨n, hn, s n, SetValuedMap.mem_image_iff.mpr ⟨x₀, hx₀, hs.apply_mem_iterate n⟩, hsn⟩
  · intro h U V hU hUne hV hVne
    obtain ⟨n, hn, z, hz_img, hzV⟩ := h U V hU hUne hV hVne
    obtain ⟨x₀, hx₀, hzx⟩ := SetValuedMap.mem_image_iff.mp hz_img
    obtain ⟨s, hs, hsn⟩ := exists_isOrbit_of_mem_iterate hF hzx
    exact ⟨n, hn, x₀, hx₀, s, hs, hsn.symm ▸ hzV⟩

/-- Singleton bridge for transitivity:
`SetValuedMap.IsTransitive (fun x ↦ {f x}) ↔ Dynamics.IsPositivelyTransitive f`. -/
lemma isTransitive_singleton_iff (f : X → X) :
    IsTransitive (fun x ↦ {f x}) ↔ Dynamics.IsPositivelyTransitive f := by
  constructor
  · intro htr U V hU hUne hV hVne
    obtain ⟨n, hn, x₀, hx₀, s, hs, hsn⟩ := htr U V hU hUne hV hVne
    have hiter := (isOrbit_singleton_iff.mp hs) n
    exact ⟨n, hn, s n, ⟨x₀, hx₀, hiter.symm⟩, hsn⟩
  · intro htr U V hU hUne hV hVne
    obtain ⟨n, hn, y, ⟨x₀, hx₀, hy⟩, hyV⟩ := htr U V hU hUne hV hVne
    refine ⟨n, hn, x₀, hx₀, fun k ↦ f^[k] x₀, isOrbit_singleton_iff.mpr fun _ ↦ rfl, ?_⟩
    simpa [hy] using hyV

end Topological

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- A set-valued map `F : X → Set X` on a pseudometric space is sensitive if there exists
`δ > 0` such that for every `x : X`, every `ε > 0`, and every orbit `s` of `x`, there exist
`y ∈ Metric.ball x ε`, an orbit `t` of `y`, and `n ≥ 1` satisfying `δ < dist (s n) (t n)`. -/
@[expose] def IsSensitive (F : X → Set X) : Prop :=
  ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ), ∀ s : ℕ → X, IsOrbit F x s →
    ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧ ∃ n : ℕ, 1 ≤ n ∧ δ < dist (s n) (t n)

/-- Definitional unfolding of `SetValuedMap.IsSensitive`. -/
lemma isSensitive_def (F : X → Set X) :
    IsSensitive F =
      (∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ), ∀ s : ℕ → X, IsOrbit F x s →
        ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧ ∃ n : ℕ, 1 ≤ n ∧
          δ < dist (s n) (t n)) :=
  rfl

/-- Logical characterization of `SetValuedMap.IsSensitive`. -/
@[simp, grind =]
lemma isSensitive_iff {F : X → Set X} :
    IsSensitive F ↔
      ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ), ∀ s : ℕ → X, IsOrbit F x s →
        ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧ ∃ n : ℕ, 1 ≤ n ∧
          δ < dist (s n) (t n) :=
  Iff.rfl

/-- A set-valued map `F : X → Set X` on a pseudometric space is strongly sensitive if there
exists `δ > 0` such that for every `x : X` and `ε > 0`, there exist `y ∈ Metric.ball x ε`, an
orbit `t` of `y`, and `n ≥ 1` with `δ < Metric.infDist (t n) (SetValuedMap.iterate F n x)`. -/
@[expose] def IsStronglySensitive (F : X → Set X) : Prop :=
  ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ),
    ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧
      ∃ n : ℕ, 1 ≤ n ∧ δ < Metric.infDist (t n) (iterate F n x)

/-- Definitional unfolding of `SetValuedMap.IsStronglySensitive`. -/
lemma isStronglySensitive_def (F : X → Set X) :
    IsStronglySensitive F =
      (∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ),
        ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧
          ∃ n : ℕ, 1 ≤ n ∧ δ < Metric.infDist (t n) (iterate F n x)) :=
  rfl

/-- Logical characterization of `SetValuedMap.IsStronglySensitive`. -/
@[simp, grind =]
lemma isStronglySensitive_iff {F : X → Set X} :
    IsStronglySensitive F ↔
      ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ),
        ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧
          ∃ n : ℕ, 1 ≤ n ∧ δ < Metric.infDist (t n) (iterate F n x) :=
  Iff.rfl

/-- A set-valued map `F : X → Set X` on a pseudometric space is Devaney chaotic if it is
transitive, has dense periodic points `SetValuedMap.periodicPts F`, and is sensitive. -/
@[expose] def IsDevaneyChaotic (F : X → Set X) : Prop :=
  IsTransitive F ∧ Dense (periodicPts F) ∧ IsSensitive F

/-- Definitional unfolding of `SetValuedMap.IsDevaneyChaotic`. -/
lemma isDevaneyChaotic_def (F : X → Set X) :
    IsDevaneyChaotic F =
      (IsTransitive F ∧ Dense (periodicPts F) ∧ IsSensitive F) :=
  rfl

/-- Logical characterization of `SetValuedMap.IsDevaneyChaotic`. -/
@[simp, grind =]
lemma isDevaneyChaotic_iff {F : X → Set X} :
    IsDevaneyChaotic F ↔
      IsTransitive F ∧ Dense (periodicPts F) ∧ IsSensitive F :=
  Iff.rfl

/-- A set-valued map `F : X → Set X` on a pseudometric space is strongly Devaney chaotic if it
is transitive, has dense periodic points `SetValuedMap.periodicPts F`, and is strongly
sensitive. -/
@[expose] def IsStronglyDevaneyChaotic (F : X → Set X) : Prop :=
  IsTransitive F ∧ Dense (periodicPts F) ∧ IsStronglySensitive F

/-- Definitional unfolding of `SetValuedMap.IsStronglyDevaneyChaotic`. -/
lemma isStronglyDevaneyChaotic_def (F : X → Set X) :
    IsStronglyDevaneyChaotic F =
      (IsTransitive F ∧ Dense (periodicPts F) ∧ IsStronglySensitive F) :=
  rfl

/-- Logical characterization of `SetValuedMap.IsStronglyDevaneyChaotic`. -/
@[simp, grind =]
lemma isStronglyDevaneyChaotic_iff {F : X → Set X} :
    IsStronglyDevaneyChaotic F ↔
      IsTransitive F ∧ Dense (periodicPts F) ∧ IsStronglySensitive F :=
  Iff.rfl

/-- Singleton bridge for sensitivity:
`SetValuedMap.IsSensitive (fun x ↦ {f x}) ↔ Dynamics.IsSensitive f`. -/
lemma isSensitive_singleton_iff (f : X → X) :
    IsSensitive (fun x ↦ {f x}) ↔ Dynamics.IsSensitive f := by
  rw [Dynamics.isSensitive_iff_exists_ge_one]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hy, t, ht, n, hn, hdist⟩ :=
      h x ε hε (fun k ↦ f^[k] x) (isOrbit_singleton_iff.mpr fun _ ↦ rfl)
    have htn : t n = f^[n] y := isOrbit_singleton_iff.mp ht n
    exact ⟨y, hy, n, hn, htn ▸ hdist⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x ε hε s hs ↦ ?_⟩
    obtain ⟨y, hy, n, hn, hdist⟩ := h x ε hε
    have hsn : s n = f^[n] x := isOrbit_singleton_iff.mp hs n
    refine ⟨y, hy, fun k ↦ f^[k] y, isOrbit_singleton_iff.mpr fun _ ↦ rfl, n, hn, ?_⟩
    simpa [hsn] using hdist

/-- Singleton bridge for strong sensitivity:
`SetValuedMap.IsStronglySensitive (fun x ↦ {f x}) ↔ Dynamics.IsSensitive f`. -/
lemma isStronglySensitive_singleton_iff (f : X → X) :
    IsStronglySensitive (fun x ↦ {f x}) ↔ Dynamics.IsSensitive f := by
  rw [Dynamics.isSensitive_iff_exists_ge_one]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hy, t, ht, n, hn, hdist⟩ := h x ε hε
    have htn : t n = f^[n] y := isOrbit_singleton_iff.mp ht n
    rw [iterate_singleton, Metric.infDist_singleton, htn, dist_comm] at hdist
    exact ⟨y, hy, n, hn, hdist⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
    obtain ⟨y, hy, n, hn, hdist⟩ := h x ε hε
    refine ⟨y, hy, fun k ↦ f^[k] y, isOrbit_singleton_iff.mpr fun _ ↦ rfl, n, hn, ?_⟩
    rw [iterate_singleton, Metric.infDist_singleton, dist_comm]
    exact hdist

/-- Singleton bridge for Devaney chaos:
`SetValuedMap.IsDevaneyChaotic (fun x ↦ {f x}) ↔ Dynamics.IsPositivelyDevaneyChaotic f`. -/
lemma isDevaneyChaotic_singleton_iff (f : X → X) :
    IsDevaneyChaotic (fun x ↦ {f x}) ↔ Dynamics.IsPositivelyDevaneyChaotic f := by
  simp only [isDevaneyChaotic_iff, Dynamics.isPositivelyDevaneyChaotic_iff,
    isTransitive_singleton_iff, periodicPts_singleton_eq, isSensitive_singleton_iff]

/-- Singleton bridge for strong Devaney chaos:
`SetValuedMap.IsStronglyDevaneyChaotic (fun x ↦ {f x}) ↔ Dynamics.IsPositivelyDevaneyChaotic f`.
-/
lemma isStronglyDevaneyChaotic_singleton_iff (f : X → X) :
    IsStronglyDevaneyChaotic (fun x ↦ {f x}) ↔ Dynamics.IsPositivelyDevaneyChaotic f := by
  simp only [isStronglyDevaneyChaotic_iff, Dynamics.isPositivelyDevaneyChaotic_iff,
    isTransitive_singleton_iff, periodicPts_singleton_eq, isStronglySensitive_singleton_iff]

end Metric

end SetValuedDefinitions

/-! ### Hierarchy, obstructions, surjective descent, and all-periodic rigidity -/

section HierarchyAndRigidity

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise-distance characterization of `δ < Metric.infDist z (iterate F n x)` on compact
nonempty iterates. -/
theorem lt_infDist_iterate_iff {F : X → Set X} {n : ℕ} {x z : X} {δ : ℝ}
    (hcomp : IsCompact (iterate F n x)) (hne : (iterate F n x).Nonempty) :
    δ < Metric.infDist z (iterate F n x) ↔ ∀ w ∈ iterate F n x, δ < dist z w := by
  constructor
  · intro h w hw
    exact h.trans_le (Metric.infDist_le_dist_of_mem hw)
  · intro h
    obtain ⟨w₀, hw₀, hw₀_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
    have hle : dist z w₀ ≤ Metric.infDist z (iterate F n x) :=
      (Metric.le_infDist hne).mpr fun w hw ↦ hw₀_min hw
    exact (h w₀ hw₀).trans_le hle

/-- Every strongly sensitive set-valued map is sensitive. -/
theorem IsStronglySensitive.isSensitive {F : X → Set X}
    (hstrong : IsStronglySensitive F) :
    IsSensitive F := by
  obtain ⟨δ, hδ, h⟩ := hstrong
  refine ⟨δ, hδ, fun x ε hε s hs ↦ ?_⟩
  obtain ⟨y, hy, t, ht, n, hn, hinf⟩ := h x ε hε
  refine ⟨y, hy, t, ht, n, hn, ?_⟩
  have hle : Metric.infDist (t n) (iterate F n x) ≤ dist (t n) (s n) :=
    Metric.infDist_le_dist_of_mem (hs.apply_mem_iterate n)
  rw [dist_comm] at hle
  exact hinf.trans_le hle

/-- Every strongly Devaney chaotic set-valued map is Devaney chaotic. -/
theorem IsStronglyDevaneyChaotic.isDevaneyChaotic {F : X → Set X}
    (hstrong : IsStronglyDevaneyChaotic F) :
    IsDevaneyChaotic F :=
  ⟨hstrong.1, hstrong.2.1, hstrong.2.2.isSensitive⟩

/-- If `F x = Set.univ` for some `x : X`, then `F` is not strongly sensitive. -/
theorem not_isStronglySensitive_of_apply_eq_univ {F : X → Set X} {x : X}
    (hx : F x = Set.univ) :
    ¬ IsStronglySensitive F := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨_, _, t, _, n, hn, hinf⟩ := h x 1 zero_lt_one
  rw [iterate_eq_univ_of_eq_univ hx n hn] at hinf
  have h0 : Metric.infDist (t n) Set.univ = 0 :=
    le_antisymm (Metric.infDist_le_dist_of_mem (Set.mem_univ (t n)) |>.trans_eq (dist_self _))
      Metric.infDist_nonneg
  linarith

end PseudoMetric

section TransitiveDescent

variable {X : Type*} [TopologicalSpace X]

/-- Surjective descent of transitivity from the generalized inverse limit: if `F` has nonempty
values, $F(X) = X$, and `SetValuedMap.shift F` is positively topologically transitive on
`SetValuedMap.InverseLimit F`, then `F` is transitive on `X`. -/
theorem isTransitive_of_isPositivelyTransitive_shift {F : X → Set X}
    (hF : ∀ x : X, (F x).Nonempty)
    (hsurj : SetValuedMap.image F Set.univ = Set.univ)
    (hshift : Dynamics.IsPositivelyTransitive (shift F)) :
    IsTransitive F := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨pu, hpu0⟩ := exists_mem_inverseLimit_proj_zero hsurj u
  obtain ⟨pv, hpv0⟩ := exists_mem_inverseLimit_proj_zero hsurj v
  let Ucyl : Set (InverseLimit F) := InverseLimit.proj (F := F) 0 ⁻¹' V
  let Vcyl : Set (InverseLimit F) := InverseLimit.proj (F := F) 0 ⁻¹' U
  have hUcyl_open : IsOpen Ucyl := hV.preimage (InverseLimit.continuous_proj F 0)
  have hVcyl_open : IsOpen Vcyl := hU.preimage (InverseLimit.continuous_proj F 0)
  have hUcyl_ne : Ucyl.Nonempty := ⟨pv, by simpa [Ucyl, hpv0] using hv⟩
  have hVcyl_ne : Vcyl.Nonempty := ⟨pu, by simpa [Vcyl, hpu0] using hu⟩
  obtain ⟨n, hn, z, ⟨w, hwU, hwn⟩, hzV⟩ := hshift Ucyl Vcyl hUcyl_open hUcyl_ne hVcyl_open hVcyl_ne
  have hw0 : w 0 ∈ V := hwU
  have hwn0 : w n ∈ U := by
    have hz0 : z 0 ∈ U := hzV
    rw [← hwn, shift_iterate_apply, zero_add] at hz0
    exact hz0
  have hreach : w 0 ∈ iterate F n (w n) := by
    have hstep : ∀ k m : ℕ, w m ∈ iterate F k (w (m + k)) := fun k ↦ by
      induction k with
      | zero => intro m; simp
      | succ k ih =>
        intro m
        rw [← Nat.add_assoc]
        exact mem_iterate_succ_iff'.mpr ⟨w (m + k), w.coherent (m + k), ih m⟩
    simpa using hstep n 0
  obtain ⟨s, hs, hsn⟩ := exists_isOrbit_of_mem_iterate hF hreach
  exact ⟨n, hn, w n, hwn0, s, hs, hsn.symm ▸ hw0⟩

end TransitiveDescent

section AllPeriodicRigidity

private lemma exists_isOrbit_second {X : Type*} {F : X → Set X}
    (hF : ∀ y : X, (F y).Nonempty) {x b : X} (hb : b ∈ F x) :
    ∃ s : ℕ → X, IsOrbit F x s ∧ s 1 = b := by
  have hb_iter : b ∈ iterate F 1 x := by simpa [iterate_one] using hb
  exact exists_isOrbit_of_mem_iterate hF hb_iter

/-- If `F : X → Set X` has nonempty values and every forward orbit of every `x : X` is a
periodic orbit, then every fiber `F x` is a subsingleton. -/
theorem subsingleton_of_forall_isOrbit_isPeriodicOrbit {X : Type*} {F : X → Set X}
    (hF : ∀ y : X, (F y).Nonempty)
    (hper : ∀ (x : X) (s : ℕ → X), IsOrbit F x s → IsPeriodicOrbit F s) (x : X) :
    (F x).Subsingleton := by
  intro b₁ hb₁ b₂ hb₂
  by_contra hne
  obtain ⟨s₁, hs₁_orb, hs₁_one⟩ := exists_isOrbit_second hF hb₁
  obtain ⟨s₂, hs₂_orb, hs₂_one⟩ := exists_isOrbit_second hF hb₂
  obtain ⟨m₁, hm₁⟩ := hper x s₁ hs₁_orb
  obtain ⟨m₂, hm₂⟩ := hper x s₂ hs₂_orb
  let M : ℕ := 2 * m₁ * m₂
  have hM2 : 2 ≤ M := by
    have hm12 : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁.1 hm₂.1
    dsimp only [M]
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right 2 hm12
  let s : ℕ → X := fun k ↦ if k < M then s₁ k else s₂ (k - M)
  have hs_orb : IsOrbit F x s := by
    refine ⟨?_, fun k ↦ ?_⟩
    · have h0M : 0 < M := by omega
      simp [s, h0M, hs₁_orb.1]
    · by_cases hk1 : k + 1 < M
      · have hk : k < M := Nat.lt_of_succ_lt hk1
        dsimp only [s]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        exact hs₁_orb.2 k
      · by_cases hk : k < M
        · have hkM : k + 1 = M := by omega
          dsimp only [s]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hkM, Nat.sub_self, hs₂_orb.1]
          have hmul : s₁ (0 + (2 * m₂) * m₁) = s₁ 0 := hm₁.apply_add_mul 0 (2 * m₂)
          have hM_eq : M = 0 + (2 * m₂) * m₁ := by ring
          rw [← hM_eq, hs₁_orb.1] at hmul
          rw [← hmul, ← hkM]
          exact hs₁_orb.2 k
        · dsimp only [s]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk), show k + 1 - M = (k - M) + 1 by omega]
          exact hs₂_orb.2 (k - M)
  obtain ⟨P, hP⟩ := hper x s hs_orb
  have h1 : s 1 = b₁ := by
    have hlt : 1 < M := by omega
    simp [s, hlt, hs₁_one]
  have hback : s (1 + M * P) = s 1 := hP.apply_add_mul 1 M
  have hge : ¬ (1 + M * P < M) := by
    have hMP : M ≤ M * P := Nat.le_mul_of_pos_right M hP.1
    omega
  have h2 : s (1 + M * P) = b₂ := by
    dsimp only [s]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge)]
    have hsub : 1 + M * P - M = 1 + (2 * m₁ * (P - 1)) * m₂ := by
      have h1P : 1 ≤ P := hP.1
      have hmul : M * P = M + M * (P - 1) := by
        calc
          M * P = M * ((P - 1) + 1) := by rw [Nat.sub_add_cancel h1P]
          _ = M + M * (P - 1) := by ring
      rw [hmul, show 1 + (M + M * (P - 1)) - M = 1 + M * (P - 1) by omega]
      dsimp only [M]
      ring
    rw [hsub, hm₂.apply_add_mul 1 (2 * m₁ * (P - 1)), hs₂_one]
  exact hne (h1.symm.trans (hback.symm.trans h2))

/-- Under the all-orbits-periodic assumption for a nonempty-valued `F : X → Set X`, every
point of `SetValuedMap.InverseLimit F` is periodic under `SetValuedMap.shift F`. -/
theorem isPeriodicPt_shift_of_forall_isOrbit_isPeriodicOrbit {X : Type*} {F : X → Set X}
    (hF : ∀ y : X, (F y).Nonempty)
    (hper : ∀ (x : X) (s : ℕ → X), IsOrbit F x s → IsPeriodicOrbit F s)
    (x : InverseLimit F) :
    x ∈ Function.periodicPts (shift F) := by
  have hsub := subsingleton_of_forall_isOrbit_isPeriodicOrbit hF hper
  let f : X → X := fun y ↦ (hF y).some
  have hf_eq : ∀ y : X, F y = {f y} := fun y ↦
    Set.eq_singleton_iff_unique_mem.mpr ⟨(hF y).some_mem, fun z hz ↦ hsub y hz (hF y).some_mem⟩
  have hf_per : ∀ y : X, ∃ m : ℕ, 1 ≤ m ∧ f^[m] y = y := fun y ↦ by
    have horb : IsOrbit F y (fun k ↦ f^[k] y) := by
      refine ⟨rfl, fun k ↦ ?_⟩
      dsimp only
      rw [hf_eq, Function.iterate_succ_apply']
      rfl
    obtain ⟨m, hm, _, hper_seq⟩ := hper y _ horb
    exact ⟨m, hm, by simpa using hper_seq 0⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    obtain ⟨ma, hma, ha⟩ := hf_per a
    obtain ⟨mb, hmb, hb⟩ := hf_per b
    have hit_a : f^[ma * mb] a = a := by
      rw [Nat.mul_comm]
      exact (Function.IsPeriodicPt.const_mul ha mb).eq
    have hit_b : f^[ma * mb] b = b :=
      (Function.IsPeriodicPt.const_mul hb ma).eq
    have hpos : 1 ≤ ma * mb := Nat.mul_pos hma hmb
    have hfa : f^[ma * mb] a = f^[ma * mb - 1] (f a) := by
      conv_lhs => rw [show ma * mb = (ma * mb - 1) + 1 by omega, Function.iterate_succ_apply]
    have hfb : f^[ma * mb] b = f^[ma * mb - 1] (f b) := by
      conv_lhs => rw [show ma * mb = (ma * mb - 1) + 1 by omega, Function.iterate_succ_apply]
    rw [← hit_a, ← hit_b, hfa, hfb, hab]
  have hfx_iter : ∀ k : ℕ, f^[k] (x k) = x 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmem : x k ∈ F (x (k + 1)) := x.coherent k
      rw [hf_eq, Set.mem_singleton_iff] at hmem
      rwa [Function.iterate_succ_apply, ← hmem]
  obtain ⟨m, hm, hxm⟩ := hf_per (x 0)
  refine Function.mem_periodicPts.mpr ⟨m, hm, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  ext i
  rw [shift_iterate_apply]
  apply hf_inj.iterate (i + m)
  calc
    f^[i + m] (x (i + m)) = x 0 := hfx_iter (i + m)
    _ = f^[m] (x 0) := hxm.symm
    _ = f^[m] (f^[i] (x i)) := by rw [hfx_iter i]
    _ = f^[i + m] (x i) := by rw [Nat.add_comm i m, Function.iterate_add_apply]

/-- If `X` is a nonempty compact metric space, `F : X → Set X` is upper hemicontinuous with
nonempty closed values, and every orbit of every point is periodic, then `SetValuedMap.shift F`
is not sensitive on `SetValuedMap.InverseLimit F`. -/
theorem not_isSensitive_shift_of_forall_isOrbit_isPeriodicOrbit
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {F : X → Set X}
    (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_usc : UpperHemicontinuous F)
    (hF_cl : ∀ x : X, IsClosed (F x))
    (hper : ∀ (x : X) (s : ℕ → X), IsOrbit F x s → IsPeriodicOrbit F s) :
    ¬ Dynamics.IsSensitive (shift F) := by
  let f : X → X := fun z ↦ (hF_ne z).some
  have hsurj : SetValuedMap.image F Set.univ = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    have horb : IsOrbit F y (fun k ↦ f^[k] y) := by
      refine ⟨rfl, fun k ↦ ?_⟩
      dsimp only
      rw [Function.iterate_succ_apply']
      exact (hF_ne _).some_mem
    obtain ⟨m, hm, _, hper_seq⟩ := hper y _ horb
    have hstep : f^[((m - 1) + 1)] y ∈ F (f^[m - 1] y) := by
      rw [Function.iterate_succ_apply']
      exact (hF_ne _).some_mem
    have heqm : f^[((m - 1) + 1)] y = y := by
      rw [show (m - 1) + 1 = m by omega]
      simpa using hper_seq 0
    rw [heqm] at hstep
    exact SetValuedMap.mem_image_iff.mpr ⟨_, Set.mem_univ _, hstep⟩
  have : CompactSpace (InverseLimit F) :=
    compactSpace_inverseLimit_of_upperHemicontinuous hF_usc hF_cl
  have : Nonempty (InverseLimit F) := nonempty_inverseLimit hsurj
  let C : ℕ → Set (InverseLimit F) := fun n ↦
    { x : InverseLimit F | (shift F)^[n + 1] x = x }
  have hC_cl : ∀ n : ℕ, IsClosed (C n) := fun n ↦
    isClosed_eq ((continuous_shift F).iterate (n + 1)) continuous_id
  have hC_cov : (⋃ n : ℕ, C n) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    have hx_per := isPeriodicPt_shift_of_forall_isOrbit_isPeriodicOrbit hF_ne hper x
    obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hx_per
    refine Set.mem_iUnion.mpr ⟨m - 1, ?_⟩
    change (shift F)^[m - 1 + 1] x = x
    rw [show m - 1 + 1 = m by omega]
    exact hfp.eq
  obtain ⟨N, hN_int⟩ := nonempty_interior_of_iUnion_of_closed hC_cl hC_cov
  obtain ⟨x₀, hx₀⟩ := hN_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let M : ℕ := N + 1
  have hM_pos : 0 < M := Nat.succ_pos N
  have hx₀_fix : ∀ y ∈ Metric.ball x₀ r, (shift F)^[M] y = y := fun y hy ↦
    interior_subset (hr_ball hy)
  intro ⟨δ, hδ, hsens⟩
  have hcont : ∀ k : Fin M, ContinuousAt ((shift F)^[k.val]) x₀ := fun k ↦
    ((continuous_shift F).iterate k.val).continuousAt
  have hball_k : ∀ k : Fin M, ∃ ε > (0 : ℝ),
      ∀ y ∈ Metric.ball x₀ ε, dist ((shift F)^[k.val] x₀) ((shift F)^[k.val] y) < δ := fun k ↦ by
    obtain ⟨ε, hε, hk⟩ := Metric.continuousAt_iff.mp (hcont k) δ hδ
    exact ⟨ε, hε, fun y hy ↦ by rw [dist_comm]; exact hk hy⟩
  classical
  choose εk hεk_pos hεk_lt using hball_k
  let ε : ℝ := min r (Finset.univ.inf' Finset.univ_nonempty εk)
  have hε_pos : 0 < ε := by
    refine lt_min hr_pos ?_
    rw [Finset.lt_inf'_iff]
    intro k _
    exact hεk_pos k
  obtain ⟨y, hy_dist, n, hdist⟩ := hsens x₀ ε hε_pos
  have hy : y ∈ Metric.ball x₀ ε := Metric.mem_ball.mpr hy_dist
  have hy_r : y ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left _ _) hy
  have hy_k : ∀ k : Fin M, y ∈ Metric.ball x₀ (εk k) := fun k ↦
    Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))) hy
  let k : Fin M := ⟨n % M, Nat.mod_lt n hM_pos⟩
  have hpow_fix : ∀ z : InverseLimit F, (shift F)^[M] z = z →
      ∀ q : ℕ, (shift F)^[q * M] z = z := fun z hz q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hz, ih]
  have hx₀_per : (shift F)^[n] x₀ = (shift F)^[k.val] x₀ := by
    conv_lhs => rw [← Nat.mod_add_div n M, Nat.mul_comm, Function.iterate_add_apply,
      hpow_fix x₀ (hx₀_fix x₀ (Metric.mem_ball_self hr_pos)) (n / M)]
  have hy_per : (shift F)^[n] y = (shift F)^[k.val] y := by
    conv_lhs => rw [← Nat.mod_add_div n M, Nat.mul_comm, Function.iterate_add_apply,
      hpow_fix y (hx₀_fix y hy_r) (n / M)]
  rw [hx₀_per, hy_per] at hdist
  exact (hεk_lt k y (hy_k k)).not_ge hdist.le

end AllPeriodicRigidity

end HierarchyAndRigidity

/-! ### Banks's theorem for set-valued and single-valued maps and Devaney chaos descent -/

section BanksTheorem

private lemma isOpen_iInter_preimage_iterate {X : Type*} [MetricSpace X] {F : X → Set X}
    (hF_lsc : LowerHemicontinuous F) (q : ℕ → X) (n : ℕ) {δ : ℝ} :
    IsOpen (⋂ i : Fin (n + 1), SetValuedMap.preimage (iterate F i.val) (Metric.ball (q i.val) δ)) :=
  isOpen_iInter_of_finite fun i ↦
    isOpen_preimage_iterate hF_lsc i.val Metric.isOpen_ball

private lemma isSensitive_case_disjoint {X : Type*} [MetricSpace X] {F : X → Set X}
    (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_lsc : LowerHemicontinuous F)
    (htr : IsTransitive F) (hdense : Dense (periodicPts F))
    {s₁ s₂ : ℕ → X} {m₁ m₂ : ℕ}
    (hs₁ : IsPeriodicOrbitWith F m₁ s₁) (hs₂ : IsPeriodicOrbitWith F m₂ s₂)
    (hdisj : ∀ i j : ℕ, s₁ i ≠ s₂ j) :
    IsSensitive F := by
  let S : Finset (ℕ × ℕ) := Finset.range m₁ ×ˢ Finset.range m₂
  have hSne : S.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hs₁.1, Finset.mem_range.mpr hs₂.1⟩⟩
  obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ := S.exists_min_image (fun p : ℕ × ℕ ↦ dist (s₁ p.1) (s₂ p.2)) hSne
  let δ₀ : ℝ := dist (s₁ i₀) (s₂ j₀)
  have hδ₀ : 0 < δ₀ := dist_pos.mpr (hdisj i₀ j₀)
  have hδ₀_le : ∀ i j : ℕ, δ₀ ≤ dist (s₁ i) (s₂ j) := fun i j ↦ by
    rw [← hs₁.apply_mod i, ← hs₂.apply_mod j]
    exact hmin (i % m₁, j % m₂) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt i hs₁.1), Finset.mem_range.mpr (Nat.mod_lt j hs₂.1)⟩)
  let δ : ℝ := δ₀ / 8
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x ε hε s hs ↦ ?_⟩
  have hfar : (∀ i : ℕ, 4 * δ ≤ dist x (s₁ i)) ∨ (∀ j : ℕ, 4 * δ ≤ dist x (s₂ j)) := by
    by_cases h1 : ∀ i : ℕ, 4 * δ ≤ dist x (s₁ i)
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      refine Or.inr fun j ↦ ?_
      have htri : δ₀ ≤ dist (s₁ i) x + dist x (s₂ j) :=
        (hδ₀_le i j).trans (dist_triangle (s₁ i) x (s₂ j))
      rw [dist_comm (s₁ i) x] at htri
      linarith [show δ₀ = 8 * δ by dsimp [δ]; ring]
  have hchoose_q : ∀ q : ℕ → X, ∀ mq : ℕ, IsPeriodicOrbitWith F mq q →
      (∀ i : ℕ, 4 * δ ≤ dist x (q i)) →
      ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧ ∃ n : ℕ, 1 ≤ n ∧
        δ < dist (s n) (t n) := fun q mq hq hq_far ↦ by
    let ε' : ℝ := min ε δ
    have hε' : 0 < ε' := lt_min hε hδ
    obtain ⟨p₀, hp₀_ball, hp₀_per⟩ :=
      hdense.inter_open_nonempty (Metric.ball x ε') Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self hε'⟩
    obtain ⟨p, hp0, n, hn_pos, hstep_p, hper_p⟩ := mem_periodicPts_iff.mp hp₀_per
    have hp_with : IsPeriodicOrbitWith F n p := ⟨hn_pos, hstep_p, hper_p⟩
    let U : Set X := ⋂ i : Fin (n + 1),
      SetValuedMap.preimage (iterate F i.val) (Metric.ball (q i.val) δ)
    have hU_open : IsOpen U := isOpen_iInter_preimage_iterate hF_lsc q n
    have hq_orb : IsOrbit F (q 0) q := ⟨rfl, hq.2.1⟩
    have hU_ne : U.Nonempty := ⟨q 0, Set.mem_iInter.mpr fun i ↦
      SetValuedMap.mem_preimage_iff.mpr
        ⟨q i.val, hq_orb.apply_mem_iterate i.val, Metric.mem_ball_self hδ⟩⟩
    obtain ⟨k, hk_pos, y, hy_ball, t₀, ht₀_orb, ht₀_U⟩ :=
      htr (Metric.ball x ε') U Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε'⟩ hU_open hU_ne
    let j : ℕ := k / n + 1
    let r : ℕ := j * n - k
    have hkn_lt : k < j * n := by
      simpa [j, Nat.mul_comm] using Nat.lt_mul_div_succ k hn_pos
    have hr_le : r ≤ n := by
      have hdiv_le : (k / n) * n ≤ k := Nat.div_mul_le_self k n
      dsimp only [r, j]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hr_mem : t₀ k ∈ SetValuedMap.preimage (iterate F r) (Metric.ball (q r) δ) :=
      Set.mem_iInter.mp ht₀_U ⟨r, Nat.lt_succ_of_le hr_le⟩
    obtain ⟨w, hw_iter, hw_ball⟩ := SetValuedMap.mem_preimage_iff.mp hr_mem
    obtain ⟨u, hu_orb, hu_r⟩ := exists_isOrbit_of_mem_iterate hF_ne hw_iter
    let t : ℕ → X := fun i ↦ if i ≤ k then t₀ i else u (i - k)
    have ht_orb : IsOrbit F y t := by
      refine ⟨by simpa [t] using ht₀_orb.1, fun i ↦ ?_⟩
      by_cases hi1 : i + 1 ≤ k
      · have hi0 : i ≤ k := Nat.le_of_succ_le hi1
        dsimp only [t]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]
        exact ht₀_orb.2 i
      · by_cases hi0 : i ≤ k
        · have hik : i = k := by omega
          subst hik
          dsimp only [t]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.add_sub_cancel_left]
          have hstep1 := hu_orb.2 0
          simpa [hu_orb.1] using hstep1
        · dsimp only [t]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), show i + 1 - k = (i - k) + 1 by omega]
          exact hu_orb.2 (i - k)
    have htr_val : t (j * n) = w := by
      have hnot : ¬ (j * n ≤ k) := Nat.not_le_of_lt hkn_lt
      dsimp only [t]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      exact hu_r
    have hpjn : p (j * n) = p₀ := by
      have heq := hp_with.apply_add_mul 0 j
      simpa [hp0] using heq
    have hjn_pos : 1 ≤ j * n := by omega
    have hdist_pt : 2 * δ < dist (p (j * n)) (t (j * n)) := by
      have hfar_r : 4 * δ ≤ dist x (q r) := hq_far r
      have hp_lt : dist x (p (j * n)) < δ := by
        rw [hpjn, dist_comm]
        exact (Metric.mem_ball.mp hp₀_ball).trans_le (min_le_right _ _)
      have ht_lt : dist (t (j * n)) (q r) < δ := by
        rw [htr_val]
        exact Metric.mem_ball.mp hw_ball
      have htri : dist x (q r) ≤
          dist x (p (j * n)) + dist (p (j * n)) (t (j * n)) + dist (t (j * n)) (q r) :=
        calc
          dist x (q r) ≤ dist x (t (j * n)) + dist (t (j * n)) (q r) := dist_triangle _ _ _
          _ ≤ (dist x (p (j * n)) + dist (p (j * n)) (t (j * n))) + dist (t (j * n)) (q r) :=
                add_le_add_left (dist_triangle _ _ _) _
      linarith
    have htri_s : dist (p (j * n)) (t (j * n)) ≤
        dist (s (j * n)) (p (j * n)) + dist (s (j * n)) (t (j * n)) := by
      rw [dist_comm (s (j * n)) (p (j * n))]
      exact dist_triangle (p (j * n)) (s (j * n)) (t (j * n))
    by_cases hst : δ < dist (s (j * n)) (t (j * n))
    · exact ⟨y, Metric.ball_subset_ball (min_le_left _ _) hy_ball, t, ht_orb, j * n, hjn_pos, hst⟩
    · have hsp : δ < dist (s (j * n)) (p (j * n)) := by linarith
      exact ⟨p₀, Metric.ball_subset_ball (min_le_left _ _) hp₀_ball, p, ⟨hp0, hstep_p⟩,
        j * n, hjn_pos, hsp⟩
  rcases hfar with h1 | h2
  · exact hchoose_q s₁ m₁ hs₁ h1
  · exact hchoose_q s₂ m₂ hs₂ h2

private lemma isSensitive_of_branching {X : Type*} [PseudoMetricSpace X] {F : X → Set X}
    (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_lsc : LowerHemicontinuous F)
    (htr : IsTransitive F) {a b₁ b₂ : X} (hb₁ : b₁ ∈ F a) (hb₂ : b₂ ∈ F a)
    (hpos : 0 < dist b₁ b₂) :
    IsSensitive F := by
  let δ : ℝ := dist b₁ b₂ / 4
  have hδ : 0 < δ := by positivity
  let W : Set X :=
    SetValuedMap.preimage F (Metric.ball b₁ δ) ∩ SetValuedMap.preimage F (Metric.ball b₂ δ)
  have hW_open : IsOpen W :=
    (lowerHemicontinuous_iff_isOpen_preimage.mp hF_lsc Metric.isOpen_ball).inter
      (lowerHemicontinuous_iff_isOpen_preimage.mp hF_lsc Metric.isOpen_ball)
  have hW_ne : W.Nonempty := ⟨a,
    SetValuedMap.mem_preimage_iff.mpr ⟨b₁, hb₁, Metric.mem_ball_self hδ⟩,
    SetValuedMap.mem_preimage_iff.mpr ⟨b₂, hb₂, Metric.mem_ball_self hδ⟩⟩
  refine ⟨δ, hδ, fun x ε hε s hs ↦ ?_⟩
  obtain ⟨k, _, y, hy_ball, t₀, ht₀_orb, ht₀_W⟩ :=
    htr (Metric.ball x ε) W Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩ hW_open hW_ne
  obtain ⟨z₁, hz₁_F, hz₁_ball⟩ := SetValuedMap.mem_preimage_iff.mp ht₀_W.1
  obtain ⟨z₂, hz₂_F, hz₂_ball⟩ := SetValuedMap.mem_preimage_iff.mp ht₀_W.2
  have hz₁_iter : z₁ ∈ iterate F 1 (t₀ k) := by simpa [iterate_one] using hz₁_F
  have hz₂_iter : z₂ ∈ iterate F 1 (t₀ k) := by simpa [iterate_one] using hz₂_F
  obtain ⟨u₁, hu₁_orb, hu₁_1⟩ := exists_isOrbit_of_mem_iterate hF_ne hz₁_iter
  obtain ⟨u₂, hu₂_orb, hu₂_1⟩ := exists_isOrbit_of_mem_iterate hF_ne hz₂_iter
  let extendOrbit : (ℕ → X) → (ℕ → X) := fun u i ↦ if i ≤ k then t₀ i else u (i - k)
  have h_ext : ∀ u : ℕ → X, IsOrbit F (t₀ k) u → IsOrbit F y (extendOrbit u) := fun u hu ↦ by
    refine ⟨by simp [extendOrbit, ht₀_orb.1], fun i ↦ ?_⟩
    by_cases hi1 : i + 1 ≤ k
    · have hi0 : i ≤ k := Nat.le_of_succ_le hi1
      dsimp only [extendOrbit]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]
      exact ht₀_orb.2 i
    · by_cases hi0 : i ≤ k
      · have hik : i = k := by omega
        subst hik
        dsimp only [extendOrbit]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.add_sub_cancel_left]
        simpa [hu.1] using hu.2 0
      · dsimp only [extendOrbit]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), show i + 1 - k = (i - k) + 1 by omega]
        exact hu.2 (i - k)
  let t₁ := extendOrbit u₁
  let t₂ := extendOrbit u₂
  have ht₁_val : t₁ (k + 1) = z₁ := by
    dsimp only [t₁, extendOrbit]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_succ_le_self k)), Nat.add_sub_cancel_left]
    exact hu₁_1
  have ht₂_val : t₂ (k + 1) = z₂ := by
    dsimp only [t₂, extendOrbit]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_succ_le_self k)), Nat.add_sub_cancel_left]
    exact hu₂_1
  have hsum : 4 * δ < 2 * δ + dist (s (k + 1)) z₁ + dist (s (k + 1)) z₂ := by
    have htri1 : dist b₁ b₂ ≤ dist b₁ z₁ + dist z₁ (s (k + 1)) + dist (s (k + 1)) z₂ + dist z₂ b₂ :=
      calc
        dist b₁ b₂ ≤ dist b₁ (s (k + 1)) + dist (s (k + 1)) b₂ := dist_triangle _ _ _
        _ ≤ (dist b₁ z₁ + dist z₁ (s (k + 1))) + (dist (s (k + 1)) z₂ + dist z₂ b₂) :=
              add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
        _ = dist b₁ z₁ + dist z₁ (s (k + 1)) + dist (s (k + 1)) z₂ + dist z₂ b₂ := by ring
    have hz1 : dist b₁ z₁ < δ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz₁_ball
    have hz2 : dist z₂ b₂ < δ := Metric.mem_ball.mp hz₂_ball
    rw [dist_comm z₁ (s (k + 1))] at htri1
    linarith [show dist b₁ b₂ = 4 * δ by dsimp [δ]; ring]
  by_cases h1 : δ < dist (s (k + 1)) (t₁ (k + 1))
  · exact ⟨y, hy_ball, t₁, h_ext u₁ hu₁_orb, k + 1, Nat.le_add_left 1 k, h1⟩
  · have h2 : δ < dist (s (k + 1)) (t₂ (k + 1)) := by
      rw [ht₁_val] at h1
      rw [ht₂_val]
      linarith
    exact ⟨y, hy_ball, t₂, h_ext u₂ hu₂_orb, k + 1, Nat.le_add_left 1 k, h2⟩

/-- **Set-valued Banks theorem**: on an infinite metric space `X`, any nonempty-valued, lower
hemicontinuous, transitive set-valued map `F : X → Set X` with dense periodic points is
sensitive. -/
theorem isSensitive_of_lowerHemicontinuous {X : Type*} [MetricSpace X] [Infinite X]
    {F : X → Set X} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_lsc : LowerHemicontinuous F)
    (htr : IsTransitive F) (hdense : Dense (periodicPts F)) :
    IsSensitive F := by
  by_cases hdisj : ∃ (s₁ s₂ : ℕ → X) (m₁ m₂ : ℕ),
      IsPeriodicOrbitWith F m₁ s₁ ∧ IsPeriodicOrbitWith F m₂ s₂ ∧ ∀ i j : ℕ, s₁ i ≠ s₂ j
  · obtain ⟨s₁, s₂, m₁, m₂, hs₁, hs₂, hij⟩ := hdisj
    exact isSensitive_case_disjoint hF_ne hF_lsc htr hdense hs₁ hs₂ hij
  · push Not at hdisj
    obtain ⟨q₀, _, hq₀_per⟩ :=
      hdense.inter_open_nonempty Set.univ isOpen_univ ⟨Classical.arbitrary X, Set.mem_univ _⟩
    obtain ⟨q, _, mq, hmq, hq_step, hq_per⟩ := mem_periodicPts_iff.mp hq₀_per
    have hq_with : IsPeriodicOrbitWith F mq q := ⟨hmq, hq_step, hq_per⟩
    let R : Set X := Set.range q
    have hR_fin : R.Finite := by
      have heq : R = q '' (Finset.range mq : Set ℕ) := by
        ext z
        simp only [R, Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_range]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i % mq, Nat.mod_lt i hmq, by rw [hq_with.apply_mod, hi]⟩,
          fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
      rw [heq]
      exact (Finset.finite_toSet _).image q
    have hbranch : ∃ a ∈ R, ∃ b₁ ∈ F a, ∃ b₂ ∈ F a, b₁ ≠ b₂ := by
      by_contra hsub
      push Not at hsub
      have hsub_all : periodicPts F ⊆ R := fun p hp ↦ by
        obtain ⟨sp, hsp0, mp, hmp, hsp_step, hsp_per⟩ := mem_periodicPts_iff.mp hp
        have hsp_with : IsPeriodicOrbitWith F mp sp := ⟨hmp, hsp_step, hsp_per⟩
        obtain ⟨i, j, hij⟩ := hdisj sp q mp mq hsp_with hq_with
        have hagree : ∀ k : ℕ, sp (i + k) = q (j + k) := fun k ↦ by
          induction k with
          | zero => simpa using hij
          | succ k ih =>
            have h1 : sp (i + k + 1) ∈ F (sp (i + k)) := hsp_step (i + k)
            have h2 : q (j + k + 1) ∈ F (q (j + k)) := hq_step (j + k)
            rw [ih] at h1
            simpa [Nat.add_assoc] using hsub (q (j + k)) ⟨j + k, rfl⟩ _ h1 _ h2
        let k : ℕ := (i / mp + 1) * mp - i
        have hik : i + k = (i / mp + 1) * mp := by
          have hle : i < (i / mp + 1) * mp := by
            simpa [Nat.mul_comm] using Nat.lt_mul_div_succ i hmp
          omega
        refine ⟨j + k, ?_⟩
        rw [← hagree k, hik, ← hsp0, ← zero_add ((i / mp + 1) * mp)]
        exact hsp_with.apply_add_mul 0 (i / mp + 1)
      have hcl : (Set.univ : Set X) ⊆ R := by
        rw [← hdense.closure_eq]
        exact closure_minimal hsub_all hR_fin.isClosed
      exact Set.infinite_univ (hR_fin.subset hcl)
    obtain ⟨a, _, b₁, hb₁, b₂, hb₂, hne⟩ := hbranch
    exact isSensitive_of_branching hF_ne hF_lsc htr hb₁ hb₂ (dist_pos.mpr hne)

end BanksTheorem

end SetValuedMap

namespace Dynamics

/-- **Single-valued Banks theorem**: on an infinite metric space `X`, every continuous,
positively topologically transitive map `f : X → X` with dense periodic points is sensitive. -/
theorem isSensitive_of_isPositivelyTransitive {X : Type*} [MetricSpace X] [Infinite X]
    {f : X → X} (hf : Continuous f) (htr : IsPositivelyTransitive f)
    (hdense : Dense (Function.periodicPts f)) :
    IsSensitive f :=
  isSensitive_iff_hasSensitiveDependence.mpr
    (hasSensitiveDependence_of_isTopologicallyTransitive_dense_periodicPts
      hf htr.isTopologicallyTransitive hdense)

end Dynamics

namespace SetValuedMap

section BanksTheorem

/-- Sharpness of the infinity hypothesis in Banks's theorem: on the two-point metric space
`({0, 1} : Set ℝ)`, `Dynamics.twoPointSwap` and its set-valued embedding
`x ↦ {Dynamics.twoPointSwap x}` are hemicontinuous (both upper and lower), transitive, and have
dense periodic points, yet fail sensitivity. -/
theorem exists_twoPoint_not_isSensitive :
    let F : ({(0 : ℝ), 1} : Set ℝ) → Set ({(0 : ℝ), 1} : Set ℝ) :=
      fun x ↦ {Dynamics.twoPointSwap x}
    UpperHemicontinuous F ∧
      LowerHemicontinuous F ∧
      IsTransitive F ∧
      Dense (periodicPts F) ∧
      ¬ IsSensitive F ∧
      ¬ Dynamics.IsSensitive Dynamics.twoPointSwap := by
  intro F
  have hnot_sv : ¬ Dynamics.IsSensitive Dynamics.twoPointSwap :=
    Dynamics.isSensitive_iff_hasSensitiveDependence.not.mpr
      Dynamics.not_hasSensitiveDependence_twoPointSwap
  have hpos_tr : Dynamics.IsPositivelyTransitive Dynamics.twoPointSwap :=
    (Dynamics.isPositivelyTransitive_iff_isTopologicallyTransitive_of_continuous
      Dynamics.continuous_twoPointSwap).mpr Dynamics.isTopologicallyTransitive_twoPointSwap
  refine ⟨Dynamics.continuous_twoPointSwap.upperHemicontinuous,
    Dynamics.continuous_twoPointSwap.lowerHemicontinuous,
    (isTransitive_singleton_iff Dynamics.twoPointSwap).mpr hpos_tr,
    ?_,
    (isSensitive_singleton_iff Dynamics.twoPointSwap).not.mpr hnot_sv,
    hnot_sv⟩
  rw [periodicPts_singleton_eq]
  exact Dynamics.dense_periodicPts_twoPointSwap

/-- **Descent of Devaney chaos from the generalized inverse limit**: on a compact metric space `X`
(whether infinite or finite), if `F : X → Set X` is lower hemicontinuous with nonempty values and
$F(X) = X$, and `SetValuedMap.shift F` is positively Devaney chaotic on
`SetValuedMap.InverseLimit F`, then `F` is Devaney chaotic on `X`. -/
theorem isDevaneyChaotic_of_isDevaneyChaotic_shift {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_lsc : LowerHemicontinuous F)
    (hsurj : SetValuedMap.image F Set.univ = Set.univ)
    (hchaos : Dynamics.IsPositivelyDevaneyChaotic (shift F)) :
    IsDevaneyChaotic F := by
  have htr : IsTransitive F :=
    isTransitive_of_isPositivelyTransitive_shift hF_ne hsurj hchaos.isPositivelyTransitive
  have hdense : Dense (periodicPts F) :=
    dense_periodicPts_of_dense_periodicPts_shift hsurj hchaos.dense_periodicPts
  refine ⟨htr, hdense, ?_⟩
  by_cases hinf : Infinite X
  · exact isSensitive_of_lowerHemicontinuous hF_ne hF_lsc htr hdense
  · rw [not_infinite_iff_finite] at hinf
    rcases isEmpty_or_nonempty X with hempty | hne
    · refine ⟨1, zero_lt_one, fun x ↦ IsEmpty.elim hempty x⟩
    · have : Nonempty (InverseLimit F) := nonempty_inverseLimit hsurj
      have hinv_inf : Infinite (InverseLimit F) := by
        rw [← not_finite_iff_infinite]
        intro hfin
        classical
        let _ : Fintype (InverseLimit F) := Fintype.ofFinite (InverseLimit F)
        obtain ⟨δ, hδ, hsens⟩ := hchaos.isSensitive
        obtain ⟨x₀⟩ := ‹Nonempty (InverseLimit F)›
        have hiso : ∃ ε > (0 : ℝ), ∀ y : InverseLimit F, y ∈ Metric.ball x₀ ε → y = x₀ := by
          by_cases hsub : Subsingleton (InverseLimit F)
          · exact ⟨1, zero_lt_one, fun y _ ↦ Subsingleton.elim y x₀⟩
          · rw [not_subsingleton_iff_nontrivial] at hsub
            let S : Finset (InverseLimit F) := Finset.univ.erase x₀
            have hSne : S.Nonempty := by
              obtain ⟨y, hy⟩ := exists_ne x₀
              exact ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩
            obtain ⟨y₀, hy₀, hmin⟩ := S.exists_min_image (fun y ↦ dist x₀ y) hSne
            have hy₀' : y₀ ≠ x₀ := (Finset.mem_erase.mp hy₀).1
            refine ⟨dist x₀ y₀, dist_pos.mpr hy₀'.symm, fun y hy ↦ ?_⟩
            by_contra hyne
            have hle : dist x₀ y₀ ≤ dist x₀ y :=
              hmin y (Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ y⟩)
            rw [Metric.mem_ball, dist_comm] at hy
            linarith
        obtain ⟨ε, hε, hball⟩ := hiso
        obtain ⟨y, hy_dist, _, hdist⟩ := hsens x₀ ε hε
        rw [hball y (Metric.mem_ball.mpr hy_dist), dist_self] at hdist
        linarith
      have hbranch : ∃ a : X, ∃ b₁ ∈ F a, ∃ b₂ ∈ F a, b₁ ≠ b₂ := by
        by_contra hsub
        push Not at hsub
        let f : X → X := fun a ↦ (hF_ne a).some
        have hf_eq : ∀ a : X, F a = {f a} := fun a ↦
          Set.eq_singleton_iff_unique_mem.mpr
            ⟨(hF_ne a).some_mem, fun b hb ↦ hsub a b hb (f a) (hF_ne a).some_mem⟩
        have hf_surj : Function.Surjective f := fun y ↦ by
          have hy : y ∈ SetValuedMap.image F Set.univ := by rw [hsurj]; exact Set.mem_univ y
          obtain ⟨a, _, hya⟩ := SetValuedMap.mem_image_iff.mp hy
          rw [hf_eq, Set.mem_singleton_iff] at hya
          exact ⟨a, hya.symm⟩
        have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
        have hproj0_inj : Function.Injective (InverseLimit.proj (F := F) 0) := by
          intro x y hxy
          ext i
          induction i with
          | zero => exact hxy
          | succ i ih =>
            have hx := x.coherent i
            have hy := y.coherent i
            rw [hf_eq, Set.mem_singleton_iff] at hx hy
            exact hf_inj (hx.symm.trans (ih.trans hy))
        exact (not_finite_iff_infinite.mpr hinv_inf) (Finite.of_injective _ hproj0_inj)
      obtain ⟨a, b₁, hb₁, b₂, hb₂, hne⟩ := hbranch
      exact isSensitive_of_branching hF_ne hF_lsc htr hb₁ hb₂ (dist_pos.mpr hne)

/-- **Descent of Devaney chaos from the generalized inverse limit (metric Devaney chaos form)**:
if `F : X → Set X` on a compact metric space `X` is lower hemicontinuous with nonempty values and
$F(X) = X$, and `SetValuedMap.shift F` satisfies `Dynamics.IsMetricDevaneyChaotic`, then `F` is
Devaney chaotic on `X`. -/
theorem isDevaneyChaotic_of_isMetricDevaneyChaotic_shift {X : Type*} [MetricSpace X]
    [CompactSpace X] {F : X → Set X} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hF_lsc : LowerHemicontinuous F)
    (hsurj : SetValuedMap.image F Set.univ = Set.univ)
    (hchaos : Dynamics.IsMetricDevaneyChaotic (shift F)) :
    IsDevaneyChaotic F :=
  isDevaneyChaotic_of_isDevaneyChaotic_shift hF_ne hF_lsc hsurj
    hchaos.isPositivelyDevaneyChaotic

end BanksTheorem

end SetValuedMap

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

namespace Dynamics

/-- Positive witness for `Dynamics.IsPositivelyTransitive` on `Bool`. -/
theorem exists_isPositivelyTransitive :
    ∃ f : Bool → Bool, IsPositivelyTransitive f := by
  refine ⟨Bool.not, fun U V _ ⟨u, hu⟩ _ ⟨v, hv⟩ ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨2, by omega, u, ⟨u, hu, by cases u <;> rfl⟩, hv⟩
  · refine ⟨1, le_rfl, v, ⟨u, hu, ?_⟩, hv⟩
    cases u <;> cases v <;> simp_all

/-- Negative witness for `Dynamics.IsPositivelyTransitive` on `Bool`. -/
theorem exists_not_isPositivelyTransitive :
    ∃ f : Bool → Bool, ¬ IsPositivelyTransitive f := by
  refine ⟨id, fun h ↦ ?_⟩
  obtain ⟨n, _, y, ⟨x, hx, hxy⟩, hy⟩ :=
    h {true} {false} (isOpen_discrete _) ⟨true, rfl⟩ (isOpen_discrete _) ⟨false, rfl⟩
  simp only [Function.iterate_id, id_eq, Set.mem_singleton_iff] at hx hy hxy
  rw [hx] at hxy
  exact Bool.noConfusion (hxy.trans hy)

end Dynamics

namespace SetValuedMap

/-- Positive witness for `SetValuedMap.IsStronglySensitive` on `ℝ`. -/
theorem exists_isStronglySensitive :
    ∃ F : ℝ → Set ℝ, IsStronglySensitive F := by
  let f : ℝ → ℝ := fun x ↦ 2 * x
  refine ⟨fun x ↦ {f x}, (isStronglySensitive_singleton_iff f).mpr ?_⟩
  rw [Dynamics.isSensitive_iff]
  refine ⟨1, zero_lt_one, fun x ε hε ↦ ?_⟩
  let y : ℝ := x + ε / 2
  have hy : dist y x < ε := by
    rw [Real.dist_eq, show y - x = ε / 2 by dsimp [y]; ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨n, hn_gt⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
  have hiter : ∀ k : ℕ, ∀ z : ℝ, f^[k] z = (2 : ℝ) ^ k * z := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [Function.iterate_succ_apply', ih, pow_succ']; dsimp [f]; ring
  refine ⟨y, hy, n, ?_⟩
  rw [hiter, hiter, Real.dist_eq, show (2 : ℝ) ^ n * x - (2 : ℝ) ^ n * y =
    -((2 : ℝ) ^ n * (ε / 2)) by dsimp [y]; ring, abs_neg, abs_of_pos (by positivity)]
  have hmul := mul_lt_mul_of_pos_right hn_gt (half_pos hε)
  have heq : 2 / ε * (ε / 2) = 1 := by field_simp [hε.ne']
  linarith

/-- Negative witness for `SetValuedMap.IsStronglySensitive` on `ℝ`. -/
theorem exists_not_isStronglySensitive :
    ∃ F : ℝ → Set ℝ, ¬ IsStronglySensitive F :=
  ⟨fun _ ↦ Set.univ, not_isStronglySensitive_of_apply_eq_univ (x := (0 : ℝ)) rfl⟩

end SetValuedMap

end Witnesses
