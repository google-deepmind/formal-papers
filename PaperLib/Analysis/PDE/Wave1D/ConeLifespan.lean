/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Backward Light Cones and Lipschitz Lifespan Domains in 1D

This module develops the space-time geometry of backward light cones and maximal lifespan
domains for one-dimensional wave propagation at speed $c > 0$.

## Main declarations

* `Wave1D.backwardLightCone`, `Wave1D.closedBackwardLightCone`,
  `Wave1D.coneLifespanDomain`, `Wave1D.IsConeUnionDomain`: half-open and closed backward light
  cones, lifespan domains $\{(t, x) \mid 0 \le t < T(x)\}$, and cone-union domains.
* `Wave1D.backwardLightCone_nonempty_iff`, `Wave1D.backwardLightCone_subset_Ici_prod`,
  `Wave1D.closedBackwardLightCone_subset_Ici_prod`,
  `Wave1D.backwardLightCone_subset_closedBackwardLightCone`,
  `Wave1D.isOpen_backwardLightCone_inter_Ioi`, `Wave1D.backwardLightCone_downward_closed`,
  `Wave1D.closedBackwardLightCone_downward_closed`: nonemptiness, open positive-time interior,
  and downward light-cone closure of backward light cones.
* `Wave1D.isConeUnionDomain_iUnion_cones`, `Wave1D.IsConeUnionDomain.downward_closed`,
  `Wave1D.IsConeUnionDomain.isOpen_inter_Ioi`: union construction, downward closure, and
  openness of the positive-time interior for cone-union domains.
* `Wave1D.lipschitz_iff_cone_downward_closed`, `Wave1D.isConeUnionDomain_coneLifespanDomain`:
  equivalence between $1/c$-Lipschitz continuity of a positive lifespan profile $T$ and
  backward-cone downward closure of its lifespan domain.
* `Wave1D.eq_Ici_or_existsUnique_lipschitz_coneLifespanDomain`: dichotomy showing that every
  cone-union domain is either the global half-plane $[0, \infty) \times \mathbb{R}$ or the
  lifespan domain of a unique positive $1/c$-Lipschitz profile $T : \mathbb{R} \to \mathbb{R}$.
* `Wave1D.isConeUnionDomain_global_witness`, `Wave1D.isConeUnionDomain_lipschitz_witness`,
  `Wave1D.coneLifespanDomain_lipschitz_witness_ne_global`,
  `Wave1D.not_isConeUnionDomain_slab_closed_top_witness`: non-vacuity and sharpness witnesses.

## References

* Jean-Pierre Eckmann, Farbod Hassani, Hatem Zaag, *Instabilities Appearing in Cosmological
  Effective Field theories: When and How?*, arXiv:2205.01055 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace Wave1D

open Filter Function Set Topology

/-! ### 1. Backward Light Cones, Lifespan Domains, and Cone-Union Domains -/

section ConeDefinitions

/-- Half-open backward light cone of propagation speed `c` and apex `(t₀, x₀)`:
`{(t, x) | 0 ≤ t ∧ c * t + |x - x₀| < c * t₀}`. -/
@[expose] def backwardLightCone (c t₀ x₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ c * p.1 + |p.2 - x₀| < c * t₀}

/-- Definitional unfolding of `backwardLightCone`. -/
theorem backwardLightCone_def (c t₀ x₀ : ℝ) :
    backwardLightCone c t₀ x₀ = {p | 0 ≤ p.1 ∧ c * p.1 + |p.2 - x₀| < c * t₀} :=
  rfl

/-- Membership characterization for `backwardLightCone`. -/
@[simp, grind =]
theorem mem_backwardLightCone_iff {c t₀ x₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ backwardLightCone c t₀ x₀ ↔ 0 ≤ p.1 ∧ c * p.1 + |p.2 - x₀| < c * t₀ :=
  Iff.rfl

/-- Closed backward light cone of propagation speed `c` and apex `(t₀, x₀)`:
`{(t, x) | 0 ≤ t ∧ t ≤ t₀ ∧ |x - x₀| ≤ c * (t₀ - t)}`. -/
@[expose] def closedBackwardLightCone (c t₀ x₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ t₀ ∧ |p.2 - x₀| ≤ c * (t₀ - p.1)}

/-- Definitional unfolding of `closedBackwardLightCone`. -/
theorem closedBackwardLightCone_def (c t₀ x₀ : ℝ) :
    closedBackwardLightCone c t₀ x₀ =
      {p | 0 ≤ p.1 ∧ p.1 ≤ t₀ ∧ |p.2 - x₀| ≤ c * (t₀ - p.1)} :=
  rfl

/-- Membership characterization for `closedBackwardLightCone`. -/
@[simp, grind =]
theorem mem_closedBackwardLightCone_iff {c t₀ x₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ closedBackwardLightCone c t₀ x₀ ↔
      0 ≤ p.1 ∧ p.1 ≤ t₀ ∧ |p.2 - x₀| ≤ c * (t₀ - p.1) :=
  Iff.rfl

/-- Space-time domain determined by a lifespan profile `T : ℝ → ℝ`:
`{(t, x) | 0 ≤ t ∧ t < T x}`. -/
@[expose] def coneLifespanDomain (T : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < T p.2}

/-- Definitional unfolding of `coneLifespanDomain`. -/
theorem coneLifespanDomain_def (T : ℝ → ℝ) :
    coneLifespanDomain T = {p | 0 ≤ p.1 ∧ p.1 < T p.2} :=
  rfl

/-- Membership characterization for `coneLifespanDomain`. -/
@[simp, grind =]
theorem mem_coneLifespanDomain_iff {T : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ coneLifespanDomain T ↔ 0 ≤ p.1 ∧ p.1 < T p.2 :=
  Iff.rfl

/-- A space-time subset `D ⊆ ℝ × ℝ` is a cone-union domain for speed `c` if it lies in
`[0, ∞) × ℝ`, contains the initial slice `{0} × ℝ`, and every point of `D` belongs to some
half-open backward light cone `backwardLightCone c t₀ x₀` contained in `D`. -/
@[expose] def IsConeUnionDomain (c : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  D ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ ∧
    (∀ x : ℝ, (0, x) ∈ D) ∧
    ∀ p ∈ D, ∃ t₀ x₀, p ∈ backwardLightCone c t₀ x₀ ∧ backwardLightCone c t₀ x₀ ⊆ D

/-- Definitional unfolding of `IsConeUnionDomain`. -/
theorem isConeUnionDomain_def (c : ℝ) (D : Set (ℝ × ℝ)) :
    IsConeUnionDomain c D =
      (D ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ ∧
        (∀ x : ℝ, (0, x) ∈ D) ∧
        ∀ p ∈ D, ∃ t₀ x₀, p ∈ backwardLightCone c t₀ x₀ ∧ backwardLightCone c t₀ x₀ ⊆ D) :=
  rfl

/-- Characterization of `IsConeUnionDomain`. -/
@[simp, grind =]
theorem isConeUnionDomain_iff {c : ℝ} {D : Set (ℝ × ℝ)} :
    IsConeUnionDomain c D ↔
      D ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ ∧
        (∀ x : ℝ, (0, x) ∈ D) ∧
        ∀ p ∈ D, ∃ t₀ x₀, p ∈ backwardLightCone c t₀ x₀ ∧ backwardLightCone c t₀ x₀ ⊆ D :=
  Iff.rfl

/-- Constructor for `IsConeUnionDomain`. -/
theorem IsConeUnionDomain.mk' {c : ℝ} {D : Set (ℝ × ℝ)}
    (hsub : D ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ)
    (hzero : ∀ x : ℝ, (0, x) ∈ D)
    (hcone : ∀ p ∈ D, ∃ t₀ x₀, p ∈ backwardLightCone c t₀ x₀ ∧ backwardLightCone c t₀ x₀ ⊆ D) :
    IsConeUnionDomain c D :=
  ⟨hsub, hzero, hcone⟩

/-- Every point of a cone-union domain has nonnegative time coordinate. -/
theorem IsConeUnionDomain.subset_Ici_prod {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) :
    D ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
  hD.1

/-- Every point on the initial time slice `{0} × ℝ` belongs to a cone-union domain. -/
theorem IsConeUnionDomain.zero_mem {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) (x : ℝ) :
    (0, x) ∈ D :=
  hD.2.1 x

/-- Every point of a cone-union domain lies in a backward light cone contained in `D`. -/
theorem IsConeUnionDomain.exists_cone {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ t₀ x₀, p ∈ backwardLightCone c t₀ x₀ ∧ backwardLightCone c t₀ x₀ ⊆ D :=
  hD.2.2 p hp

end ConeDefinitions

/-! ### 2. Geometric Properties of Backward Light Cones -/

section ConeGeometry

/-- For positive speed `c > 0`, `backwardLightCone c t₀ x₀` is nonempty iff `0 < t₀`. -/
theorem backwardLightCone_nonempty_iff {c t₀ x₀ : ℝ} (hc : 0 < c) :
    (backwardLightCone c t₀ x₀).Nonempty ↔ 0 < t₀ := by
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_backwardLightCone_iff] at hp
    have hct : 0 ≤ c * p.1 := mul_nonneg hc.le hp.1
    have habs : 0 ≤ |p.2 - x₀| := abs_nonneg _
    have hprod : 0 < c * t₀ := by linarith
    exact pos_of_mul_pos_right hprod hc.le
  · intro ht₀
    refine ⟨(0, x₀), ?_⟩
    rw [mem_backwardLightCone_iff]
    refine ⟨le_rfl, ?_⟩
    simp only [mul_zero, sub_self, abs_zero, zero_add]
    exact mul_pos hc ht₀

/-- Every half-open backward light cone lies in `[0, ∞) × ℝ`. -/
theorem backwardLightCone_subset_Ici_prod (c t₀ x₀ : ℝ) :
    backwardLightCone c t₀ x₀ ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
  fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩

/-- Every closed backward light cone lies in `[0, ∞) × ℝ`. -/
theorem closedBackwardLightCone_subset_Ici_prod (c t₀ x₀ : ℝ) :
    closedBackwardLightCone c t₀ x₀ ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
  fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩

/-- For positive speed `c > 0`, every half-open backward light cone is contained in the
corresponding closed backward light cone. -/
theorem backwardLightCone_subset_closedBackwardLightCone {c : ℝ} (hc : 0 < c) (t₀ x₀ : ℝ) :
    backwardLightCone c t₀ x₀ ⊆ closedBackwardLightCone c t₀ x₀ := by
  intro p hp
  rw [mem_backwardLightCone_iff] at hp
  rw [mem_closedBackwardLightCone_iff]
  have habs : 0 ≤ |p.2 - x₀| := abs_nonneg _
  have hlt : p.1 < t₀ := by nlinarith
  exact ⟨hp.1, hlt.le, by linarith⟩

/-- The positive-time part `backwardLightCone c t₀ x₀ ∩ ((0, ∞) × ℝ)` is open in `ℝ × ℝ`. -/
theorem isOpen_backwardLightCone_inter_Ioi (c t₀ x₀ : ℝ) :
    IsOpen (backwardLightCone c t₀ x₀ ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  have heq : backwardLightCone c t₀ x₀ ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) =
      {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | c * p.1 + |p.2 - x₀| < c * t₀} := by
    ext p
    simp only [Set.mem_inter_iff, mem_backwardLightCone_iff, Set.mem_prod, Set.mem_Ioi,
      Set.mem_univ, and_true, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
  rw [heq]
  refine IsOpen.inter (isOpen_lt continuous_const continuous_fst) ?_
  exact isOpen_lt
    ((continuous_const.mul continuous_fst).add (continuous_snd.sub continuous_const).abs)
    continuous_const

/-- Half-open backward light cones are downward closed under the characteristic cone relation:
if `p ∈ backwardLightCone c t₀ x₀`, `0 ≤ q.1`, and `|q.2 - p.2| ≤ c * (p.1 - q.1)`, then
`q ∈ backwardLightCone c t₀ x₀`. -/
theorem backwardLightCone_downward_closed {c t₀ x₀ : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ backwardLightCone c t₀ x₀) (hq1 : 0 ≤ q.1)
    (hcone : |q.2 - p.2| ≤ c * (p.1 - q.1)) :
    q ∈ backwardLightCone c t₀ x₀ := by
  rw [mem_backwardLightCone_iff] at hp ⊢
  refine ⟨hq1, ?_⟩
  have htri : |q.2 - x₀| ≤ |q.2 - p.2| + |p.2 - x₀| := abs_sub_le q.2 p.2 x₀
  linarith [hp.2]

/-- Closed backward light cones are downward closed under the characteristic cone relation for
`c > 0`. -/
theorem closedBackwardLightCone_downward_closed {c t₀ x₀ : ℝ} (hc : 0 < c) {p q : ℝ × ℝ}
    (hp : p ∈ closedBackwardLightCone c t₀ x₀) (hq1 : 0 ≤ q.1)
    (hcone : |q.2 - p.2| ≤ c * (p.1 - q.1)) :
    q ∈ closedBackwardLightCone c t₀ x₀ := by
  rw [mem_closedBackwardLightCone_iff] at hp ⊢
  have hdiff : 0 ≤ p.1 - q.1 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hcone) hc
  have htri : |q.2 - x₀| ≤ |q.2 - p.2| + |p.2 - x₀| := abs_sub_le q.2 p.2 x₀
  exact ⟨hq1, by linarith [hp.2.1], by linarith [hp.2.2]⟩

end ConeGeometry

/-! ### 3. Cone-Union Domains and $1/c$-Lipschitz Lifespan Profiles -/

section ConeUnionProperties

/-- Any union of half-open backward light cones indexed by `S : Set (ℝ × ℝ)` that covers
`{0} × ℝ` (in the sense that for every `x : ℝ` there exists `p ∈ S` with `|x - p.2| < c * p.1`)
is a cone-union domain for speed `c`. -/
theorem isConeUnionDomain_iUnion_cones {c : ℝ} {S : Set (ℝ × ℝ)}
    (hcov : ∀ x : ℝ, ∃ p ∈ S, |x - p.2| < c * p.1) :
    IsConeUnionDomain c (⋃ p ∈ S, backwardLightCone c p.1 p.2) := by
  refine IsConeUnionDomain.mk' ?_ ?_ ?_
  · intro q hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    rcases hq with ⟨p, _, hqp⟩
    exact backwardLightCone_subset_Ici_prod c p.1 p.2 hqp
  · intro x
    rcases hcov x with ⟨p, hpS, hxp⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨p, hpS, ?_⟩
    rw [mem_backwardLightCone_iff]
    refine ⟨le_rfl, ?_⟩
    simpa only [mul_zero, zero_add] using hxp
  · intro q hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    rcases hq with ⟨p, hpS, hqp⟩
    exact ⟨p.1, p.2, hqp,
      Set.subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ backwardLightCone c r.1 r.2) hpS⟩

/-- Every cone-union domain for speed `c` is downward closed under the backward light-cone
relation. -/
theorem IsConeUnionDomain.downward_closed {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) {p q : ℝ × ℝ}
    (hp : p ∈ D) (hq1 : 0 ≤ q.1) (hcone : |q.2 - p.2| ≤ c * (p.1 - q.1)) :
    q ∈ D := by
  rcases hD.exists_cone hp with ⟨t₀, x₀, hp_cone, hsub⟩
  exact hsub (backwardLightCone_downward_closed hp_cone hq1 hcone)

/-- For any cone-union domain `D`, the positive-time slice `D ∩ ((0, ∞) × ℝ)` is open in
`ℝ × ℝ`. -/
theorem IsConeUnionDomain.isOpen_inter_Ioi {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) :
    IsOpen (D ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨hpD, hpIoi⟩
  rcases hD.exists_cone hpD with ⟨t₀, x₀, hp_cone, hsub⟩
  refine ⟨backwardLightCone c t₀ x₀ ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ?_,
    isOpen_backwardLightCone_inter_Ioi c t₀ x₀, ⟨hp_cone, hpIoi⟩⟩
  exact Set.inter_subset_inter_left _ hsub

/-- For a positive lifespan function `T : ℝ → ℝ` and propagation speed `c > 0`, the
$1/c$-Lipschitz condition `∀ x y, c * |T x - T y| ≤ |x - y|` holds if and only if
`coneLifespanDomain T` is downward closed under backward light cones of speed `c`. -/
theorem lipschitz_iff_cone_downward_closed {c : ℝ} {T : ℝ → ℝ}
    (hc : 0 < c) (hT : ∀ x : ℝ, 0 < T x) :
    (∀ x y : ℝ, c * |T x - T y| ≤ |x - y|) ↔
      ∀ p q : ℝ × ℝ, p ∈ coneLifespanDomain T → 0 ≤ q.1 →
        |q.2 - p.2| ≤ c * (p.1 - q.1) → q ∈ coneLifespanDomain T := by
  constructor
  · intro hlip p q hp hq1 hcone
    rw [mem_coneLifespanDomain_iff] at hp ⊢
    refine ⟨hq1, ?_⟩
    have h1 : c * (T p.2 - T q.2) ≤ c * |T p.2 - T q.2| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
    have h2 : c * |T p.2 - T q.2| ≤ |q.2 - p.2| := by
      rw [abs_sub_comm q.2 p.2]
      exact hlip p.2 q.2
    have h3 : c * (T p.2 - T q.2) ≤ c * (p.1 - q.1) := h1.trans (h2.trans hcone)
    have h4 : T p.2 - T q.2 ≤ p.1 - q.1 := le_of_mul_le_mul_left h3 hc
    linarith [hp.2]
  · intro hdown x y
    have hone : ∀ u v : ℝ, c * (T v - T u) ≤ |u - v| := by
      intro u v
      by_contra! hlt
      have hdiv : |u - v| / c < T v - T u := (div_lt_iff₀' hc).mpr hlt
      set t : ℝ := T u + |u - v| / c
      have ht_pos : 0 < t := add_pos_of_pos_of_nonneg (hT u) (div_nonneg (abs_nonneg _) hc.le)
      have ht_lt : t < T v := by dsimp [t]; linarith
      have hp_mem : (t, v) ∈ coneLifespanDomain T := ⟨ht_pos.le, ht_lt⟩
      have hcone : |(u : ℝ) - v| ≤ c * (t - T u) := by
        have hsub : t - T u = |u - v| / c := by dsimp [t]; ring
        rw [hsub, mul_div_cancel₀ _ hc.ne']
      have hq_mem : (T u, u) ∈ coneLifespanDomain T :=
        hdown (t, v) (T u, u) hp_mem (hT u).le hcone
      rw [mem_coneLifespanDomain_iff] at hq_mem
      exact lt_irrefl (T u) hq_mem.2
    rcases le_total (T y) (T x) with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm x y]
      exact hone y x
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact hone x y

/-- If `T : ℝ → ℝ` is everywhere positive and $1/c$-Lipschitz (`c * |T x - T y| ≤ |x - y|`) for
`c > 0`, then `coneLifespanDomain T` is a cone-union domain for speed `c`. -/
theorem isConeUnionDomain_coneLifespanDomain {c : ℝ} {T : ℝ → ℝ}
    (hc : 0 < c) (hT : ∀ x : ℝ, 0 < T x)
    (hlip : ∀ x y : ℝ, c * |T x - T y| ≤ |x - y|) :
    IsConeUnionDomain c (coneLifespanDomain T) := by
  refine IsConeUnionDomain.mk' ?_ ?_ ?_
  · intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  · intro x
    exact ⟨le_rfl, hT x⟩
  · intro p hp
    rw [mem_coneLifespanDomain_iff] at hp
    refine ⟨(p.1 + T p.2) / 2, p.2, ?_, ?_⟩
    · rw [mem_backwardLightCone_iff]
      refine ⟨hp.1, ?_⟩
      simp only [sub_self, abs_zero, add_zero]
      exact mul_lt_mul_of_pos_left (by linarith [hp.2]) hc
    · intro q hq
      rw [mem_backwardLightCone_iff] at hq
      rw [mem_coneLifespanDomain_iff]
      refine ⟨hq.1, ?_⟩
      have h1 : c * (T p.2 - T q.2) ≤ c * |T p.2 - T q.2| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
      have h2 : c * |T p.2 - T q.2| ≤ |q.2 - p.2| := by
        rw [abs_sub_comm q.2 p.2]
        exact hlip p.2 q.2
      have h3 : c * (q.1 + T p.2 - T q.2) < c * ((p.1 + T p.2) / 2) := by
        calc c * (q.1 + T p.2 - T q.2)
            = c * q.1 + c * (T p.2 - T q.2) := by ring
          _ ≤ c * q.1 + |q.2 - p.2| := add_le_add_right (h1.trans h2) _
          _ < c * ((p.1 + T p.2) / 2) := hq.2
      have h4 : q.1 + T p.2 - T q.2 < (p.1 + T p.2) / 2 :=
        lt_of_mul_lt_mul_left h3 hc.le
      linarith [hp.2]

end ConeUnionProperties

/-! ### 4. Dichotomy Theorem for Cone-Union Domains -/

section LifespanDichotomy

private def timeSlice (D : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ :=
  {t : ℝ | (t, x) ∈ D}

private lemma timeSlice_nonempty {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) (x : ℝ) :
    (timeSlice D x).Nonempty :=
  ⟨0, hD.zero_mem x⟩

private lemma timeSlice_downward {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) (hc : 0 < c) {x t₀ t₁ : ℝ}
    (ht₁ : t₁ ∈ timeSlice D x) (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    t₀ ∈ timeSlice D x := by
  have hcone : |((t₀, x) : ℝ × ℝ).2 - ((t₁, x) : ℝ × ℝ).2| ≤ c * (t₁ - t₀) := by
    simp only [sub_self, abs_zero]
    exact mul_nonneg hc.le (sub_nonneg.mpr hle)
  exact hD.downward_closed ht₁ ht₀ hcone

private lemma timeSlice_exists_gt {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) (hc : 0 < c) {x t : ℝ}
    (ht : t ∈ timeSlice D x) :
    ∃ t' ∈ timeSlice D x, t < t' := by
  rcases hD.exists_cone ht with ⟨t₀, x₀, hcone, hsub⟩
  rw [mem_backwardLightCone_iff] at hcone
  set δ : ℝ := (c * t₀ - (c * t + |x - x₀|)) / (2 * c)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hcone.2) (by positivity)
  refine ⟨t + δ, hsub ?_, lt_add_of_pos_right t hδ⟩
  rw [mem_backwardLightCone_iff]
  refine ⟨add_nonneg hcone.1 hδ.le, ?_⟩
  have hcalc : c * (t + δ) + |x - x₀| = (c * t + |x - x₀| + c * t₀) / 2 := by
    dsimp [δ]
    field_simp [hc.ne']
    ring
  rw [hcalc]
  linarith [hcone.2]

private lemma timeSlice_le_of_bddAbove {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) (hc : 0 < c) {x₀ : ℝ}
    (hbdd : BddAbove (timeSlice D x₀)) (y : ℝ) :
    ∀ t ∈ timeSlice D y, t ≤ sSup (timeSlice D x₀) + |x₀ - y| / c := by
  intro t ht
  set t' : ℝ := t - |x₀ - y| / c
  by_cases ht' : t' ≤ 0
  · have h0 : 0 ≤ sSup (timeSlice D x₀) := le_csSup hbdd (hD.zero_mem x₀)
    have hle : t' ≤ sSup (timeSlice D x₀) := ht'.trans h0
    dsimp [t'] at hle
    linarith
  · push Not at ht'
    have hcone : |((t', x₀) : ℝ × ℝ).2 - ((t, y) : ℝ × ℝ).2| ≤ c * (t - t') := by
      have hdiff : t - t' = |x₀ - y| / c := by dsimp [t']; ring
      simp only [hdiff, mul_div_cancel₀ _ hc.ne', le_refl]
    have ht'_mem : t' ∈ timeSlice D x₀ := hD.downward_closed ht ht'.le hcone
    have hle : t' ≤ sSup (timeSlice D x₀) := le_csSup hbdd ht'_mem
    dsimp [t'] at hle
    linarith

private lemma mem_iff_lt_sSup_of_bddAbove {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsConeUnionDomain c D) (hc : 0 < c) {x : ℝ}
    (hbdd : BddAbove (timeSlice D x)) (t : ℝ) :
    (t, x) ∈ D ↔ 0 ≤ t ∧ t < sSup (timeSlice D x) := by
  constructor
  · intro ht
    refine ⟨(hD.subset_Ici_prod ht).1, ?_⟩
    rcases timeSlice_exists_gt hD hc ht with ⟨t', ht', hlt⟩
    exact lt_of_lt_of_le hlt (le_csSup hbdd ht')
  · rintro ⟨ht0, hlt⟩
    rcases exists_lt_of_lt_csSup (timeSlice_nonempty hD x) hlt with ⟨t', ht', htt'⟩
    exact timeSlice_downward hD hc ht' ht0 htt'.le

private lemma coneLifespanDomain_eq_unique {T₁ T₂ : ℝ → ℝ}
    (hT₁ : ∀ x : ℝ, 0 < T₁ x) (hT₂ : ∀ x : ℝ, 0 < T₂ x)
    (heq : coneLifespanDomain T₁ = coneLifespanDomain T₂) :
    T₁ = T₂ := by
  ext x
  have hle : ∀ u v : ℝ → ℝ, (∀ z : ℝ, 0 < v z) →
      coneLifespanDomain u = coneLifespanDomain v → u x ≤ v x := by
    intro u v hv huv
    by_contra! hlt
    have hmem : (v x, x) ∈ coneLifespanDomain v := by
      rw [← huv, mem_coneLifespanDomain_iff]
      exact ⟨(hv x).le, hlt⟩
    rw [mem_coneLifespanDomain_iff] at hmem
    exact lt_irrefl (v x) hmem.2
  exact le_antisymm (hle T₁ T₂ hT₂ heq) (hle T₂ T₁ hT₁ heq.symm)

/-- **Dichotomy theorem for cone-union domains**: for `c > 0`, every cone-union domain
`D : Set (ℝ × ℝ)` is either the global half-plane `[0, ∞) × ℝ` or the lifespan domain
`coneLifespanDomain T` of a unique everywhere-positive $1/c$-Lipschitz profile
`T : ℝ → ℝ`. -/
theorem eq_Ici_or_existsUnique_lipschitz_coneLifespanDomain {c : ℝ} {D : Set (ℝ × ℝ)}
    (hc : 0 < c) (hD : IsConeUnionDomain c D) :
    D = Set.Ici (0 : ℝ) ×ˢ Set.univ ∨
      ∃! T : ℝ → ℝ,
        (∀ x : ℝ, 0 < T x) ∧
          (∀ x y : ℝ, c * |T x - T y| ≤ |x - y|) ∧
          D = coneLifespanDomain T := by
  by_cases hbdd : ∃ x₀ : ℝ, BddAbove (timeSlice D x₀)
  · right
    rcases hbdd with ⟨x₀, hbdd₀⟩
    have hbdd_all : ∀ y : ℝ, BddAbove (timeSlice D y) := fun y ↦
      ⟨sSup (timeSlice D x₀) + |x₀ - y| / c, timeSlice_le_of_bddAbove hD hc hbdd₀ y⟩
    let T : ℝ → ℝ := fun x ↦ sSup (timeSlice D x)
    have hT_pos : ∀ x : ℝ, 0 < T x := by
      intro x
      rcases timeSlice_exists_gt hD hc (hD.zero_mem x) with ⟨t', ht', ht'_pos⟩
      exact lt_of_lt_of_le ht'_pos (le_csSup (hbdd_all x) ht')
    have hT_lip : ∀ x y : ℝ, c * |T x - T y| ≤ |x - y| := by
      intro x y
      have hxy : T y - T x ≤ |x - y| / c := by
        have hsup : T y ≤ T x + |x - y| / c :=
          csSup_le (timeSlice_nonempty hD y) (timeSlice_le_of_bddAbove hD hc (hbdd_all x) y)
        linarith
      have hyx : T x - T y ≤ |x - y| / c := by
        have hsup : T x ≤ T y + |y - x| / c :=
          csSup_le (timeSlice_nonempty hD x) (timeSlice_le_of_bddAbove hD hc (hbdd_all y) x)
        rw [abs_sub_comm y x] at hsup
        linarith
      have habs : |T x - T y| ≤ |x - y| / c := abs_sub_le_iff.mpr ⟨hyx, hxy⟩
      exact (le_div_iff₀' hc).mp habs
    have hD_eq : D = coneLifespanDomain T := by
      ext ⟨t, x⟩
      rw [mem_coneLifespanDomain_iff]
      exact mem_iff_lt_sSup_of_bddAbove hD hc (hbdd_all x) t
    refine ⟨T, ⟨hT_pos, hT_lip, hD_eq⟩, ?_⟩
    rintro T' ⟨hT'_pos, _, hD_eq'⟩
    exact coneLifespanDomain_eq_unique hT'_pos hT_pos (hD_eq'.symm.trans hD_eq)
  · left
    push Not at hbdd
    refine Subset.antisymm hD.subset_Ici_prod ?_
    rintro ⟨t, x⟩ ⟨ht0, _⟩
    obtain ⟨t', ht', htt'⟩ : ∃ t' ∈ timeSlice D x, t < t' := by
      by_contra! hle
      exact hbdd x ⟨t, hle⟩
    exact timeSlice_downward hD hc ht' ht0 htt'.le

end LifespanDichotomy

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Global half-plane witness: for any `c > 0`, `[0, ∞) × ℝ` is a cone-union domain. -/
theorem isConeUnionDomain_global_witness {c : ℝ} (hc : 0 < c) :
    IsConeUnionDomain c (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  refine IsConeUnionDomain.mk' Subset.rfl (fun x ↦ ⟨le_rfl, Set.mem_univ x⟩) ?_
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ⟨t + 1, x, ?_, backwardLightCone_subset_Ici_prod c (t + 1) x⟩
  rw [mem_backwardLightCone_iff]
  refine ⟨ht, ?_⟩
  simp only [sub_self, abs_zero, add_zero]
  exact mul_lt_mul_of_pos_left (lt_add_one t) hc

/-- Non-global Lipschitz lifespan witness: for any `c > 0`, `T x = 1 + |x| / c` generates a
cone-union domain for speed `c`. -/
theorem isConeUnionDomain_lipschitz_witness {c : ℝ} (hc : 0 < c) :
    IsConeUnionDomain c (coneLifespanDomain fun x ↦ 1 + |x| / c) := by
  refine isConeUnionDomain_coneLifespanDomain hc (fun x ↦ by positivity) ?_
  intro x y
  have hsub : (1 + |x| / c) - (1 + |y| / c) = (|x| - |y|) / c := by ring
  rw [hsub, abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
  exact abs_abs_sub_abs_le_abs_sub x y

/-- Separation witness: the Lipschitz lifespan domain for `T x = 1 + |x| / c` is strictly
smaller than the global half-plane `[0, ∞) × ℝ`. -/
theorem coneLifespanDomain_lipschitz_witness_ne_global (c : ℝ) :
    coneLifespanDomain (fun x ↦ 1 + |x| / c) ≠ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
  intro heq
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ := ⟨zero_le_one, Set.mem_univ 0⟩
  rw [← heq, mem_coneLifespanDomain_iff] at hmem
  simp only [abs_zero, zero_div, add_zero, lt_self_iff_false, and_false] at hmem

/-- Sharpness witness: the closed-top slab `[0, 1] × ℝ` fails to be a cone-union domain for
every speed `c : ℝ`. -/
theorem not_isConeUnionDomain_slab_closed_top_witness (c : ℝ) :
    ¬ IsConeUnionDomain c (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro hD
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hp : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ :=
      ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ 0⟩
    rcases hD.exists_cone hp with ⟨t₀, x₀, hcone, hsub⟩
    rw [mem_backwardLightCone_iff] at hcone
    have hq : ((2 : ℝ), (0 : ℝ)) ∈ backwardLightCone c t₀ x₀ := by
      rw [mem_backwardLightCone_iff]
      refine ⟨by norm_num, ?_⟩
      linarith [hcone.2]
    have hmem := hsub hq
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true] at hmem
    linarith [hmem.2]
  · have hp : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ :=
      ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ 0⟩
    rcases hD.exists_cone hp with ⟨t₀, x₀, hcone, _⟩
    rw [mem_backwardLightCone_iff] at hcone
    simp only [zero_mul, zero_add] at hcone
    linarith [abs_nonneg (0 - x₀), hcone.2]
  · have hp : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ :=
      ⟨⟨zero_le_one, le_rfl⟩, Set.mem_univ 0⟩
    rcases hD.exists_cone hp with ⟨t₀, x₀, hcone, hsub⟩
    rw [mem_backwardLightCone_iff] at hcone
    set δ : ℝ := (c * t₀ - (c * 1 + |0 - x₀|)) / (2 * c)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hcone.2) (by positivity)
    have hq : (1 + δ, (0 : ℝ)) ∈ backwardLightCone c t₀ x₀ := by
      rw [mem_backwardLightCone_iff]
      refine ⟨by linarith, ?_⟩
      have hcalc : c * (1 + δ) + |(0 : ℝ) - x₀| = (c * 1 + |(0 : ℝ) - x₀| + c * t₀) / 2 := by
        dsimp [δ]
        field_simp [hc_pos.ne']
        ring
      rw [hcalc]
      linarith [hcone.2]
    have hmem := hsub hq
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true] at hmem
    linarith [hmem.2]

end Witnesses

end Wave1D

end

end
