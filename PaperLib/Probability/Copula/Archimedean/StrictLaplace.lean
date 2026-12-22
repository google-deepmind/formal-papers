module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

/-!
# Strict Laplace-Type Generators and Strict Archimedean Copulas

This module develops strict Laplace-type inverse generators `ψ : ℝ → ℝ` on `[0, ∞)`, their
inverses `ψ^{-1}` on `(0, 1]`, the generated strict Archimedean binary operation `A_ψ`, and
bundled strict Archimedean copulas `Copula.ofStrictLaplace`, together with `Copula.applyUnit`,
symmetry, strict interior positivity, associativity, and strict negative-diagonal dominance.

## Main declarations

* `ProbabilityTheory.IsStrictLaplaceGenerator`, `ProbabilityTheory.isStrictLaplaceGenerator_iff`,
  `ProbabilityTheory.strictLaplaceInv`, `ProbabilityTheory.strictArchimedeanOp`,
  `ProbabilityTheory.Copula.ofStrictLaplace`: strict Laplace-type inverse generators, inverse on
  `(0, 1]`, generated binary operation, and bundled strict Archimedean copula.
* `ProbabilityTheory.Copula.applyUnit`: bundled `unitInterval`-valued evaluation of a bivariate
  copula.
* `ProbabilityTheory.isCopula_strictArchimedeanOp`,
  `ProbabilityTheory.Copula.swap_ofStrictLaplace`, `ProbabilityTheory.Copula.ofStrictLaplace_pos`,
  `ProbabilityTheory.Copula.ofStrictLaplace_assoc`,
  `ProbabilityTheory.Copula.ofStrictLaplace_diag_lt`: copula verification, symmetry, strict
  interior positivity, associativity, and strict diagonal dominance.

## References

* Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient
  Followup in Censored Survival Data*, arXiv:2109.02817 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Strict Laplace-Type Generators and Inverses -/

/-- Predicate asserting that `ψ : ℝ → ℝ` is a **strict Laplace-type generator** on `[0, ∞)`:
`ψ 0 = 1`, `lim_{s → ∞} ψ(s) = 0`, and `ψ` is continuous, strictly decreasing, and convex on
`Set.Ici 0`. -/
def IsStrictLaplaceGenerator (ψ : ℝ → ℝ) : Prop :=
  ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧ ContinuousOn ψ (Set.Ici 0) ∧
    StrictAntiOn ψ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) ψ

/-- Defining characterization of `IsStrictLaplaceGenerator`. -/
@[simp, grind =] theorem isStrictLaplaceGenerator_iff {ψ : ℝ → ℝ} :
    IsStrictLaplaceGenerator ψ ↔
      ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧ ContinuousOn ψ (Set.Ici 0) ∧
        StrictAntiOn ψ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) ψ := Iff.rfl

namespace IsStrictLaplaceGenerator

/-- Value at `0` of a strict Laplace-type generator (`ψ 0 = 1`). -/
theorem map_zero {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) : ψ 0 = 1 := hψ.1

/-- Decay `ψ(s) → 0` as `s → ∞`. -/
theorem tendsto_atTop {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    Tendsto ψ atTop (𝓝 0) := hψ.2.1

/-- Continuity of `ψ` on `[0, ∞)`. -/
theorem continuousOn {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    ContinuousOn ψ (Set.Ici 0) := hψ.2.2.1

/-- Strict decrease of `ψ` on `[0, ∞)`. -/
theorem strictAntiOn {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    StrictAntiOn ψ (Set.Ici 0) := hψ.2.2.2.1

/-- Antitonicity of `ψ` on `[0, ∞)`. -/
theorem antitoneOn {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    AntitoneOn ψ (Set.Ici 0) := hψ.strictAntiOn.antitoneOn

/-- Convexity of `ψ` on `[0, ∞)`. -/
theorem convexOn {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    ConvexOn ℝ (Set.Ici 0) ψ := hψ.2.2.2.2

/-- Every strict Laplace-type generator maps `[0, ∞)` strictly into `(0, 1]`. -/
theorem apply_mem_Ioc {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) {s : ℝ} (hs : 0 ≤ s) :
    ψ s ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, hψ.map_zero ▸ hψ.antitoneOn le_rfl hs hs⟩
  have hs1 : 0 ≤ s + 1 := by linarith
  have hlt : ψ (s + 1) < ψ s := hψ.strictAntiOn hs hs1 (by linarith)
  have hge : 0 ≤ ψ (s + 1) := le_of_tendsto hψ.tendsto_atTop
    (Filter.eventually_atTop.mpr ⟨s + 1, fun _ ht ↦ hψ.antitoneOn hs1 (hs1.trans ht) ht⟩)
  linarith

/-- Strict positivity `0 < ψ s` on `[0, ∞)`. -/
theorem apply_pos {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) {s : ℝ} (hs : 0 ≤ s) :
    0 < ψ s := (hψ.apply_mem_Ioc hs).1

/-- Upper bound `ψ s ≤ 1` on `[0, ∞)`. -/
theorem apply_le_one {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) {s : ℝ} (hs : 0 ≤ s) :
    ψ s ≤ 1 := (hψ.apply_mem_Ioc hs).2

/-- A strict Laplace-type generator maps `[0, ∞)` onto `(0, 1]`. -/
theorem image_Ici {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    ψ '' Set.Ici 0 = Set.Ioc 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hψ.apply_mem_Ioc hs) ?_
  have hsub := isPreconnected_Ici.intermediate_value_Ioc (self_mem_Ici (a := (0 : ℝ)))
    (le_principal_iff.mpr (Ici_mem_atTop 0)) hψ.continuousOn hψ.tendsto_atTop
  rwa [hψ.map_zero] at hsub

end IsStrictLaplaceGenerator

/-- The inverse `ψ^{-1}(u) = inf {s ∈ [0, ∞) | ψ(s) ≤ u}` of a strict Laplace-type generator. -/
def strictLaplaceInv (ψ : ℝ → ℝ) (u : ℝ) : ℝ := sInf {s ∈ Set.Ici (0 : ℝ) | ψ s ≤ u}

/-- Definitional unfolding of `strictLaplaceInv`. -/
theorem strictLaplaceInv_def (ψ : ℝ → ℝ) (u : ℝ) :
    strictLaplaceInv ψ u = sInf {s ∈ Set.Ici (0 : ℝ) | ψ s ≤ u} := (rfl)

private theorem strictLaplaceSublevel_bddBelow (ψ : ℝ → ℝ) (u : ℝ) :
    BddBelow {s ∈ Set.Ici (0 : ℝ) | ψ s ≤ u} :=
  ⟨0, fun _ hs ↦ hs.1⟩

private theorem strictLaplaceSublevel_nonempty {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u : ℝ} (hu : 0 < u) : Set.Nonempty {s ∈ Set.Ici (0 : ℝ) | ψ s ≤ u} := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hψ.tendsto_atTop).2 u hu)
  exact ⟨max M 0, le_max_right M 0, (hM (max M 0) (le_max_left M 0)).le⟩

/-- Nonnegativity `0 ≤ strictLaplaceInv ψ u` for `u > 0`. -/
theorem strictLaplaceInv_nonneg {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u : ℝ} (hu : 0 < u) : 0 ≤ strictLaplaceInv ψ u := by
  rw [strictLaplaceInv_def]; exact le_csInf (strictLaplaceSublevel_nonempty hψ hu) fun _ hs ↦ hs.1

/-- Left-inversion `ψ^{-1}(ψ s) = s` on `[0, ∞)`. -/
theorem strictLaplaceInv_apply_self {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {s : ℝ} (hs : 0 ≤ s) : strictLaplaceInv ψ (ψ s) = s := by
  rw [strictLaplaceInv_def]
  exact le_antisymm (csInf_le (strictLaplaceSublevel_bddBelow ψ (ψ s)) ⟨hs, le_rfl⟩)
    (le_csInf ⟨s, hs, le_rfl⟩ fun _ ⟨ht, hts⟩ ↦ (hψ.strictAntiOn.le_iff_ge ht hs).mp hts)

/-- Right-inversion `ψ(ψ^{-1}(u)) = u` on `(0, 1]`. -/
theorem apply_strictLaplaceInv {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) : ψ (strictLaplaceInv ψ u) = u := by
  obtain ⟨s, hs, rfl⟩ : u ∈ ψ '' Set.Ici 0 := by rwa [hψ.image_Ici]
  rw [strictLaplaceInv_apply_self hψ hs]

/-- Boundary value `ψ^{-1}(1) = 0`. -/
@[grind =] theorem strictLaplaceInv_one {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    strictLaplaceInv ψ 1 = 0 := by simpa [hψ.map_zero] using strictLaplaceInv_apply_self hψ le_rfl

/-- Strict positivity `0 < ψ^{-1}(u)` on `(0, 1)`. -/
theorem strictLaplaceInv_pos {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < strictLaplaceInv ψ u := by
  refine lt_of_le_of_ne' (strictLaplaceInv_nonneg hψ hu.1) fun h0 ↦ hu.2.ne ?_
  have := congrArg ψ h0; rwa [apply_strictLaplaceInv hψ ⟨hu.1, hu.2.le⟩, hψ.map_zero] at this

/-- Strict decrease of `strictLaplaceInv ψ` on `(0, 1]`. -/
theorem strictAntiOn_strictLaplaceInv {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    StrictAntiOn (strictLaplaceInv ψ) (Set.Ioc 0 1) := fun _ hu₁ _ hu₂ hlt ↦ by
  by_contra hge; push Not at hge
  have hanti := hψ.antitoneOn (strictLaplaceInv_nonneg hψ hu₁.1)
    (strictLaplaceInv_nonneg hψ hu₂.1) hge
  rw [apply_strictLaplaceInv hψ hu₁, apply_strictLaplaceInv hψ hu₂] at hanti; linarith

/-! ### 2. Strict Archimedean Operations and Bundled Copulas -/

/-- The **strict Archimedean binary operation** `A_ψ(u, v)` on `unitInterval`: `0` when either
coordinate is `0`, and `ψ(ψ^{-1}(u) + ψ^{-1}(v))` when both coordinates are positive. -/
def strictArchimedeanOp (ψ : ℝ → ℝ) (u v : unitInterval) : ℝ :=
  if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0 else ψ (strictLaplaceInv ψ u + strictLaplaceInv ψ v)

/-- Definitional unfolding of `strictArchimedeanOp`. -/
theorem strictArchimedeanOp_def (ψ : ℝ → ℝ) (u v : unitInterval) :
    strictArchimedeanOp ψ u v =
      if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0 else ψ (strictLaplaceInv ψ u + strictLaplaceInv ψ v) :=
  (rfl)

/-- Evaluation of `strictArchimedeanOp ψ` on `(0, 1] × (0, 1]`. -/
theorem strictArchimedeanOp_of_pos (ψ : ℝ → ℝ) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    strictArchimedeanOp ψ u v = ψ (strictLaplaceInv ψ u + strictLaplaceInv ψ v) := by
  simp [strictArchimedeanOp_def, hu.ne', hv.ne']

/-- Groundedness `A_ψ(u, 0) = 0` for any function `ψ : ℝ → ℝ`. -/
@[simp, grind =] theorem strictArchimedeanOp_zero_right (ψ : ℝ → ℝ) (u : unitInterval) :
    strictArchimedeanOp ψ u 0 = 0 := by simp [strictArchimedeanOp_def]

/-- Groundedness `A_ψ(0, v) = 0` for any function `ψ : ℝ → ℝ`. -/
@[simp, grind =] theorem strictArchimedeanOp_zero_left (ψ : ℝ → ℝ) (v : unitInterval) :
    strictArchimedeanOp ψ 0 v = 0 := by simp [strictArchimedeanOp_def]

/-- Right uniform marginal `A_ψ(u, 1) = u` for a strict Laplace-type generator `ψ`. -/
@[grind =] theorem strictArchimedeanOp_one_right {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (u : unitInterval) : strictArchimedeanOp ψ u 1 = u := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with h0 | hu
  · simp [strictArchimedeanOp_def, ← h0]
  · rw [strictArchimedeanOp_of_pos ψ hu zero_lt_one, Icc.coe_one, strictLaplaceInv_one hψ,
      add_zero, apply_strictLaplaceInv hψ ⟨hu, u.property.2⟩]

/-- Left uniform marginal `A_ψ(1, v) = v` for a strict Laplace-type generator `ψ`. -/
@[grind =] theorem strictArchimedeanOp_one_left {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) (v : unitInterval) : strictArchimedeanOp ψ 1 v = v := by
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with h0 | hv
  · simp [strictArchimedeanOp_def, ← h0]
  · rw [strictArchimedeanOp_of_pos ψ zero_lt_one hv, Icc.coe_one, strictLaplaceInv_one hψ,
      zero_add, apply_strictLaplaceInv hψ ⟨hv, v.property.2⟩]

/-- Commutativity `A_ψ(u, v) = A_ψ(v, u)` of `strictArchimedeanOp`. -/
theorem strictArchimedeanOp_comm (ψ : ℝ → ℝ) (u v : unitInterval) :
    strictArchimedeanOp ψ u v = strictArchimedeanOp ψ v u := by
  simp only [strictArchimedeanOp_def, or_comm, add_comm]

private theorem convex_four_point_nonneg {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    0 ≤ η (a₁ + b₁) - η (a₁ + b₂) - η (a₂ + b₁) + η (a₂ + b₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · ring_nf; exact le_rfl
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · ring_nf; exact le_rfl
  have hx0 : a₁ + b₁ ∈ Set.Ici (0 : ℝ) := add_nonneg ha₁ hb₁
  have hw0 : a₂ + b₂ ∈ Set.Ici (0 : ℝ) := add_nonneg (ha₁.trans ha) (hb₁.trans hb)
  have h1 := hη.secant_mono_aux1 hx0 hw0 (by linarith : a₁ + b₁ < a₁ + b₂) (by linarith)
  have h2 := hη.secant_mono_aux1 hx0 hw0 (by linarith : a₁ + b₁ < a₂ + b₁) (by linarith)
  nlinarith

/-- Every strict Laplace-type generator `ψ` generates a bivariate copula `strictArchimedeanOp ψ`. -/
theorem isCopula_strictArchimedeanOp {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    IsCopula (strictArchimedeanOp ψ) := by
  rw [isCopula_iff]
  refine ⟨strictArchimedeanOp_zero_right ψ, strictArchimedeanOp_zero_left ψ,
    strictArchimedeanOp_one_right hψ, strictArchimedeanOp_one_left hψ, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · ring_nf; exact le_rfl
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · ring_nf; exact le_rfl
  have hu₂_pos : 0 < (u₂ : ℝ) := (unitInterval.nonneg u₁).trans_lt hu_lt
  have hv₂_pos : 0 < (v₂ : ℝ) := (unitInterval.nonneg v₁).trans_lt hv_lt
  rcases eq_or_lt_of_le (unitInterval.nonneg u₁) with hu₁0 | hu₁_pos
  · have hu₁_eq : u₁ = 0 := Subtype.ext hu₁0.symm; subst hu₁_eq
    rcases eq_or_lt_of_le (unitInterval.nonneg v₁) with hv₁0 | hv₁_pos
    · have hv₁_eq : v₁ = 0 := Subtype.ext hv₁0.symm; subst hv₁_eq
      simp only [strictArchimedeanOp_zero_left, strictArchimedeanOp_zero_right, sub_zero, add_zero]
      rw [strictArchimedeanOp_of_pos ψ hu₂_pos hv₂_pos]
      exact (hψ.apply_pos (add_nonneg (strictLaplaceInv_nonneg hψ hu₂_pos)
        (strictLaplaceInv_nonneg hψ hv₂_pos))).le
    · simp only [strictArchimedeanOp_zero_left, sub_zero, add_zero]
      rw [strictArchimedeanOp_of_pos ψ hu₂_pos hv₂_pos,
        strictArchimedeanOp_of_pos ψ hu₂_pos hv₁_pos,
        sub_nonneg]
      exact hψ.antitoneOn
        (add_nonneg (strictLaplaceInv_nonneg hψ hu₂_pos) (strictLaplaceInv_nonneg hψ hv₂_pos))
        (add_nonneg (strictLaplaceInv_nonneg hψ hu₂_pos) (strictLaplaceInv_nonneg hψ hv₁_pos))
        (add_le_add_right ((strictAntiOn_strictLaplaceInv hψ).antitoneOn ⟨hv₁_pos, v₁.property.2⟩
          ⟨hv₂_pos, v₂.property.2⟩ hv_lt.le) _)
  · rcases eq_or_lt_of_le (unitInterval.nonneg v₁) with hv₁0 | hv₁_pos
    · have hv₁_eq : v₁ = 0 := Subtype.ext hv₁0.symm; subst hv₁_eq
      simp only [strictArchimedeanOp_zero_right, sub_zero, add_zero]
      rw [strictArchimedeanOp_of_pos ψ hu₂_pos hv₂_pos,
        strictArchimedeanOp_of_pos ψ hu₁_pos hv₂_pos,
        sub_nonneg]
      exact hψ.antitoneOn
        (add_nonneg (strictLaplaceInv_nonneg hψ hu₂_pos) (strictLaplaceInv_nonneg hψ hv₂_pos))
        (add_nonneg (strictLaplaceInv_nonneg hψ hu₁_pos) (strictLaplaceInv_nonneg hψ hv₂_pos))
        (add_le_add_left ((strictAntiOn_strictLaplaceInv hψ).antitoneOn ⟨hu₁_pos, u₁.property.2⟩
          ⟨hu₂_pos, u₂.property.2⟩ hu_lt.le) _)
    · rw [strictArchimedeanOp_of_pos ψ hu₂_pos hv₂_pos,
        strictArchimedeanOp_of_pos ψ hu₂_pos hv₁_pos,
        strictArchimedeanOp_of_pos ψ hu₁_pos hv₂_pos, strictArchimedeanOp_of_pos ψ hu₁_pos hv₁_pos]
      exact convex_four_point_nonneg hψ.convexOn (strictLaplaceInv_nonneg hψ hu₂_pos)
        ((strictAntiOn_strictLaplaceInv hψ).antitoneOn ⟨hu₁_pos, u₁.property.2⟩ ⟨hu₂_pos,
            u₂.property.2⟩ hu_lt.le)
        (strictLaplaceInv_nonneg hψ hv₂_pos)
        ((strictAntiOn_strictLaplaceInv hψ).antitoneOn ⟨hv₁_pos, v₁.property.2⟩ ⟨hv₂_pos,
            v₂.property.2⟩ hv_lt.le)

namespace Copula

/-- Bundled **strict Archimedean copula** generated by a strict Laplace-type generator `ψ`. -/
def ofStrictLaplace (ψ : ℝ → ℝ) (hψ : IsStrictLaplaceGenerator ψ) : Copula :=
  ofIsCopula (strictArchimedeanOp ψ) (isCopula_strictArchimedeanOp hψ)

/-- Pointwise evaluation of `Copula.ofStrictLaplace`. -/
@[simp, grind =] theorem ofStrictLaplace_apply (ψ : ℝ → ℝ) (hψ : IsStrictLaplaceGenerator ψ)
    (u v : unitInterval) : ofStrictLaplace ψ hψ u v = strictArchimedeanOp ψ u v := by
  simp [ofStrictLaplace]

/-- Evaluation of `Copula.ofStrictLaplace ψ hψ` on `(0, 1] × (0, 1]`. -/
theorem ofStrictLaplace_apply_of_pos {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    ofStrictLaplace ψ hψ u v = ψ (strictLaplaceInv ψ u + strictLaplaceInv ψ v) := by
  rw [ofStrictLaplace_apply, strictArchimedeanOp_of_pos ψ hu hv]

/-- Bundled `unitInterval` value of a copula `C(u, v)`. -/
def applyUnit (C : Copula) (u v : unitInterval) : unitInterval := ⟨C u v, C.mem_Icc u v⟩

/-- Coercion of `Copula.applyUnit` to `ℝ`. -/
@[simp, grind =] theorem coe_applyUnit (C : Copula) (u v : unitInterval) :
    (C.applyUnit u v : ℝ) = C u v := (rfl)

/-- Every strict Archimedean copula is symmetric (`A_ψ^⊤ = A_ψ`). -/
@[simp] theorem swap_ofStrictLaplace (ψ : ℝ → ℝ) (hψ : IsStrictLaplaceGenerator ψ) :
    (ofStrictLaplace ψ hψ).swap = ofStrictLaplace ψ hψ := by
  ext u v; simp [strictArchimedeanOp_comm]

/-- **Strict interior positivity** of a strict Archimedean copula on `(0, 1] × (0, 1]`. -/
theorem ofStrictLaplace_pos {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    0 < ofStrictLaplace ψ hψ u v := by
  rw [ofStrictLaplace_apply_of_pos hψ hu hv]
  exact hψ.apply_pos (add_nonneg (strictLaplaceInv_nonneg hψ hu) (strictLaplaceInv_nonneg hψ hv))

/-- **Associativity** of a strict Archimedean copula on `unitInterval`:
`A_ψ(A_ψ(u, v), w) = A_ψ(u, A_ψ(v, w))`. -/
theorem ofStrictLaplace_assoc {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (u v w : unitInterval) :
    let A := ofStrictLaplace ψ hψ
    A (A.applyUnit u v) w = A u (A.applyUnit v w) := by
  intro A
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm; subst hu_eq
    rw [show A.applyUnit 0 v = 0 from Subtype.ext (A.zero_left v), A.zero_left, A.zero_left]
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv_eq : v = 0 := Subtype.ext hv0.symm; subst hv_eq
    rw [show A.applyUnit u 0 = 0 from Subtype.ext (A.zero_right u),
      show A.applyUnit 0 w = 0 from Subtype.ext (A.zero_left w), A.zero_left, A.zero_right]
  rcases eq_or_lt_of_le (unitInterval.nonneg w) with hw0 | hw
  · have hw_eq : w = 0 := Subtype.ext hw0.symm; subst hw_eq
    rw [show A.applyUnit v 0 = 0 from Subtype.ext (A.zero_right v), A.zero_right, A.zero_right]
  have h12_pos : 0 < (A.applyUnit u v : ℝ) := ofStrictLaplace_pos hψ hu hv
  have h23_pos : 0 < (A.applyUnit v w : ℝ) := ofStrictLaplace_pos hψ hv hw
  dsimp [A]
  rw [ofStrictLaplace_apply_of_pos hψ h12_pos hw, ofStrictLaplace_apply_of_pos hψ hu h23_pos,
    coe_applyUnit, coe_applyUnit, ofStrictLaplace_apply_of_pos hψ hu hv,
    ofStrictLaplace_apply_of_pos hψ hv hw,
    strictLaplaceInv_apply_self hψ
      (add_nonneg (strictLaplaceInv_nonneg hψ hu) (strictLaplaceInv_nonneg hψ hv)),
    strictLaplaceInv_apply_self hψ
      (add_nonneg (strictLaplaceInv_nonneg hψ hv) (strictLaplaceInv_nonneg hψ hw)), add_assoc]

/-- **Strict negative-diagonal dominance** of a strict Archimedean copula: `A_ψ(u, u) < u` for
every `u ∈ (0, 1)`. -/
theorem ofStrictLaplace_diag_lt {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {u : unitInterval} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    ofStrictLaplace ψ hψ u u < u := by
  have hs_pos : 0 < strictLaplaceInv ψ u := strictLaplaceInv_pos hψ ⟨hu0, hu1⟩
  rw [ofStrictLaplace_apply_of_pos hψ hu0 hu0]
  have h2s : 0 ≤ strictLaplaceInv ψ u + strictLaplaceInv ψ u := by linarith
  exact (hψ.strictAntiOn hs_pos.le h2s (by linarith)).trans_eq
    (apply_strictLaplaceInv hψ ⟨hu0, hu1.le⟩)

end Copula

end ProbabilityTheory
