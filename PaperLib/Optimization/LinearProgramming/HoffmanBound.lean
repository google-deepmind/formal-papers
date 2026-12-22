module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closed Halfspaces, Polyhedral Intersections, and Hoffman's Error Bound

This module formalizes closed affine halfspaces and finite polyhedral intersections in real inner
product spaces together with Hoffman's polyhedral error bound (Hoffman, 1952) in
finite-dimensional real Hilbert spaces under standard Lean axioms:

1. **Halfspaces and polyhedral intersections**: closed halfspaces
   `Optimization.halfspace a b = {x | ⟪a, x⟫_ℝ - b ≤ 0}`, closedness, convexity, nonemptiness for
   `a ≠ 0`, exact distance `Metric.infDist x (halfspace a b) = max (⟪a, x⟫_ℝ - b) 0 / ‖a‖`, and
   intersections `Optimization.halfspaceInter a b = ⋂ i, halfspace (a i) (b i)`.
2. **Hoffman's polyhedral error bound**: for any finite family `a : ι → E` in a finite-dimensional
   real inner product space `E`, there exist constants `c > 0` and `β > 0` depending only on `a`
   (independent of `b : ι → ℝ`) such that whenever `halfspaceInter a b` is nonempty, every `x : E`
   satisfies `Metric.infDist x (halfspaceInter a b) ≤ c * ∑ i, max (⟪a i, x⟫_ℝ - b i) 0` and
   `Metric.infDist x (halfspaceInter a b) ≤ β * ∑ i, Metric.infDist x (halfspace (a i) (b i))`.
3. **Sharpness and boundary witnesses in `ℝ²`**: acute planar wedges parameterized by `ε > 0`
   forcing any Hoffman distance constant `β` (including `hoffmanConst`) to satisfy `1 / ε ≤ β`,
   and an inconsistent pair of nonempty parallel halfspaces whose intersection is empty.

## Main declarations

- `Optimization.halfspace`, `Optimization.halfspace_def`, `Optimization.mem_halfspace_iff`,
  `Optimization.isClosed_halfspace`, `Optimization.convex_halfspace`,
  `Optimization.nonempty_halfspace`, `Optimization.infDist_halfspace_eq`.
- `Optimization.halfspaceInter`, `Optimization.halfspaceInter_def`,
  `Optimization.mem_halfspaceInter_iff`, `Optimization.isClosed_halfspaceInter`,
  `Optimization.convex_halfspaceInter`.
- `Optimization.exists_hoffman_residual_bound`, `Optimization.exists_hoffman_infDist_bound`,
  `Optimization.hoffmanConst`, `Optimization.hoffmanConst_def`, `Optimization.hoffmanConst_pos`,
  `Optimization.infDist_halfspaceInter_le_hoffmanConst_mul_sum`.
- `Optimization.one_div_le_of_planar_wedge_infDist_bound`,
  `Optimization.one_div_le_hoffmanConst_planar_wedge`,
  `Optimization.halfspaceInter_inconsistent_planar_eq_empty`.

## References

* Angelia Nedich, Tatiana Tatarenko, *Huber Loss-Based Penalty Approach to Problems with Linear
  Constraints*, arXiv:2311.00874 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace Optimization

/-! ### 1. Halfspaces and Polyhedral Intersections -/

section Halfspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed affine halfspace `{x : E | ⟪a, x⟫_ℝ - b ≤ 0}` in a real inner product space `E`. -/
def halfspace (a : E) (b : ℝ) : Set E := {x : E | ⟪a, x⟫_ℝ - b ≤ 0}

/-- Definitional unfolding of `Optimization.halfspace`. -/
theorem halfspace_def (a : E) (b : ℝ) : halfspace a b = {x : E | ⟪a, x⟫_ℝ - b ≤ 0} := by rfl

@[simp, grind =] theorem mem_halfspace_iff {a : E} {b : ℝ} {x : E} :
    x ∈ halfspace a b ↔ ⟪a, x⟫_ℝ - b ≤ 0 := by rw [halfspace_def]; rfl

/-- Every closed halfspace `halfspace a b` is topologically closed. -/
theorem isClosed_halfspace (a : E) (b : ℝ) : IsClosed (halfspace a b) := by
  rw [halfspace_def]
  exact isClosed_le ((continuous_const.inner continuous_id).sub continuous_const) continuous_const

/-- Every closed halfspace `halfspace a b` is convex over `ℝ`. -/
theorem convex_halfspace (a : E) (b : ℝ) : Convex ℝ (halfspace a b) := by
  intro x hx y hy u v hu hv huv; rw [mem_halfspace_iff] at hx hy ⊢
  calc
    ⟪a, u • x + v • y⟫_ℝ - b = u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ - (u + v) * b := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, huv, one_mul]
    _ = u * (⟪a, x⟫_ℝ - b) + v * (⟪a, y⟫_ℝ - b) := by ring
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx)
        (mul_nonpos_of_nonneg_of_nonpos hv hy)

/-- A closed halfspace with nonzero normal vector `a ≠ 0` is nonempty. -/
theorem nonempty_halfspace {a : E} (ha : a ≠ 0) (b : ℝ) : (halfspace a b).Nonempty :=
  ⟨(b / ‖a‖ ^ 2) • a, by
    rw [mem_halfspace_iff, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ b (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)), sub_self]⟩

/-- Exact formula for the Euclidean distance from `x` to a closed halfspace with nonzero normal
`a`: `Metric.infDist x (halfspace a b) = max (⟪a, x⟫_ℝ - b) 0 / ‖a‖`. -/
theorem infDist_halfspace_eq {a : E} (ha : a ≠ 0) (b : ℝ) (x : E) :
    Metric.infDist x (halfspace a b) = max (⟪a, x⟫_ℝ - b) 0 / ‖a‖ := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnorm_ne : ‖a‖ ≠ 0 := ne_of_gt hnorm_pos
  have hsq_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
  by_cases hx : ⟪a, x⟫_ℝ - b ≤ 0
  · rw [Metric.infDist_zero_of_mem (mem_halfspace_iff.mpr hx), max_eq_right hx, zero_div]
  · push Not at hx; rw [max_eq_left (le_of_lt hx)]
    let t : ℝ := (⟪a, x⟫_ℝ - b) / ‖a‖ ^ 2
    have ht_pos : 0 < t := div_pos hx (sq_pos_of_pos hnorm_pos)
    let p : E := x - t • a
    have hp_mem : p ∈ halfspace a b := by
      rw [mem_halfspace_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [t]; rw [div_mul_cancel₀ _ hsq_ne]; linarith
    apply le_antisymm
    · have ht_mul : t * ‖a‖ = (⟪a, x⟫_ℝ - b) / ‖a‖ := by
        rw [eq_div_iff hnorm_ne]; dsimp only [t]; rw [mul_assoc, ← sq, div_mul_cancel₀ _ hsq_ne]
      calc
        Metric.infDist x (halfspace a b) ≤ dist x p := Metric.infDist_le_dist_of_mem hp_mem
        _ = ‖t • a‖ := by rw [dist_eq_norm]; simp [p]
        _ = t * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        _ = (⟪a, x⟫_ℝ - b) / ‖a‖ := ht_mul
    · rw [Metric.le_infDist (nonempty_halfspace ha b)]; intro z hz
      rw [mem_halfspace_iff] at hz; rw [dist_eq_norm, div_le_iff₀ hnorm_pos, mul_comm]
      calc
        ⟪a, x⟫_ℝ - b ≤ ⟪a, x⟫_ℝ - ⟪a, z⟫_ℝ := by linarith
        _ = ⟪a, x - z⟫_ℝ := (inner_sub_right a x z).symm
        _ ≤ ‖a‖ * ‖x - z‖ := real_inner_le_norm a (x - z)

/-- Intersection `⋂ i, halfspace (a i) (b i)` of an indexed family of closed halfspaces. -/
def halfspaceInter {ι : Type*} (a : ι → E) (b : ι → ℝ) : Set E := ⋂ i, halfspace (a i) (b i)

/-- Definitional unfolding of `Optimization.halfspaceInter`. -/
theorem halfspaceInter_def {ι : Type*} (a : ι → E) (b : ι → ℝ) :
    halfspaceInter a b = ⋂ i, halfspace (a i) (b i) := by rfl

@[simp, grind =] theorem mem_halfspaceInter_iff {ι : Type*} {a : ι → E} {b : ι → ℝ} {x : E} :
    x ∈ halfspaceInter a b ↔ ∀ i, ⟪a i, x⟫_ℝ - b i ≤ 0 := by simp [halfspaceInter_def]

/-- Any intersection of closed halfspaces is closed. -/
theorem isClosed_halfspaceInter {ι : Type*} (a : ι → E) (b : ι → ℝ) :
    IsClosed (halfspaceInter a b) := by
  rw [halfspaceInter_def]; exact isClosed_iInter fun i ↦ isClosed_halfspace (a i) (b i)

/-- Any intersection of closed halfspaces is convex. -/
theorem convex_halfspaceInter {ι : Type*} (a : ι → E) (b : ι → ℝ) :
    Convex ℝ (halfspaceInter a b) := by
  rw [halfspaceInter_def]; exact convex_iInter fun i ↦ convex_halfspace (a i) (b i)

end Halfspace

/-! ### 2. Carathéodory Conic Reduction and Hoffman's Error Bound -/

section HoffmanBound

private lemma exists_linIndep_conic_comb {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (a : ι → E) (S : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ S, 0 ≤ μ i) (y : E)
    (hy : y = ∑ i ∈ S, μ i • a i) :
    ∃ (J : Finset ι) (lam : ι → ℝ), J ⊆ S ∧ LinearIndependent ℝ (fun j : J ↦ a j) ∧
      (∀ j ∈ J, 0 < lam j) ∧ y = ∑ j ∈ J, lam j • a j := by
  classical
  suffices h : ∀ n : ℕ, ∀ (T : Finset ι) (ν : ι → ℝ), T.card = n →
      (∀ i ∈ T, 0 ≤ ν i) → y = ∑ i ∈ T, ν i • a i →
      ∃ (J : Finset ι) (lam : ι → ℝ), J ⊆ T ∧ LinearIndependent ℝ (fun j : J ↦ a j) ∧
        (∀ j ∈ J, 0 < lam j) ∧ y = ∑ j ∈ J, lam j • a j from h S.card S μ rfl hμ hy
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T ν hcard hν hyT
    let Tpos := T.filter fun i ↦ 0 < ν i
    have hTpos_sub : Tpos ⊆ T := Finset.filter_subset _ T
    have hyTpos : y = ∑ i ∈ Tpos, ν i • a i := by
      rw [hyT]; symm; apply Finset.sum_subset hTpos_sub; intro i hiT hi_not
      simp only [Tpos, Finset.mem_filter, hiT, true_and, not_lt] at hi_not
      rw [le_antisymm hi_not (hν i hiT), zero_smul]
    by_cases hlt : Tpos.card < T.card
    · obtain ⟨J, lam, hJTpos, hli, hpos, hyJ⟩ :=
        ih Tpos.card (hcard ▸ hlt) Tpos ν rfl (fun i hi ↦ hν i (hTpos_sub hi)) hyTpos
      exact ⟨J, lam, hJTpos.trans hTpos_sub, hli, hpos, hyJ⟩
    · have hTeq : Tpos = T := Finset.eq_of_subset_of_card_le hTpos_sub (not_lt.mp hlt)
      have hν_pos : ∀ i ∈ T, 0 < ν i := by
        intro i hi; have hi' : i ∈ Tpos := hTeq ▸ hi; exact (Finset.mem_filter.mp hi').2
      by_cases hli : LinearIndependent ℝ (fun j : T ↦ a j)
      · exact ⟨T, ν, Finset.Subset.rfl, hli, hν_pos, hyT⟩
      · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
        obtain ⟨g, hg_sum, j₀, hgj₀⟩ := hli
        let w : T → ℝ := if 0 < g j₀ then g else -g
        have hw_sum : ∑ j : T, w j • a j = 0 := by
          by_cases hsign : 0 < g j₀
          · simp only [w, hsign, ↓reduceIte]; exact hg_sum
          · simp only [w, hsign, ↓reduceIte, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
              hg_sum, neg_zero]
        have hw_j₀ : 0 < w j₀ := by
          by_cases hsign : 0 < g j₀
          · simp [w, hsign]
          · simp [w, hsign, lt_of_le_of_ne (not_lt.mp hsign) hgj₀]
        let P : Finset T := Finset.univ.filter fun j : T ↦ 0 < w j
        obtain ⟨j_min, hj_min_P, hj_min_le⟩ := Finset.exists_min_image P (fun j : T ↦ ν j / w j)
          ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hw_j₀⟩⟩
        have hw_min : 0 < w j_min := (Finset.mem_filter.mp hj_min_P).2
        let t : ℝ := ν j_min / w j_min
        have ht_pos : 0 < t := div_pos (hν_pos j_min j_min.property) hw_min
        let ν' : ι → ℝ := fun i ↦ if hi : i ∈ T then ν i - t * w ⟨i, hi⟩ else 0
        have hν'_nonneg : ∀ i ∈ T, 0 ≤ ν' i := by
          intro i hi; simp only [ν', hi, ↓reduceDIte]; let j : T := ⟨i, hi⟩
          by_cases hwj : 0 < w j
          · have := (le_div_iff₀ hwj).mp
              (hj_min_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj⟩)); linarith
          · have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (not_lt.mp hwj)
            have := hν_pos i hi; linarith
        have hν'_min : ν' j_min.val = 0 := by
          simp only [ν', j_min.property, ↓reduceDIte, Subtype.eta, t]
          rw [div_mul_cancel₀ _ (ne_of_gt hw_min), sub_self]
        have hyT_ν' : y = ∑ i ∈ T, ν' i • a i := by
          have hattach : ∑ i ∈ T, ν' i • a i = ∑ j : T, (ν j - t * w j) • a j := by
            rw [← Finset.sum_attach T]; exact Finset.sum_congr rfl fun j _ ↦ by simp [ν',
                j.property]
          have hsplit : ∑ j : T, (ν j - t * w j) • a j =
              (∑ j : T, ν j • a j) - t • ∑ j : T, w j • a j := by
            simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
          rw [hattach, hsplit, hw_sum, smul_zero, sub_zero, Finset.univ_eq_attach,
            Finset.sum_attach T fun i ↦ ν i • a i, hyT]
        let T₁ : Finset ι := T.erase j_min.val
        have hT₁_sub : T₁ ⊆ T := Finset.erase_subset j_min.val T
        have hyT₁ : y = ∑ i ∈ T₁, ν' i • a i := by
          rw [hyT_ν', ← Finset.insert_erase j_min.property,
            Finset.sum_insert (Finset.notMem_erase j_min.val T), hν'_min, zero_smul, zero_add]
        obtain ⟨J, lam, hJT₁, hliJ, hposJ, hyJ⟩ := ih T₁.card
          (hcard ▸ Finset.card_erase_lt_of_mem j_min.property) T₁ ν' rfl
          (fun i hi ↦ hν'_nonneg i (hT₁_sub hi)) hyT₁
        exact ⟨J, lam, hJT₁.trans hT₁_sub, hliJ, hposJ, hyJ⟩

private lemma exists_l1_le_norm_of_linearIndependent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {a : ι → E} {J : Finset ι} (hli : LinearIndependent ℝ (fun j : J ↦ a j)) :
    ∃ κ > 0, ∀ v : J → ℝ, ∑ j : J, |v j| ≤ κ * ‖∑ j : J, v j • a j‖ := by
  let L : (J → ℝ) →ₗ[ℝ] E := ∑ j : J, (LinearMap.proj j).smulRight (a j)
  have hL_apply : ∀ v : J → ℝ, L v = ∑ j : J, v j • a j :=
    fun v ↦ by simp [L, LinearMap.sum_apply]
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hv; have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    rw [hL_apply] at hsub
    ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (v₁ - v₂) hsub j)
  let e : (J → ℝ) ≃ₗ[ℝ] LinearMap.range L := LinearEquiv.ofInjective L hL_inj
  let T : LinearMap.range L →L[ℝ] (J → ℝ) := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨(J.card : ℝ) * ‖T‖ + 1, by positivity, fun v ↦ ?_⟩
  have hTev : T (e v) = v := e.symm_apply_apply v
  have hv_norm : ‖v‖ ≤ ‖T‖ * ‖L v‖ := calc
    ‖v‖ = ‖T (e v)‖ := by rw [hTev]
    _ ≤ ‖T‖ * ‖e v‖ := T.le_opNorm (e v)
    _ = ‖T‖ * ‖L v‖ := rfl
  calc
    ∑ j : J, |v j| ≤ ∑ _j : J, ‖v‖ := Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm v j
    _ = (J.card : ℝ) * ‖v‖ := by simp
    _ ≤ (J.card : ℝ) * (‖T‖ * ‖L v‖) := mul_le_mul_of_nonneg_left hv_norm (Nat.cast_nonneg J.card)
    _ = ((J.card : ℝ) * ‖T‖) * ‖∑ j : J, v j • a j‖ := by rw [mul_assoc, hL_apply]
    _ ≤ ((J.card : ℝ) * ‖T‖ + 1) * ‖∑ j : J, v j • a j‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

private lemma exists_uniform_linIndep_l1_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] (a : ι → E) :
    ∃ c > 0, ∀ (J : Finset ι) (lam : ι → ℝ), LinearIndependent ℝ (fun j : J ↦ a j) →
      ∑ j ∈ J, |lam j| ≤ c * ‖∑ j ∈ J, lam j • a j‖ := by
  classical
  cases nonempty_fintype ι
  let κOf : Finset ι → ℝ := fun J ↦
    if h : LinearIndependent ℝ (fun j : J ↦ a j) then
      (exists_l1_le_norm_of_linearIndependent h).choose else 0
  let c : ℝ := 1 + ∑ J : Finset ι, max (κOf J) 0
  have hc_pos : 0 < c := by
    have : 0 ≤ ∑ J : Finset ι, max (κOf J) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  refine ⟨c, hc_pos, fun J lam hli ↦ ?_⟩
  have hκJ : ∀ v : J → ℝ, ∑ j : J, |v j| ≤ κOf J * ‖∑ j : J, v j • a j‖ := by
    simp only [κOf, hli, ↓reduceDIte]
    exact (exists_l1_le_norm_of_linearIndependent hli).choose_spec.2
  have hκ_le_c : κOf J ≤ c := by
    have := le_max_left (κOf J) 0
    have := Finset.single_le_sum (f := fun J' ↦ max (κOf J') 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ J); linarith
  rw [← Finset.sum_attach J fun i ↦ |lam i|, ← Finset.sum_attach J fun i ↦ lam i • a i]
  exact (hκJ fun j ↦ lam j).trans (mul_le_mul_of_nonneg_right hκ_le_c (norm_nonneg _))

private lemma sub_metricProj_mem_active_cone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (a : ι → E) {b : ι → ℝ}
    (hne : (halfspaceInter a b).Nonempty) (x : E) :
    let p := metricProj (halfspaceInter a b) x
    ∃ (I : Finset ι) (μ : ι → ℝ),
      (∀ i ∈ I, ⟪a i, p⟫_ℝ = b i) ∧ (∀ i ∈ I, 0 ≤ μ i) ∧ x - p = ∑ i ∈ I, μ i • a i := by
  classical
  cases nonempty_fintype ι
  intro p
  have hclosed : IsClosed (halfspaceInter a b) := isClosed_halfspaceInter a b
  have hconv : Convex ℝ (halfspaceInter a b) := convex_halfspaceInter a b
  have hp_mem : p ∈ halfspaceInter a b := metricProj_mem hne hclosed hconv x
  let I : Finset ι := Finset.univ.filter fun i : ι ↦ ⟪a i, p⟫_ℝ = b i
  have hI_eq : ∀ i ∈ I, ⟪a i, p⟫_ℝ = b i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hpolar : ∀ d : E, (∀ i ∈ I, ⟪a i, d⟫_ℝ ≤ 0) → ⟪x - p, d⟫_ℝ ≤ 0 := by
    intro d hd
    let τ : ι → ℝ := fun i ↦
      if ⟪a i, p⟫_ℝ = b i then 1 else (b i - ⟪a i, p⟫_ℝ) / (|⟪a i, d⟫_ℝ| + 1)
    have hτ_pos : ∀ i : ι, 0 < τ i := by
      intro i; dsimp only [τ]; split_ifs with heq
      · exact zero_lt_one
      · have hle : ⟪a i, p⟫_ℝ ≤ b i := by have := mem_halfspaceInter_iff.mp hp_mem i; linarith
        exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle heq)) (by positivity)
    let t : ℝ := (insert 1 (Finset.univ.image τ)).inf' (Finset.insert_nonempty 1 _) id
    have ht_pos : 0 < t := by
      rw [Finset.lt_inf'_iff]; intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zero_lt_one
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr'; exact hτ_pos i
    have hptd_mem : p + t • d ∈ halfspaceInter a b := by
      rw [mem_halfspaceInter_iff]; intro i; rw [inner_add_right, inner_smul_right]
      by_cases hi : i ∈ I
      · have := hI_eq i hi
        have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (hd i hi); linarith
      · have hne_eq : ⟪a i, p⟫_ℝ ≠ b i :=
          fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have ht_le_τ : t ≤ τ i := Finset.inf'_le id
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        dsimp only [τ] at ht_le_τ
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_eq] at ht_le_τ
        have := (le_div_iff₀ (by positivity : 0 < |⟪a i, d⟫_ℝ| + 1)).mp ht_le_τ
        have hd_le : ⟪a i, d⟫_ℝ ≤ |⟪a i, d⟫_ℝ| + 1 :=
          (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
        have := mul_le_mul_of_nonneg_left hd_le (le_of_lt ht_pos); linarith
    have hvi := inner_sub_metricProj_le_zero hne hclosed hconv x hptd_mem
    change ⟪x - p, p + t • d - p⟫_ℝ ≤ 0 at hvi
    rw [add_sub_cancel_left, inner_smul_right] at hvi
    exact nonpos_of_mul_nonpos_right hvi ht_pos
  let B := stdOrthonormalBasis ℝ E
  let A : Matrix I (Fin (Module.finrank ℝ E)) ℝ := Matrix.of fun (i : I) k ↦ B.repr (a i) k
  let g : Fin (Module.finrank ℝ E) → ℝ := fun k ↦ B.repr (x - p) k
  let dv : (Fin (Module.finrank ℝ E) → ℝ) → E := fun v ↦ B.repr.symm (WithLp.toLp 2 v)
  have hinner_eq : ∀ (w : E) (v : Fin (Module.finrank ℝ E) → ℝ),
      ⟪w, dv v⟫_ℝ = (fun k ↦ B.repr w k) ⬝ᵥ v := by
    intro w v; rw [← B.repr.inner_map_map w (dv v)]
    simp only [dv, LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hfarkas_rhs : ∀ v : Fin (Module.finrank ℝ E) → ℝ, A *ᵥ v ≤ 0 → g ⬝ᵥ v ≤ 0 := by
    intro v hv
    have hd_active : ∀ i ∈ I, ⟪a i, dv v⟫_ℝ ≤ 0 := fun i hi ↦ by
      rw [hinner_eq (a i) v]; exact hv ⟨i, hi⟩
    have hxp_le := hpolar (dv v) hd_active; rwa [hinner_eq (x - p) v] at hxp_le
  obtain ⟨u, hu_nonneg, hu_eq⟩ := (Matrix.farkas_homogeneous A g).mpr hfarkas_rhs
  let μ : ι → ℝ := fun i ↦ if hi : i ∈ I then u ⟨i, hi⟩ else 0
  refine ⟨I, μ, hI_eq, fun i hi ↦ by simp only [μ, hi, ↓reduceDIte]; exact hu_nonneg ⟨i, hi⟩, ?_⟩
  have hsum_eq : ∑ i ∈ I, μ i • a i = ∑ j : I, u j • a j := by
    rw [← Finset.sum_attach I]; exact Finset.sum_congr rfl fun j _ ↦ by simp [μ, j.property]
  rw [hsum_eq]; symm
  have hpair_eq : ∀ v : Fin (Module.finrank ℝ E) → ℝ,
      ⟪∑ j : I, u j • a j, dv v⟫_ℝ = ⟪x - p, dv v⟫_ℝ := fun v ↦ calc
    ⟪∑ j : I, u j • a j, dv v⟫_ℝ = ∑ j : I, u j * ⟪a j, dv v⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
    _ = u ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hinner_eq (a j) v, dotProduct]
    _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = g ⬝ᵥ v := by rw [hu_eq]
    _ = ⟪x - p, dv v⟫_ℝ := (hinner_eq (x - p) v).symm
  let err : E := (∑ j : I, u j • a j) - (x - p)
  let v₀ : Fin (Module.finrank ℝ E) → ℝ := (B.repr err).ofLp
  have hdv₀ : dv v₀ = err := B.repr.symm_apply_apply err
  have herr_zero : ⟪err, err⟫_ℝ = 0 := calc
    ⟪err, err⟫_ℝ = ⟪∑ j : I, u j • a j, dv v₀⟫_ℝ - ⟪x - p, dv v₀⟫_ℝ := by
      rw [hdv₀, inner_sub_left]
    _ = 0 := sub_eq_zero.mpr (hpair_eq v₀)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp herr_zero)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

/-- **Hoffman's Polyhedral Residual Error Bound** (Hoffman, 1952): for any finite family
`a : ι → E` in a finite-dimensional real inner product space `E`, there exists a constant `c > 0`
depending only on `a` such that for every right-hand side `b : ι → ℝ` with
`(halfspaceInter a b).Nonempty` and every `x : E`,
`Metric.infDist x (halfspaceInter a b) ≤ c * ∑ i, max (⟪a i, x⟫_ℝ - b i) 0`. -/
theorem exists_hoffman_residual_bound (a : ι → E) :
    ∃ c > 0, ∀ (b : ι → ℝ), (halfspaceInter a b).Nonempty → ∀ x : E,
      Metric.infDist x (halfspaceInter a b) ≤ c * ∑ i, max (⟪a i, x⟫_ℝ - b i) 0 := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_uniform_linIndep_l1_bound a
  refine ⟨c, hc_pos, fun b hne x ↦ ?_⟩
  let p := metricProj (halfspaceInter a b) x
  have hp_mem : p ∈ halfspaceInter a b :=
    metricProj_mem hne (isClosed_halfspaceInter a b) (convex_halfspaceInter a b) x
  have hdist_le : Metric.infDist x (halfspaceInter a b) ≤ ‖x - p‖ :=
    (Metric.infDist_le_dist_of_mem hp_mem).trans_eq (dist_eq_norm x p)
  have hres_nonneg : 0 ≤ ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  by_cases hxp : ‖x - p‖ = 0
  · exact hdist_le.trans (by rw [hxp]; exact mul_nonneg (le_of_lt hc_pos) hres_nonneg)
  · have hxp_pos : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxp)
    obtain ⟨I, μ, hI_eq, hμ_nonneg, hxp_cone⟩ := sub_metricProj_mem_active_cone a hne x
    obtain ⟨J, lam, hJI, hliJ, hlam_pos, hxp_J⟩ :=
      exists_linIndep_conic_comb a I μ hμ_nonneg (x - p) hxp_cone
    have hl1_le : ∑ j ∈ J, lam j ≤ c * ‖x - p‖ := by
      have habs : ∑ j ∈ J, lam j = ∑ j ∈ J, |lam j| :=
        Finset.sum_congr rfl fun j hj ↦ (abs_of_pos (hlam_pos j hj)).symm
      rw [habs, hxp_J]; exact hc_bound J lam hliJ
    have hsq_bound : ‖x - p‖ * ‖x - p‖ ≤
        ‖x - p‖ * (c * ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0) := calc
      ‖x - p‖ * ‖x - p‖ = ⟪x - p, x - p⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
      _ = ⟪∑ j ∈ J, lam j • a j, x - p⟫_ℝ := by nth_rw 1 [hxp_J]
      _ = ∑ j ∈ J, lam j * ⟪a j, x - p⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
      _ ≤ ∑ j ∈ J, lam j * (∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hterm : ⟪a j, x - p⟫_ℝ ≤ ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0 := by
          rw [inner_sub_right, hI_eq j (hJI hj)]
          exact (le_max_left _ 0).trans (Finset.single_le_sum
            (f := fun i ↦ max (⟪a i, x⟫_ℝ - b i) 0)
            (fun _ _ ↦ le_max_right _ 0) (Finset.mem_univ j))
        exact mul_le_mul_of_nonneg_left hterm (le_of_lt (hlam_pos j hj))
      _ = (∑ j ∈ J, lam j) * (∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0) := by rw [Finset.sum_mul]
      _ ≤ (c * ‖x - p‖) * (∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0) :=
        mul_le_mul_of_nonneg_right hl1_le hres_nonneg
      _ = ‖x - p‖ * (c * ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0) := by ring
    exact hdist_le.trans (le_of_mul_le_mul_left hsq_bound hxp_pos)

/-- **Hoffman's Halfspace Distance Error Bound**: for any finite family `a : ι → E` in a
finite-dimensional real inner product space `E`, there exists a constant `β > 0` depending only on
`a` such that whenever `halfspaceInter a b` is nonempty, every `x : E` satisfies
`Metric.infDist x (halfspaceInter a b) ≤ β * ∑ i, Metric.infDist x (halfspace (a i) (b i))`. -/
theorem exists_hoffman_infDist_bound (a : ι → E) :
    ∃ β > 0, ∀ (b : ι → ℝ), (halfspaceInter a b).Nonempty → ∀ x : E,
      Metric.infDist x (halfspaceInter a b) ≤
        β * ∑ i, Metric.infDist x (halfspace (a i) (b i)) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_hoffman_residual_bound a
  let M : ℝ := 1 + ∑ j : ι, ‖a j‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ j : ι, ‖a j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; linarith
  refine ⟨c * M, mul_pos hc_pos hM_pos, fun b hne x ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hterm : ∀ i : ι,
      max (⟪a i, x⟫_ℝ - b i) 0 = ‖a i‖ * Metric.infDist x (halfspace (a i) (b i)) := by
    intro i; by_cases hai : a i = 0
    · have hb_nonneg : 0 - b i ≤ 0 := by simpa [hai] using mem_halfspaceInter_iff.mp hx₀ i
      have hx_le : ⟪a i, x⟫_ℝ - b i ≤ 0 := by simpa [hai] using hb_nonneg
      rw [max_eq_right hx_le, hai, norm_zero, zero_mul]
    · rw [infDist_halfspace_eq hai (b i) x, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hai)]
  have hsum_le : ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0 ≤
      M * ∑ i : ι, Metric.infDist x (halfspace (a i) (b i)) := calc
    ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0
        = ∑ i : ι, ‖a i‖ * Metric.infDist x (halfspace (a i) (b i)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ ≤ ∑ i : ι, M * Metric.infDist x (halfspace (a i) (b i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hai_le : ‖a i‖ ≤ M := by
        have := Finset.single_le_sum (f := fun j ↦ ‖a j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i); linarith
      exact mul_le_mul_of_nonneg_right hai_le Metric.infDist_nonneg
    _ = M * ∑ i : ι, Metric.infDist x (halfspace (a i) (b i)) := by rw [← Finset.mul_sum]
  calc
    Metric.infDist x (halfspaceInter a b)
        ≤ c * ∑ i : ι, max (⟪a i, x⟫_ℝ - b i) 0 := hc_bound b ⟨x₀, hx₀⟩ x
    _ ≤ c * (M * ∑ i : ι, Metric.infDist x (halfspace (a i) (b i))) :=
      mul_le_mul_of_nonneg_left hsum_le (le_of_lt hc_pos)
    _ = (c * M) * ∑ i : ι, Metric.infDist x (halfspace (a i) (b i)) := by rw [mul_assoc]

/-- Canonical positive Hoffman constant associated to a finite family of halfspace normals
`a : ι → E`, chosen uniformly over all right-hand sides `b : ι → ℝ`. -/
noncomputable def hoffmanConst (a : ι → E) : ℝ := (exists_hoffman_infDist_bound a).choose

/-- Definitional unfolding of `Optimization.hoffmanConst`. -/
theorem hoffmanConst_def (a : ι → E) :
    hoffmanConst a = (exists_hoffman_infDist_bound a).choose := by rfl

/-- The Hoffman constant `hoffmanConst a` is strictly positive. -/
theorem hoffmanConst_pos (a : ι → E) : 0 < hoffmanConst a := by
  rw [hoffmanConst_def]; exact (exists_hoffman_infDist_bound a).choose_spec.1

/-- Distance from any point `x : E` to a nonempty polyhedral intersection `halfspaceInter a b` is
bounded by `hoffmanConst a` times the sum of distances to the individual halfspaces. -/
theorem infDist_halfspaceInter_le_hoffmanConst_mul_sum (a : ι → E) {b : ι → ℝ}
    (hne : (halfspaceInter a b).Nonempty) (x : E) :
    Metric.infDist x (halfspaceInter a b) ≤
      hoffmanConst a * ∑ i, Metric.infDist x (halfspace (a i) (b i)) := by
  rw [hoffmanConst_def]; exact (exists_hoffman_infDist_bound a).choose_spec.2 b hne x

end HoffmanBound

/-! ### 3. Sharpness and Feasibility Witnesses in `ℝ²` -/

section SharpnessWitnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

/-- Sharpness of dependence on normal geometry in `EuclideanSpace ℝ (Fin 2)`: for the acute wedge
with normals `a₀ = (1, 0)` and `a₁ = (-1, ε)` (`0 < ε`) and right-hand side `b = 0`, the origin
belongs to `halfspaceInter a 0`, and any constant `β` bounding
`Metric.infDist x (halfspaceInter a 0) ≤ β * ∑ i, Metric.infDist x (halfspace (a i) 0)` at
`x = (0, 1)` satisfies `1 / ε ≤ β`. -/
theorem one_div_le_of_planar_wedge_infDist_bound {ε β : ℝ} (hε : 0 < ε) :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), ε]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ halfspaceInter a 0 ∧
      (Metric.infDist x (halfspaceInter a 0) ≤
        β * ∑ i : Fin 2, Metric.infDist x (halfspace (a i) 0) → 1 / ε ≤ β) := by
  intro a x
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ halfspaceInter a 0 := by
    rw [mem_halfspaceInter_iff]; intro i; simp
  refine ⟨hzero_mem, fun hbound ↦ ?_⟩
  have h_one_le_infDist : 1 ≤ Metric.infDist x (halfspaceInter a 0) := by
    rw [Metric.le_infDist ⟨0, hzero_mem⟩]; intro z hz; rw [mem_halfspaceInter_iff] at hz
    have hz0 := hz 0; have hz1 := hz 1; rw [inner_fin2] at hz0 hz1
    change 1 * z 0 + 0 * z 1 - 0 ≤ 0 at hz0
    change (-1 : ℝ) * z 0 + ε * z 1 - 0 ≤ 0 at hz1
    have hz1_nonpos : z 1 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith : ε * z 1 ≤ 0) hε
    rw [dist_eq_norm]
    calc
      (1 : ℝ) ≤ 1 - z 1 := by linarith
      _ ≤ |1 - z 1| := le_abs_self _
      _ = ‖(x - z) 1‖ := by simp [x]
      _ ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) 1
  have hx_mem0 : x ∈ halfspace (a 0) 0 := by
    rw [mem_halfspace_iff, inner_fin2]; change (1 : ℝ) * 0 + 0 * 1 - 0 ≤ 0; norm_num
  have ha1_norm_ge_one : 1 ≤ ‖a 1‖ := calc
    (1 : ℝ) = |(-1 : ℝ)| := by norm_num
    _ = ‖(a 1) 0‖ := by simp [a]
    _ ≤ ‖a 1‖ := PiLp.norm_apply_le (a 1) 0
  have ha1_ne : a 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha1_norm_ge_one; linarith
  have ha1_inner : ⟪a 1, x⟫_ℝ - 0 = ε := by
    rw [inner_fin2]; change (-1 : ℝ) * 0 + ε * 1 - 0 = ε; ring
  have hsum_eq : ∑ i : Fin 2, Metric.infDist x (halfspace (a i) 0) = ε / ‖a 1‖ := by
    rw [Fin.sum_univ_two, Metric.infDist_zero_of_mem hx_mem0, zero_add,
      infDist_halfspace_eq ha1_ne 0 x]
    change max (⟪a 1, x⟫_ℝ - 0) 0 / ‖a 1‖ = ε / ‖a 1‖
    rw [ha1_inner, max_eq_left (le_of_lt hε)]
  have hsum_pos : 0 < ε / ‖a 1‖ := div_pos hε (lt_of_lt_of_le zero_lt_one ha1_norm_ge_one)
  have hsum_le_ε : ε / ‖a 1‖ ≤ ε := div_le_self (le_of_lt hε) ha1_norm_ge_one
  rw [hsum_eq] at hbound
  have hβ_pos : 0 < β := by
    by_contra hβ_nonpos; push Not at hβ_nonpos
    have := mul_nonpos_of_nonpos_of_nonneg hβ_nonpos (le_of_lt hsum_pos); linarith
  have h1_le_βε : 1 ≤ β * ε :=
    (h_one_le_infDist.trans hbound).trans (mul_le_mul_of_nonneg_left hsum_le_ε (le_of_lt hβ_pos))
  exact (div_le_iff₀ hε).mpr (by linarith)

/-- As the wedge angle parameter `ε > 0` tends to zero, `hoffmanConst` on the planar wedge blows
up at rate at least `1 / ε`. -/
theorem one_div_le_hoffmanConst_planar_wedge {ε : ℝ} (hε : 0 < ε) :
    1 / ε ≤ hoffmanConst
      (![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), ε]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), ε]]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hw := one_div_le_of_planar_wedge_infDist_bound (β := hoffmanConst a) hε
  exact hw.2 (infDist_halfspaceInter_le_hoffmanConst_mul_sum a ⟨0, hw.1⟩ x)

/-- Two individually nonempty parallel halfspaces `x₀ ≤ -1` and `-x₀ ≤ -1` in
`EuclideanSpace ℝ (Fin 2)` whose intersection `halfspaceInter a b` is empty, showing the necessity
of the `(halfspaceInter a b).Nonempty` hypothesis in Hoffman's error bound. -/
theorem halfspaceInter_inconsistent_planar_eq_empty :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 0]]
    let b : Fin 2 → ℝ := fun _ ↦ -1
    (halfspace (a 0) (b 0)).Nonempty ∧
      (halfspace (a 1) (b 1)).Nonempty ∧ halfspaceInter a b = ∅ := by
  intro a b
  have ha0 : a 0 ≠ 0 := fun h ↦ by
    have h0 : (a 0) 0 = 0 := by simp [h]
    simp [a] at h0
  have ha1 : a 1 ≠ 0 := fun h ↦ by
    have h0 : (a 1) 0 = 0 := by simp [h]
    simp [a] at h0
  refine ⟨nonempty_halfspace ha0 (b 0), nonempty_halfspace ha1 (b 1), ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx; rw [mem_halfspaceInter_iff] at hx
  have hx0 := hx 0; have hx1 := hx 1; rw [inner_fin2] at hx0 hx1
  change (1 : ℝ) * x 0 + 0 * x 1 - (-1) ≤ 0 at hx0
  change (-1 : ℝ) * x 0 + 0 * x 1 - (-1) ≤ 0 at hx1
  linarith

end SharpnessWitnesses

end Optimization
