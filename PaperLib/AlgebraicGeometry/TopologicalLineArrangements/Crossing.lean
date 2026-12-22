module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.ProjectiveExamples
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
public import Mathlib.Topology.Instances.ZMod

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossing Pseudolines and Crossing Pseudoline Arrangements

This module refines topological line arrangements in `PaperLib` by introducing local transverse
crossing coordinates (`TopologicalSpace.CrossesAt`) and crossing pseudoline arrangements on spaces
homeomorphic to $\mathbb{RP}^2$ (`TopologicalSpace.IsCrossingPseudolineArrangement`).

## Main declarations

- `TopologicalSpace.CrossesAt`, `TopologicalSpace.crossesAt_def`, `TopologicalSpace.crossesAt_iff`,
  `TopologicalSpace.CrossesAt.mem_left`, `TopologicalSpace.CrossesAt.mem_right`,
  `TopologicalSpace.CrossesAt.symm`: local flat-crossing predicate for pairs of subsets at a point
  and its basic API.
- `TopologicalSpace.not_crossesAt_tangent_axis_parabola`: negative non-crossing witness in
  $\mathbb{R}^2$ showing that the axis $\{v_1 = 0\}$ and tangent parabola $\{v_1 = v_0^2\}$ do not
  cross at $0$.
- `Homeomorph.crossesAt_image`, `Homeomorph.crossesAt_image_iff`,
  `Homeomorph.isCrossingPseudolineArrangement_image`,
  `Homeomorph.isCrossingPseudolineArrangement_image_iff`: ambient homeomorphism invariance of local
  crossing and crossing pseudoline arrangements.
- `Projectivization.crossesAt_orthogonalLine`,
  `Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine`,
  `TopologicalSpace.isCrossingPseudolineArrangement_image_greatCircleLine`: transverse
  crossing of distinct straight projective lines in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ and
  great-circle lines in $\mathbb{RP}^2$.
- `TopologicalSpace.IsCrossingPseudolineArrangement`,
  `TopologicalSpace.not_isCrossingPseudolineArrangement_of_finite`,
  `TopologicalSpace.not_isCrossingPseudolineArrangement_fanoArrangement`: crossing pseudoline
  arrangements on $\mathbb{RP}^2$-homeomorphic carriers and separation from the finite Fano plane
  arrangement over $\mathbb{F}_2$.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace TopologicalSpace

section CrossesAt

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets `L₁, L₂ : Set X` *cross transversely* at `p : X` (`CrossesAt L₁ L₂ p`) if there
exists an open neighborhood `U` of `p` and a homeomorphism `φ : ↥U ≃ₜ (Fin 2 → ℝ)` sending `p` to
`0` such that `L₁ ∩ U` and `L₂ ∩ U` correspond to `{u | u 1 = 0}` and `{u | u 0 = 0}`. -/
def CrossesAt (L₁ L₂ : Set X) (p : X) : Prop :=
  ∃ (U : Set X) (_hU : IsOpen U) (hp : p ∈ U) (φ : ↥U ≃ₜ (Fin 2 → ℝ)),
    φ ⟨p, hp⟩ = 0 ∧
      (∀ q : U, q.val ∈ L₁ ↔ (φ q) 1 = 0) ∧
      (∀ q : U, q.val ∈ L₂ ↔ (φ q) 0 = 0)

/-- Definitional unfolding of `TopologicalSpace.CrossesAt`. -/
lemma crossesAt_def (L₁ L₂ : Set X) (p : X) :
    CrossesAt L₁ L₂ p =
      (∃ (U : Set X) (_hU : IsOpen U) (hp : p ∈ U) (φ : ↥U ≃ₜ (Fin 2 → ℝ)),
        φ ⟨p, hp⟩ = 0 ∧
          (∀ q : U, q.val ∈ L₁ ↔ (φ q) 1 = 0) ∧
          (∀ q : U, q.val ∈ L₂ ↔ (φ q) 0 = 0)) := by
  rfl

/-- Logical characterization of `TopologicalSpace.CrossesAt`. -/
@[grind =]
lemma crossesAt_iff {L₁ L₂ : Set X} {p : X} :
    CrossesAt L₁ L₂ p ↔
      ∃ (U : Set X) (_hU : IsOpen U) (hp : p ∈ U) (φ : ↥U ≃ₜ (Fin 2 → ℝ)),
        φ ⟨p, hp⟩ = 0 ∧
          (∀ q : U, q.val ∈ L₁ ↔ (φ q) 1 = 0) ∧
          (∀ q : U, q.val ∈ L₂ ↔ (φ q) 0 = 0) :=
  Iff.rfl

/-- If `L₁` and `L₂` cross at `p`, then `p ∈ L₁`. -/
lemma CrossesAt.mem_left {L₁ L₂ : Set X} {p : X} (h : CrossesAt L₁ L₂ p) : p ∈ L₁ := by
  obtain ⟨U, -, hp, φ, hφ0, h1, -⟩ := h
  exact (h1 ⟨p, hp⟩).mpr (by rw [hφ0]; rfl)

/-- If `L₁` and `L₂` cross at `p`, then `p ∈ L₂`. -/
lemma CrossesAt.mem_right {L₁ L₂ : Set X} {p : X} (h : CrossesAt L₁ L₂ p) : p ∈ L₂ := by
  obtain ⟨U, -, hp, φ, hφ0, -, h2⟩ := h
  exact (h2 ⟨p, hp⟩).mpr (by rw [hφ0]; rfl)

private def fin2SwapHomeomorph : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _
  continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _

/-- Transverse crossing is symmetric in the two subsets. -/
theorem CrossesAt.symm {L₁ L₂ : Set X} {p : X} (h : CrossesAt L₁ L₂ p) :
    CrossesAt L₂ L₁ p := by
  obtain ⟨U, hU, hp, φ, hφ0, h1, h2⟩ := h
  refine ⟨U, hU, hp, φ.trans fin2SwapHomeomorph, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [fin2SwapHomeomorph, hφ0]
  · intro q
    simpa [fin2SwapHomeomorph] using h2 q
  · intro q
    simpa [fin2SwapHomeomorph] using h1 q

end CrossesAt

section NonCrossingWitness

private lemma mem_ball_zero_fin2_iff {r : ℝ} {v : Fin 2 → ℝ} (hr : 0 < r) :
    v ∈ Metric.ball (0 : Fin 2 → ℝ) r ↔ |v 0| < r ∧ |v 1| < r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_two]
  simp

private lemma intermediate_value_Icc_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    (0 < f 0 ∧ 0 < f 1) ∨ (f 0 < 0 ∧ f 1 < 0) := by
  have h0_ne : f 0 ≠ 0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have h1_ne : f 1 ≠ 0 := hne 1 ⟨zero_le_one, le_rfl⟩
  rcases lt_or_gt_of_ne h0_ne with h0 | h0 <;> rcases lt_or_gt_of_ne h1_ne with h1 | h1
  · exact Or.inr ⟨h0, h1⟩
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf ⟨h0.le, h1.le⟩
    exact False.elim (hne t ht hft)
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf ⟨h1.le, h0.le⟩
    exact False.elim (hne t ht hft)
  · exact Or.inl ⟨h0, h1⟩

/-- Negative non-crossing witness in $\mathbb{R}^2$: the horizontal axis `{v | v 1 = 0}` and the
tangent parabola `{v | v 1 = v 0 ^ 2}` meet at `0` without crossing transversely. -/
theorem not_crossesAt_tangent_axis_parabola :
    ¬ CrossesAt ({v : Fin 2 → ℝ | v 1 = 0}) ({v : Fin 2 → ℝ | v 1 = v 0 ^ 2}) 0 := by
  rintro ⟨U, hU, hp, φ, -, hL₁, hL₂⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 hp
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδsq_lt_r : δ ^ 2 < r := by
    have hle : δ ^ 2 ≤ δ := by nlinarith
    exact lt_of_le_of_lt hle hδ_lt_r
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![(2 * t - 1) * δ, δ ^ 2]
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ⟨ht0, ht1⟩ ↦ by
    refine hball ((mem_ball_zero_fin2_iff hr).mpr ⟨?_, ?_⟩)
    · have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |((2 * t - 1) * δ)|
          = |2 * t - 1| * |δ| := abs_mul _ _
        _ ≤ 1 * δ := mul_le_mul habs (abs_of_pos hδ_pos).le (abs_nonneg _) zero_le_one
        _ = δ := one_mul δ
        _ < r := hδ_lt_r
    · simpa [γ, abs_of_nonneg (sq_nonneg δ)] using hδsq_lt_r
  let γ₀ : Icc (0 : ℝ) 1 → ↥U := fun t ↦ ⟨γ t.val, hγ_mem t.val t.property⟩
  have hγ_cont : Continuous γ :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [γ] <;> fun_prop
  have hγ₀_cont : Continuous γ₀ :=
    (hγ_cont.comp continuous_subtypeVal).subtype_mk (fun t ↦ hγ_mem t.val t.property)
  let g : ℝ → ℝ := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) 1 then (φ ⟨γ t, hγ_mem t ht⟩) 1 else 0
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Icc (0 : ℝ) 1).domRestrict g = fun t : Icc (0 : ℝ) 1 ↦ (φ (γ₀ t)) 1 := by
      ext t
      change (if ht : t.val ∈ Icc (0 : ℝ) 1 then (φ ⟨γ t.val, hγ_mem t.val ht⟩) 1 else 0) =
        (φ (γ₀ t)) 1
      split_ifs with ht
      · rfl
      · exact False.elim (ht t.property)
    rw [hfun]
    exact (continuous_apply 1).comp (φ.continuous.comp hγ₀_cont)
  have hg_ne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht ↦ by
    have hnotL₁ : γ t ∉ ({v : Fin 2 → ℝ | v 1 = 0}) := by
      simp [γ, hδ_pos.ne']
    have hg_eq : g t = (φ ⟨γ t, hγ_mem t ht⟩) 1 := by simp [g, ht.1, ht.2]
    rw [hg_eq, Ne, ← hL₁ ⟨γ t, hγ_mem t ht⟩]
    exact hnotL₁
  let q₁ : ↥U := ⟨γ 0, hγ_mem 0 ⟨le_rfl, zero_le_one⟩⟩
  let q₂ : ↥U := ⟨γ 1, hγ_mem 1 ⟨zero_le_one, le_rfl⟩⟩
  have hq₁_0 : (φ q₁) 0 = 0 := by
    refine (hL₂ q₁).mp ?_
    simp [q₁, γ, mem_ofPred_eq]
  have hq₂_0 : (φ q₂) 0 = 0 := by
    refine (hL₂ q₂).mp ?_
    simp [q₂, γ, mem_ofPred_eq]
    ring
  have hg0 : g 0 = (φ q₁) 1 := by simp [g, q₁]
  have hg1 : g 1 = (φ q₂) 1 := by simp [g, q₂]
  have hsame : (0 < (φ q₁) 1 ∧ 0 < (φ q₂) 1) ∨ ((φ q₁) 1 < 0 ∧ (φ q₂) 1 < 0) := by
    simpa [hg0, hg1] using intermediate_value_Icc_zero hg_cont hg_ne
  let η : ℝ → Fin 2 → ℝ := fun t ↦ ![0, (1 - t) * (φ q₁) 1 + t * (φ q₂) 1]
  have hη_cont : Continuous η :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [η] <;> fun_prop
  let h : ℝ → ℝ := fun t ↦ (φ.symm (η t)).val 0
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) :=
    ((continuous_apply 0).comp
      (continuous_subtypeVal.comp (φ.symm.continuous.comp hη_cont))).continuousOn
  have hh0 : h 0 < 0 := by
    have hη0 : η 0 = φ q₁ := by
      ext i
      fin_cases i
      · simp [η, hq₁_0]
      · simp [η]
    have hq₁_val : (φ.symm (η 0)).val = γ 0 := by
      rw [hη0, φ.symm_apply_apply]
    change (φ.symm (η 0)).val 0 < 0
    rw [hq₁_val]
    simp only [γ, mul_zero, zero_sub, neg_one_mul, Matrix.cons_val_zero]
    linarith
  have hh1 : 0 < h 1 := by
    have hη1 : η 1 = φ q₂ := by
      ext i
      fin_cases i
      · simp [η, hq₂_0]
      · simp [η]
    have hq₂_val : (φ.symm (η 1)).val = γ 1 := by
      rw [hη1, φ.symm_apply_apply]
    change 0 < (φ.symm (η 1)).val 0
    rw [hq₂_val]
    simp only [γ, mul_one, Matrix.cons_val_zero]
    linarith
  obtain ⟨t, ht, hht⟩ := intermediate_value_Icc zero_le_one hh_cont ⟨hh0.le, hh1.le⟩
  have hmemL₂ : (φ.symm (η t)).val ∈ ({v : Fin 2 → ℝ | v 1 = v 0 ^ 2}) := by
    rw [hL₂ (φ.symm (η t)), φ.apply_symm_apply]
    rfl
  have hnotL₁ : (φ.symm (η t)).val ∉ ({v : Fin 2 → ℝ | v 1 = 0}) := by
    rw [hL₁ (φ.symm (η t)), φ.apply_symm_apply]
    dsimp [η]
    rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpos : 0 < (1 - t) * (φ q₁) 1 + t * (φ q₂) 1 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using ha
        · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have h1p : 0 ≤ (1 - t) * (φ q₁) 1 := mul_nonneg h1t ha.le
          have h2p : 0 < t * (φ q₂) 1 := mul_pos ht0 hb
          linarith
      exact hpos.ne'
    · have hneg : (1 - t) * (φ q₁) 1 + t * (φ q₂) 1 < 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using ha
        · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have h1n : (1 - t) * (φ q₁) 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1t ha.le
          have h2n : t * (φ q₂) 1 < 0 := mul_neg_of_pos_of_neg ht0 hb
          linarith
      exact hneg.ne
  rw [mem_ofPred_eq] at hmemL₂ hnotL₁
  have hval0 : h t = (φ.symm (η t)).val 0 := rfl
  rw [← hval0, hht] at hmemL₂
  simp only [zero_pow (by decide : 2 ≠ 0)] at hmemL₂
  exact hnotL₁ hmemL₂

end NonCrossingWitness

section CrossingArrangement

variable {X : Type*} [TopologicalSpace X]

/-- A collection `𝒜 : Set (Set X)` is a *crossing pseudoline arrangement* if `X` is homeomorphic
to $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, `𝒜` is a topological line arrangement, and any two
distinct members of `𝒜` cross transversely (`TopologicalSpace.CrossesAt`) at every common
point. -/
def IsCrossingPseudolineArrangement (𝒜 : Set (Set X)) : Prop :=
  Nonempty (X ≃ₜ ℙ ℝ (Fin 3 → ℝ)) ∧
    IsTopologicalLineArrangement 𝒜 ∧
    ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∀ p : X, p ∈ L₁ → p ∈ L₂ → CrossesAt L₁ L₂ p

/-- Definitional unfolding of `TopologicalSpace.IsCrossingPseudolineArrangement`. -/
lemma isCrossingPseudolineArrangement_def (𝒜 : Set (Set X)) :
    IsCrossingPseudolineArrangement 𝒜 =
      (Nonempty (X ≃ₜ ℙ ℝ (Fin 3 → ℝ)) ∧
        IsTopologicalLineArrangement 𝒜 ∧
        ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∀ p : X, p ∈ L₁ → p ∈ L₂ → CrossesAt L₁ L₂ p) := by
  rfl

/-- Logical characterization of `TopologicalSpace.IsCrossingPseudolineArrangement`. -/
@[grind =]
lemma isCrossingPseudolineArrangement_iff {𝒜 : Set (Set X)} :
    IsCrossingPseudolineArrangement 𝒜 ↔
      Nonempty (X ≃ₜ ℙ ℝ (Fin 3 → ℝ)) ∧
        IsTopologicalLineArrangement 𝒜 ∧
        ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∀ p : X, p ∈ L₁ → p ∈ L₂ → CrossesAt L₁ L₂ p :=
  Iff.rfl

/-- Any space supporting a crossing pseudoline arrangement is homeomorphic to
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
lemma IsCrossingPseudolineArrangement.nonempty_homeomorph_projectivization
    {𝒜 : Set (Set X)} (h𝒜 : IsCrossingPseudolineArrangement 𝒜) :
    Nonempty (X ≃ₜ ℙ ℝ (Fin 3 → ℝ)) :=
  h𝒜.1

/-- Every crossing pseudoline arrangement is a topological line arrangement. -/
lemma IsCrossingPseudolineArrangement.isTopologicalLineArrangement
    {𝒜 : Set (Set X)} (h𝒜 : IsCrossingPseudolineArrangement 𝒜) :
    IsTopologicalLineArrangement 𝒜 :=
  h𝒜.2.1

/-- Every crossing pseudoline arrangement is an incidence line arrangement. -/
lemma IsCrossingPseudolineArrangement.isLineArrangement
    {𝒜 : Set (Set X)} (h𝒜 : IsCrossingPseudolineArrangement 𝒜) :
    LineArrangement.IsLineArrangement 𝒜 :=
  LineArrangement.isLineArrangement_iff.mpr
    fun _ hL₁ _ hL₂ hne ↦ h𝒜.isTopologicalLineArrangement.existsUnique_inter hL₁ hL₂ hne

/-- Any two distinct lines of a crossing pseudoline arrangement cross transversely at any common
point. -/
lemma IsCrossingPseudolineArrangement.crossesAt {𝒜 : Set (Set X)}
    (h𝒜 : IsCrossingPseudolineArrangement 𝒜) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) {p : X} (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) :
    CrossesAt L₁ L₂ p :=
  h𝒜.2.2 L₁ hL₁ L₂ hL₂ hne p hp₁ hp₂

/-- Every subcollection of a crossing pseudoline arrangement is a crossing pseudoline
arrangement. -/
theorem IsCrossingPseudolineArrangement.mono {𝒜 ℬ : Set (Set X)}
    (h𝒜 : IsCrossingPseudolineArrangement 𝒜) (hℬ : ℬ ⊆ 𝒜) :
    IsCrossingPseudolineArrangement ℬ :=
  ⟨h𝒜.nonempty_homeomorph_projectivization,
    h𝒜.isTopologicalLineArrangement.mono hℬ,
    fun _ hL₁ _ hL₂ hne _ hp₁ hp₂ ↦
      h𝒜.crossesAt (hℬ hL₁) (hℬ hL₂) hne hp₁ hp₂⟩

/-- No finite topological space supports a crossing pseudoline arrangement. -/
theorem not_isCrossingPseudolineArrangement_of_finite [Finite X] (𝒜 : Set (Set X)) :
    ¬ IsCrossingPseudolineArrangement 𝒜 := by
  intro h𝒜
  obtain ⟨e⟩ := h𝒜.nonempty_homeomorph_projectivization
  obtain ⟨L, hL⟩ := Projectivization.exists_isPseudoline_projectivization
  have hinfL : Infinite ↥L := Set.infinite_coe_iff.mpr hL.infinite
  have hinfP : Infinite (ℙ ℝ (Fin 3 → ℝ)) :=
    Infinite.of_injective (Subtype.val : ↥L → ℙ ℝ (Fin 3 → ℝ)) Subtype.val_injective
  have hinfX : Infinite X := Infinite.of_injective e.symm e.symm.injective
  exact not_finite X

/-- Negative non-$\mathbb{RP}^2$ witness: the Fano plane arrangement over $\mathbb{F}_2$ is not
a crossing pseudoline arrangement. -/
theorem not_isCrossingPseudolineArrangement_fanoArrangement :
    ¬ IsCrossingPseudolineArrangement LineArrangement.fanoArrangement :=
  not_isCrossingPseudolineArrangement_of_finite LineArrangement.fanoArrangement

end CrossingArrangement

end TopologicalSpace

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma symm_apply_mem_iff (h : X ≃ₜ Y) {s : Set X} {y : Y} :
    h.symm y ∈ s ↔ y ∈ h '' s :=
  ⟨fun hy ↦ ⟨h.symm y, hy, h.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h.symm_apply_apply x).symm ▸ hx⟩

/-- Transverse crossing is preserved under ambient homeomorphisms. -/
theorem crossesAt_image (h : X ≃ₜ Y) {L₁ L₂ : Set X} {p : X}
    (hcr : TopologicalSpace.CrossesAt L₁ L₂ p) :
    TopologicalSpace.CrossesAt (h '' L₁) (h '' L₂) (h p) := by
  obtain ⟨U, hU, hp, φ, hφ0, h1, h2⟩ := hcr
  refine ⟨h '' U, h.isOpen_image.mpr hU, mem_image_of_mem h hp, (h.image U).symm.trans φ,
    ?_, ?_, ?_⟩
  · have hsub : (h.image U).symm ⟨h p, mem_image_of_mem h hp⟩ = ⟨p, hp⟩ :=
      (h.image U).symm_apply_apply ⟨p, hp⟩
    simpa [hsub] using hφ0
  · intro q
    have hmem : q.val ∈ h '' L₁ ↔ ((h.image U).symm q).val ∈ L₁ := by
      have hsymm : ((h.image U).symm q).val = h.symm q.val := rfl
      rw [hsymm, h.symm_apply_mem_iff]
    simpa [hmem] using h1 ((h.image U).symm q)
  · intro q
    have hmem : q.val ∈ h '' L₂ ↔ ((h.image U).symm q).val ∈ L₂ := by
      have hsymm : ((h.image U).symm q).val = h.symm q.val := rfl
      rw [hsymm, h.symm_apply_mem_iff]
    simpa [hmem] using h2 ((h.image U).symm q)

/-- Transverse crossing is invariant under ambient homeomorphisms. -/
@[simp]
theorem crossesAt_image_iff (h : X ≃ₜ Y) {L₁ L₂ : Set X} {p : X} :
    TopologicalSpace.CrossesAt (h '' L₁) (h '' L₂) (h p) ↔
      TopologicalSpace.CrossesAt L₁ L₂ p := by
  refine ⟨fun himg ↦ ?_, h.crossesAt_image⟩
  have hpre := h.symm.crossesAt_image himg
  have hL₁ : ⇑h.symm '' (⇑h '' L₁) = L₁ := by ext x; simp
  have hL₂ : ⇑h.symm '' (⇑h '' L₂) = L₂ := by ext x; simp
  rwa [hL₁, hL₂, h.symm_apply_apply] at hpre

/-- The image of a crossing pseudoline arrangement under an ambient homeomorphism is a crossing
pseudoline arrangement. -/
theorem isCrossingPseudolineArrangement_image (h : X ≃ₜ Y) {𝒜 : Set (Set X)}
    (h𝒜 : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜) :
    TopologicalSpace.IsCrossingPseudolineArrangement ((Set.image ⇑h) '' 𝒜) := by
  obtain ⟨e⟩ := h𝒜.nonempty_homeomorph_projectivization
  refine ⟨⟨h.symm.trans e⟩, h.isTopologicalLineArrangement_image h𝒜.isTopologicalLineArrangement,
    ?_⟩
  rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne q hq₁ hq₂
  have hLne : L₁ ≠ L₂ := fun hEq ↦ hne (congrArg (Set.image ⇑h) hEq)
  obtain ⟨p₁, hp₁, rfl⟩ := hq₁
  have hp₂ : p₁ ∈ L₂ := by
    obtain ⟨p₂, hp₂, hp₂eq⟩ := hq₂
    rwa [h.injective hp₂eq] at hp₂
  exact h.crossesAt_image (h𝒜.crossesAt hL₁ hL₂ hLne hp₁ hp₂)

/-- Being a crossing pseudoline arrangement is invariant under ambient homeomorphisms. -/
@[simp]
theorem isCrossingPseudolineArrangement_image_iff (h : X ≃ₜ Y) {𝒜 : Set (Set X)} :
    TopologicalSpace.IsCrossingPseudolineArrangement ((Set.image ⇑h) '' 𝒜) ↔
      TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 := by
  refine ⟨fun himg ↦ ?_, h.isCrossingPseudolineArrangement_image⟩
  have hinv : (Set.image ⇑h.symm) '' ((Set.image ⇑h) '' 𝒜) = 𝒜 := by
    have hcomp : ∀ M : Set X, ⇑h.symm '' (⇑h '' M) = M := fun M ↦ by
      ext x
      simp
    ext L
    simp only [mem_image, exists_exists_and_eq_and, hcomp, exists_eq_right]
  exact hinv ▸ h.symm.isCrossingPseudolineArrangement_image himg

end Homeomorph

namespace Projectivization

private lemma dotProduct_self_ne_zero {c : Fin 3 → ℝ} (hc : c ≠ 0) : c ⬝ᵥ c ≠ 0 :=
  mt dotProduct_self_eq_zero.mp hc

private noncomputable def crossingLinearEquiv {a b : Fin 3 → ℝ}
    (hc : crossProduct a b ≠ 0) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := by
  let c : Fin 3 → ℝ := crossProduct a b
  let d : ℝ := c ⬝ᵥ c
  have hd : d ≠ 0 := dotProduct_self_ne_zero hc
  let Tlin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x ⬝ᵥ b, x ⬝ᵥ a, x ⬝ᵥ c]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [smul_dotProduct] }
  let S : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦
    d⁻¹ • (-(z 0) • crossProduct a c - (z 1) • crossProduct c b + (z 2) • c)
  have hTS : Function.RightInverse S Tlin := fun z ↦ by
    have hba : crossProduct a c ⬝ᵥ b = -d := by
      rw [dotProduct_comm, triple_product_permutation b a c,
        triple_product_permutation a c b, ← cross_anticomm a b, dotProduct_neg]
    have haa : crossProduct a c ⬝ᵥ a = 0 := by
      rw [dotProduct_comm, dot_self_cross]
    have hca : crossProduct a c ⬝ᵥ c = 0 := by
      rw [dotProduct_comm, dot_cross_self]
    have hbb : crossProduct c b ⬝ᵥ b = 0 := by
      rw [dotProduct_comm, dot_cross_self]
    have hab : crossProduct c b ⬝ᵥ a = -d := by
      rw [dotProduct_comm, triple_product_permutation a c b,
        ← cross_anticomm a b, dotProduct_neg]
    have hcb : crossProduct c b ⬝ᵥ c = 0 := by
      rw [dotProduct_comm, dot_self_cross]
    have hbc : c ⬝ᵥ b = 0 := by
      rw [dotProduct_comm, dot_cross_self]
    have hac : c ⬝ᵥ a = 0 := by
      rw [dotProduct_comm, dot_self_cross]
    ext i
    fin_cases i
    · change S z ⬝ᵥ b = z 0
      rw [smul_dotProduct, add_dotProduct, sub_dotProduct, neg_smul, neg_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, hba, hbb, hbc]
      simp only [smul_eq_mul, mul_zero, sub_zero, add_zero]
      field_simp [hd]
    · change S z ⬝ᵥ a = z 1
      rw [smul_dotProduct, add_dotProduct, sub_dotProduct, neg_smul, neg_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, haa, hab, hac]
      simp only [smul_eq_mul, mul_zero, neg_zero, zero_sub, add_zero]
      field_simp [hd]
    · change S z ⬝ᵥ c = z 2
      rw [smul_dotProduct, add_dotProduct, sub_dotProduct, neg_smul, neg_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, hca, hcb]
      simp only [smul_eq_mul, mul_zero, neg_zero, sub_zero, zero_add]
      change d⁻¹ * (z 2 * d) = z 2
      field_simp [hd]
  have hbij : Function.Bijective Tlin :=
    ⟨LinearMap.injective_iff_surjective.mpr hTS.surjective, hTS.surjective⟩
  exact (LinearEquiv.ofBijective Tlin hbij).toContinuousLinearEquiv

private lemma crossingLinearEquiv_apply {a b : Fin 3 → ℝ} (hc : crossProduct a b ≠ 0)
    (x : Fin 3 → ℝ) :
    crossingLinearEquiv hc x = ![x ⬝ᵥ b, x ⬝ᵥ a, x ⬝ᵥ crossProduct a b] :=
  rfl

/-- Distinct orthogonal projective lines `orthogonalLine v` and `orthogonalLine w` in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ cross transversely at their unique intersection point
`Projectivization.cross v w`. -/
theorem crossesAt_orthogonalLine {v w : ℙ ℝ (Fin 3 → ℝ)} (hvw : v ≠ w) :
    TopologicalSpace.CrossesAt (orthogonalLine v) (orthogonalLine w) (cross v w) := by
  induction v using ind with | h a ha =>
  induction w using ind with | h b hb =>
  have hc : crossProduct a b ≠ 0 :=
    mt (mk_eq_mk_iff_crossProduct_eq_zero ha hb).mpr hvw
  let T := crossingLinearEquiv hc
  let hT : ℙ ℝ (Fin 3 → ℝ) ≃ₜ ℙ ℝ (Fin 3 → ℝ) := mapHomeomorph T
  let e : OpenPartialHomeomorph (ℙ ℝ (Fin 3 → ℝ)) (Fin 2 → ℝ) :=
    affineOpenPartialHomeomorph (K := ℝ) (2 : Fin 3)
  let U : Set (ℙ ℝ (Fin 3 → ℝ)) := hT ⁻¹' affineOpen (K := ℝ) (2 : Fin 3)
  have hU : IsOpen U := (isOpen_affineOpen (K := ℝ) (2 : Fin 3)).preimage hT.continuous
  have hp_mem_aff : hT (cross (mk ℝ a ha) (mk ℝ b hb)) ∈ affineOpen (K := ℝ) (2 : Fin 3) := by
    rw [cross_mk_of_ne ha hb hvw]
    change mapHomeomorph T (mk ℝ (crossProduct a b) hc) ∈ affineOpen (K := ℝ) (2 : Fin 3)
    rw [mapHomeomorph_mk, mk_mem_affineOpen_iff]
    change (T (crossProduct a b)) 2 ≠ 0
    rw [show T (crossProduct a b) = crossingLinearEquiv hc (crossProduct a b) from rfl,
      crossingLinearEquiv_apply]
    exact dotProduct_self_ne_zero hc
  have hp : cross (mk ℝ a ha) (mk ℝ b hb) ∈ U := hp_mem_aff
  have he_src : e.source = affineOpen (K := ℝ) (2 : Fin 3) := by simp [e]
  have hinv_mem : ∀ z : Fin 2 → ℝ, hT.symm (e.symm z) ∈ U := fun z ↦ by
    change hT (hT.symm (e.symm z)) ∈ affineOpen (K := ℝ) (2 : Fin 3)
    rw [hT.apply_symm_apply, ← he_src]
    exact e.map_target (by simp [e])
  let φ : ↥U ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun q ↦ e (hT q.val)
      invFun := fun z ↦ ⟨hT.symm (e.symm z), hinv_mem z⟩
      left_inv := fun q ↦ Subtype.ext (by
        dsimp only
        rw [e.left_inv (he_src ▸ q.property), hT.symm_apply_apply])
      right_inv := fun z ↦ by
        dsimp only
        rw [hT.apply_symm_apply, e.right_inv (by simp [e])]
      continuous_toFun := e.continuousOn.comp_continuous (hT.continuous.comp continuous_subtypeVal)
        (fun q ↦ he_src ▸ q.property)
      continuous_invFun := (hT.symm.continuous.comp
        (e.continuousOn_invFun.comp_continuous continuous_id
          (fun z ↦ by simp [e]))).subtype_mk hinv_mem }
  have hφ_apply : ∀ q : ↥U, φ q = affineChart (K := ℝ) (2 : Fin 3) (hT q.val) := fun q ↦ by
    simp [φ, e]
  have hsucc0 : ((2 : Fin 3).succAbove 0 : Fin 3) = 0 := rfl
  have hsucc1 : ((2 : Fin 3).succAbove 1 : Fin 3) = 1 := rfl
  have hcoord : ∀ (q : ↥U) (j : Fin 2) (u : Fin 3 → ℝ) (hu : u ≠ 0),
      (∀ x : Fin 3 → ℝ, T x ((2 : Fin 3).succAbove j) = x ⬝ᵥ u) →
      (q.val ∈ orthogonalLine (mk ℝ u hu) ↔ (φ q) j = 0) := by
    intro q j u hu hTu
    let x := q.val.rep
    have hx : x ≠ 0 := q.val.rep_ne_zero
    have hq_eq : q.val = mk ℝ x hx := q.val.mk_rep.symm
    have hq_aff : hT (mk ℝ x hx) ∈ affineOpen (K := ℝ) (2 : Fin 3) := hq_eq ▸ q.property
    rw [show hT (mk ℝ x hx) = mapHomeomorph T (mk ℝ x hx) from rfl, mapHomeomorph_mk,
      mk_mem_affineOpen_iff] at hq_aff
    have hx_c : T x 2 ≠ 0 := hq_aff
    rw [hφ_apply, hq_eq, show hT (mk ℝ x hx) = mapHomeomorph T (mk ℝ x hx) from rfl,
      mapHomeomorph_mk, affineChart_mk, mem_orthogonalLine_iff, orthogonal_mk]
    dsimp only
    simp only [hTu x, div_eq_zero_iff, hx_c, or_false]
  refine ⟨U, hU, hp, φ, ?_, ?_, ?_⟩
  · rw [hφ_apply]
    change affineChart (K := ℝ) (2 : Fin 3) (mapHomeomorph T (cross (mk ℝ a ha) (mk ℝ b hb))) = 0
    rw [cross_mk_of_ne ha hb hvw, mapHomeomorph_mk, affineChart_mk]
    ext j
    fin_cases j <;> simp [hsucc0, hsucc1, T, crossingLinearEquiv_apply, dotProduct_comm]
  · exact fun q ↦ hcoord q 1 a ha fun x ↦ by
      simp [T, crossingLinearEquiv_apply, hsucc1]
  · exact fun q ↦ hcoord q 0 b hb fun x ↦ by
      simp [T, crossingLinearEquiv_apply, hsucc0]

/-- Every family of orthogonal projective lines in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a
crossing pseudoline arrangement. -/
theorem isCrossingPseudolineArrangement_image_orthogonalLine (S : Set (ℙ ℝ (Fin 3 → ℝ))) :
    TopologicalSpace.IsCrossingPseudolineArrangement (orthogonalLine '' S) := by
  refine ⟨⟨Homeomorph.refl _⟩, isTopologicalLineArrangement_image_orthogonalLine S, ?_⟩
  rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ hne p hpv hpw
  have hvw : v ≠ w := fun h ↦ hne (congrArg orthogonalLine h)
  obtain ⟨q, -, huniq⟩ := existsUnique_mem_orthogonalLine_inter hvw
  have hpc : p = cross v w :=
    (huniq p ⟨hpv, hpw⟩).trans
      (huniq (cross v w) ⟨mem_orthogonalLine_iff.mpr (cross_orthogonal_left hvw),
        mem_orthogonalLine_iff.mpr (cross_orthogonal_right hvw)⟩).symm
  exact hpc ▸ crossesAt_orthogonalLine hvw

end Projectivization

namespace TopologicalSpace

open TauCeti.RealProjectiveSpace

/-- Every family of great-circle projective lines in $\mathbb{RP}^2$ is a crossing pseudoline
arrangement. -/
theorem isCrossingPseudolineArrangement_image_greatCircleLine (S : Set (ℙ ℝ (Fin 3 → ℝ))) :
    IsCrossingPseudolineArrangement (greatCircleLine '' S) := by
  have himg : greatCircleLine '' S =
      (Set.image ⇑(homeomorphProjectivization 2).symm) ''
        (Projectivization.orthogonalLine '' S) := by
    ext L
    simp only [mem_image, exists_exists_and_eq_and, Homeomorph.image_symm, greatCircleLine_def]
  rw [himg, (homeomorphProjectivization 2).symm.isCrossingPseudolineArrangement_image_iff]
  exact Projectivization.isCrossingPseudolineArrangement_image_orthogonalLine S

end TopologicalSpace

