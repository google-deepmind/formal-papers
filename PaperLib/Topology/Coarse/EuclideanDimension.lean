module

public import PaperLib.Topology.Coarse.AssouadNagataDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Coarse.Invariance
import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Exact Coarse and Assouad--Nagata Dimensions of Euclidean Spaces and Integer Lattices

This module establishes the exact evaluations
`asdim X = asdim_AN X = dim_AN X = d` for all `d : ℕ` across the standard Euclidean spaces,
nonnegative orthants, and integer lattices equipped with either the `ℓ^∞` metric (`Fin d → ℝ`,
`Fin d → ℤ`, `{x : Fin d → ℝ | ∀ i, 0 ≤ x i}`, `{z : Fin d → ℤ | ∀ i, 0 ≤ z i}`) or the
Euclidean `ℓ^2` metric (`EuclideanSpace ℝ (Fin d)`).

The upper bound `HasAssouadNagataDimLE d (Fin d → ℝ)` is proved uniformly for all `d : ℕ` via
the `(d + 1)`-color face-coloring pigeonhole argument on coordinate distances to `ℤ`. The matching
lower bound `¬ HasAsymptoticDimLE k {x : Fin d → ℝ | ∀ i, 0 ≤ x i}` for `k < d` is proved by
rescaling a bounded `1`-multiplicity cover onto the compact unit cube `[0, 1]^d` and applying
Lebesgue's brick covering theorem (`not_hasCoveringDimLT_unitCube_pi`). Exact values for
`EuclideanSpace ℝ (Fin d)`, `Fin d → ℤ`, and `{z : Fin d → ℤ | ∀ i, 0 ≤ z i}` follow by
bi-Lipschitz equivalence (`WithLp.equiv 2 (Fin d → ℝ)`) and `1`-coarsely dense isometric
embeddings.

## Main declarations

- `Metric.hasAssouadNagataDimLE_pi_real`, `Metric.not_hasAsymptoticDimLE_nonnegOrthant`,
  `Metric.not_hasAsymptoticDimLE_pi_real`.
- `Metric.asymptoticDim_pi_real`, `Metric.asymptoticAssouadNagataDim_pi_real`,
  `Metric.assouadNagataDim_pi_real`.
- `Metric.biLipschitzWith_withLp_equiv_pi`, `Metric.asymptoticDim_euclideanSpace`,
  `Metric.asymptoticAssouadNagataDim_euclideanSpace`, `Metric.assouadNagataDim_euclideanSpace`.
- `Metric.asymptoticDim_pi_int`, `Metric.asymptoticAssouadNagataDim_pi_int`,
  `Metric.assouadNagataDim_pi_int`.
- `Metric.asymptoticDim_nonnegOrthant`, `Metric.asymptoticAssouadNagataDim_nonnegOrthant`,
  `Metric.assouadNagataDim_nonnegOrthant`.
- `Metric.asymptoticDim_nonnegPiInt`, `Metric.asymptoticAssouadNagataDim_nonnegPiInt`,
  `Metric.assouadNagataDim_nonnegPiInt`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Metric

/-! ### Face-Coloring Upper Bound on `Fin d → ℝ` -/

private noncomputable def brickDelta (d : ℕ) : ℝ :=
  1 / (2 * (d + 1 : ℝ))

private lemma brickDelta_pos (d : ℕ) : 0 < brickDelta d := by
  unfold brickDelta; positivity

private lemma two_mul_succ_mul_brickDelta (d : ℕ) :
    2 * (d + 1 : ℝ) * brickDelta d = 1 := by
  unfold brickDelta
  field_simp

private noncomputable def brickInterval (d : ℕ) (c : Fin (d + 1)) (p : ℤ × Bool) : Set ℝ :=
  if p.2 then
    Set.Icc ((p.1 : ℝ) - (c.val : ℝ) * brickDelta d) ((p.1 : ℝ) + (c.val : ℝ) * brickDelta d)
  else
    Set.Icc ((p.1 : ℝ) + ((c.val : ℝ) + 1) * brickDelta d)
      ((p.1 : ℝ) + 1 - ((c.val : ℝ) + 1) * brickDelta d)

private lemma abs_sub_le_one_of_mem_brickInterval {d : ℕ} {c : Fin (d + 1)} {p : ℤ × Bool}
    {x y : ℝ} (hx : x ∈ brickInterval d c p) (hy : y ∈ brickInterval d c p) : |x - y| ≤ 1 := by
  have hδ : 0 < brickDelta d := brickDelta_pos d
  have hcd : ((c.val : ℝ) + 1) ≤ (d + 1 : ℝ) := by exact_mod_cast c.isLt
  have htop : 2 * ((c.val : ℝ) + 1) * brickDelta d ≤ 1 := by
    calc 2 * ((c.val : ℝ) + 1) * brickDelta d
        ≤ 2 * (d + 1 : ℝ) * brickDelta d := by nlinarith
      _ = 1 := two_mul_succ_mul_brickDelta d
  cases hb : p.2 <;> simp only [brickInterval, hb, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx hy
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

private lemma brickDelta_le_abs_sub_of_ne_aux {d : ℕ} {c : Fin (d + 1)} {k₁ k₂ : ℤ} {x y : ℝ}
    (hx : x ∈ brickInterval d c (k₁, true)) (hy : y ∈ brickInterval d c (k₂, false)) :
    brickDelta d ≤ |x - y| := by
  simp only [brickInterval, ↓reduceIte, Bool.false_eq_true, mem_Icc] at hx hy
  rcases le_or_gt k₁ k₂ with hle | hgt
  · have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
    exact (show brickDelta d ≤ y - x by linarith).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    exact (show brickDelta d ≤ x - y by linarith).trans (le_abs_self _)

private lemma brickDelta_le_abs_sub_of_ne {d : ℕ} {c : Fin (d + 1)} {p₁ p₂ : ℤ × Bool}
    (hne : p₁ ≠ p₂) {x y : ℝ} (hx : x ∈ brickInterval d c p₁)
    (hy : y ∈ brickInterval d c p₂) : brickDelta d ≤ |x - y| := by
  have hδ : 0 < brickDelta d := brickDelta_pos d
  have hcd : ((c.val : ℝ) + 1) ≤ (d + 1 : ℝ) := by exact_mod_cast c.isLt
  have htop : 2 * ((c.val : ℝ) + 1) * brickDelta d ≤ 1 := by
    calc 2 * ((c.val : ℝ) + 1) * brickDelta d
        ≤ 2 * (d + 1 : ℝ) * brickDelta d := by nlinarith
      _ = 1 := two_mul_succ_mul_brickDelta d
  rcases p₁ with ⟨k₁, b₁⟩; rcases p₂ with ⟨k₂, b₂⟩
  cases b₁ <;> cases b₂
  · have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    simp only [brickInterval, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx hy
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk' : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      exact (show brickDelta d ≤ y - x by nlinarith).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hk' : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      exact (show brickDelta d ≤ x - y by nlinarith).trans (le_abs_self _)
  · rw [abs_sub_comm]; exact brickDelta_le_abs_sub_of_ne_aux hy hx
  · exact brickDelta_le_abs_sub_of_ne_aux hx hy
  · have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    simp only [brickInterval, ↓reduceIte, mem_Icc] at hx hy
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk' : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      exact (show brickDelta d ≤ y - x by nlinarith).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hk' : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      exact (show brickDelta d ≤ x - y by nlinarith).trans (le_abs_self _)

private noncomputable def coordDistInt (t : ℝ) : ℝ :=
  min (t - (⌊t⌋ : ℝ)) ((⌊t⌋ : ℝ) + 1 - t)

private lemma exists_mem_brickInterval_of_notMem_Ioo {d : ℕ} {c : Fin (d + 1)} {t : ℝ}
    (ht : coordDistInt t ∉ Set.Ioo ((c.val : ℝ) * brickDelta d)
      (((c.val : ℝ) + 1) * brickDelta d)) :
    ∃ p : ℤ × Bool, t ∈ brickInterval d c p := by
  have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have hδ : 0 ≤ (c.val : ℝ) * brickDelta d := mul_nonneg (Nat.cast_nonneg _) (brickDelta_pos d).le
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with hle | hge
  · rcases min_le_iff.mp hle with h1 | h2
    · refine ⟨(⌊t⌋, true), ?_⟩
      simp only [brickInterval, ↓reduceIte, mem_Icc]
      constructor <;> linarith
    · refine ⟨(⌊t⌋ + 1, true), ?_⟩
      simp only [brickInterval, ↓reduceIte, mem_Icc, Int.cast_add, Int.cast_one]
      constructor <;> linarith
  · rcases le_min_iff.mp hge with ⟨h1, h2⟩
    refine ⟨(⌊t⌋, false), ?_⟩
    simp only [brickInterval, Bool.false_eq_true, ↓reduceIte, mem_Icc]
    constructor <;> linarith

private lemma exists_color_avoiding_Ioo (d : ℕ) (x : Fin d → ℝ) :
    ∃ c : Fin (d + 1), ∀ i : Fin d,
      coordDistInt (x i) ∉ Set.Ioo ((c.val : ℝ) * brickDelta d)
        (((c.val : ℝ) + 1) * brickDelta d) := by
  by_contra h
  push Not at h
  choose f hf using h
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have h1 := hf c₁; have h2 := hf c₂; rw [heq] at h1
    have hδ : 0 < brickDelta d := brickDelta_pos d
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hc : (c₁.val : ℝ) + 1 ≤ (c₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((c₁.val : ℝ) + 1) * brickDelta d ≤ (c₂.val : ℝ) * brickDelta d :=
        mul_le_mul_of_nonneg_right hc hδ.le
      linarith [h1.2, h2.1]
    · have hc : (c₂.val : ℝ) + 1 ≤ (c₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : ((c₂.val : ℝ) + 1) * brickDelta d ≤ (c₁.val : ℝ) * brickDelta d :=
        mul_le_mul_of_nonneg_right hc hδ.le
      linarith [h2.2, h1.1]
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every finite-dimensional `ℓ^∞` Euclidean space `Fin d → ℝ` has Assouad--Nagata dimension at
most `d`, proved uniformly for all `d : ℕ` via `(d + 1)`-color face-coloring bricks. -/
theorem hasAssouadNagataDimLE_pi_real (d : ℕ) : HasAssouadNagataDimLE d (Fin d → ℝ) := by
  refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨4 * (d + 1 : ℝ), by positivity, fun s hs ↦ ?_⟩
  let α : ℝ := 4 * (d + 1 : ℝ) * s
  have hα : 0 < α := by positivity
  have hαδ : α * brickDelta d = 2 * s := by
    dsimp only [α, brickDelta]; field_simp; ring
  let Q : Fin (d + 1) → (Fin d → ℤ × Bool) → Set (Fin d → ℝ) := fun c a ↦
    {x : Fin d → ℝ | ∀ i : Fin d, α⁻¹ * x i ∈ brickInterval d c (a i)}
  refine ⟨fun c ↦ Set.range (Q c),
    fun c ↦ isBoundedCover_range.mpr fun a x hx y hy ↦ ?_,
    fun c ↦ isScaleDisjointFamily_range_of_indexed fun a₁ a₂ hne x hx y hy ↦ ?_,
    fun x ↦ ?_⟩
  · refine (dist_pi_le_iff hα.le).mpr fun i ↦ ?_
    have habs : |α⁻¹ * x i - α⁻¹ * y i| ≤ 1 := abs_sub_le_one_of_mem_brickInterval (hx i) (hy i)
    have heq : dist (x i) (y i) = α * |α⁻¹ * x i - α⁻¹ * y i| := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα),
        ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    nlinarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hsep : brickDelta d ≤ |α⁻¹ * x i - α⁻¹ * y i| :=
      brickDelta_le_abs_sub_of_ne hi (hx i) (hy i)
    have heq : dist (x i) (y i) = α * |α⁻¹ * x i - α⁻¹ * y i| := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα),
        ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    have hmul : 2 * s ≤ dist (x i) (y i) := by
      calc 2 * s = α * brickDelta d := hαδ.symm
        _ ≤ α * |α⁻¹ * x i - α⁻¹ * y i| := mul_le_mul_of_nonneg_left hsep hα.le
        _ = dist (x i) (y i) := heq.symm
    exact (show s < 2 * s by linarith).trans_le (hmul.trans (dist_le_pi_dist x y i))
  · obtain ⟨c, hc⟩ := exists_color_avoiding_Ioo d (fun i ↦ α⁻¹ * x i)
    choose a ha using fun i ↦ exists_mem_brickInterval_of_notMem_Ioo (hc i)
    exact ⟨Q c a, mem_iUnion.mpr ⟨c, a, rfl⟩, ha⟩

/-! ### Lower Bound via Rescaled Lebesgue Covering Dimension -/

/-- The nonnegative orthant `{x : Fin d → ℝ | ∀ i, 0 ≤ x i}` does not satisfy
`CoarseSpace.HasAsymptoticDimLE k` for any `k < d`. -/
theorem not_hasAsymptoticDimLE_nonnegOrthant {k d : ℕ} (hk : k < d) :
    ¬ @CoarseSpace.HasAsymptoticDimLE k {x : Fin d → ℝ | ∀ i, 0 ≤ x i}
      (CoarseSpace.ofPseudoMetricSpace _) := by
  intro h
  set Q := {x : Fin d → ℝ | ∀ i, 0 ≤ x i}
  obtain ⟨M, hM, 𝒰, hCov, hBdd, hMult⟩ :=
    CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity.mp h 1 zero_lt_one
  have hcomp : CompactSpace (Icc (0 : Fin d → ℝ) 1) := isCompact_iff_compactSpace.mp <| by
    rw [show Icc (0 : Fin d → ℝ) 1 = univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 by
      ext x; simp [Icc, Pi.le_def, forall_and]]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine not_hasCoveringDimLT_unitCube_pi d
    (Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mpr fun δ hδ ↦ ?_)
  set lam : ℝ := (M + 3) / δ
  have hlam : 0 < lam := div_pos (by linarith) hδ
  let scale : Icc (0 : Fin d → ℝ) 1 → Q := fun x ↦
    ⟨lam • x.val, fun i ↦ mul_nonneg hlam.le (x.property.1 i)⟩
  have hscale_cont : Continuous scale :=
    (continuous_subtypeVal.const_smul lam).subtype_mk _
  have hscale_dist : ∀ x y : Icc (0 : Fin d → ℝ) 1, dist (scale x) (scale y) = lam * dist x y :=
    fun x y ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_smul₀, Real.norm_eq_abs, abs_of_pos hlam]
  let W : 𝒰 → Set Q := fun U ↦ ⋃ u ∈ (U : Set Q), Metric.ball u 1
  have hW_open : ∀ U : 𝒰, IsOpen (W U) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let V₀ : 𝒰 → Set (Icc (0 : Fin d → ℝ) 1) := fun U ↦ scale ⁻¹' W U
  have hV₀_open : ∀ U : 𝒰, IsOpen (V₀ U) := fun U ↦ (hW_open U).preimage hscale_cont
  have hV₀_cov : (univ : Set (Icc (0 : Fin d → ℝ) 1)) ⊆ ⋃ U : 𝒰, V₀ U := fun x _ ↦ by
    obtain ⟨U, hU, hxu⟩ := hCov (scale x)
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, mem_biUnion hxu (Metric.mem_ball_self zero_lt_one)⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover V₀ hV₀_open hV₀_cov
  let e := t.equivFin
  let V : Fin t.card → Set (Icc (0 : Fin d → ℝ) 1) := fun i ↦ V₀ (e.symm i).val
  refine ⟨t.card, V, fun i ↦ hV₀_open (e.symm i).val,
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    exact mem_iUnion.mpr ⟨e ⟨U, hUt⟩, by simpa [V] using hxU⟩
  · let g : Fin t.card → Set Q := fun i ↦ ((e.symm i).val : Set Q)
    have hg_inj : Function.Injective g :=
      Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
    have hsub : g '' {i : Fin t.card | x ∈ V i} ⊆
        {U ∈ 𝒰 | (Metric.closedBall (scale x) 1 ∩ U).Nonempty} := by
      rintro _ ⟨i, hi, rfl⟩
      rcases mem_iUnion₂.mp hi with ⟨u, huU, hxu⟩
      refine ⟨(e.symm i).val.property, u, ?_, huU⟩
      rw [Metric.mem_closedBall, dist_comm]; exact (Metric.mem_ball.mp hxu).le
    have henc : ({i : Fin t.card | x ∈ V i} : Set (Fin t.card)).encard ≤ (k + 1 : ℕ) := by
      calc ({i : Fin t.card | x ∈ V i} : Set (Fin t.card)).encard
          = (g '' {i : Fin t.card | x ∈ V i}).encard := (hg_inj.injOn.encard_image).symm
        _ ≤ {U ∈ 𝒰 | (Metric.closedBall (scale x) 1 ∩ U).Nonempty}.encard := Set.encard_mono hsub
        _ ≤ (k + 1 : ℕ) := hMult (scale x)
    exact ((Set.encard_le_coe_iff_finite_ncard_le.mp henc).2).trans (Nat.succ_le_of_lt hk)
  · rcases mem_iUnion₂.mp hx with ⟨u, huU, hxu⟩
    rcases mem_iUnion₂.mp hy with ⟨v, hvU, hyv⟩
    have huv : dist u v ≤ M := hBdd _ (e.symm i).val.property u huU v hvU
    have hlt : lam * dist x y < lam * δ := by
      have hlamδ : lam * δ = M + 3 := div_mul_cancel₀ (M + 3) hδ.ne'
      have hx' : dist (scale x) u < 1 := Metric.mem_ball.mp hxu
      have hy' : dist v (scale y) < 1 := by rw [dist_comm]; exact Metric.mem_ball.mp hyv
      linarith [hscale_dist x y, dist_triangle (scale x) u (scale y), dist_triangle u v (scale y)]
    exact lt_of_mul_lt_mul_left hlt hlam.le

/-- `Fin d → ℝ` does not satisfy `CoarseSpace.HasAsymptoticDimLE k` for any `k < d`. -/
theorem not_hasAsymptoticDimLE_pi_real {k d : ℕ} (hk : k < d) :
    ¬ @CoarseSpace.HasAsymptoticDimLE k (Fin d → ℝ) (CoarseSpace.ofPseudoMetricSpace _) := by
  intro h
  refine not_hasAsymptoticDimLE_nonnegOrthant hk ?_
  have hEmb : @CoarseSpace.IsCoarseEmbedding {x : Fin d → ℝ | ∀ i, 0 ≤ x i} (Fin d → ℝ)
      (CoarseSpace.ofPseudoMetricSpace _) (CoarseSpace.ofPseudoMetricSpace _) Subtype.val := by
    rw [← CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq]
    exact @CoarseSpace.isCoarseEmbedding_subtypeVal (Fin d → ℝ)
      (CoarseSpace.ofPseudoMetricSpace _) _
  exact @CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLE _ _
    (CoarseSpace.ofPseudoMetricSpace _) (CoarseSpace.ofPseudoMetricSpace _) _ hEmb k h

/-! ### Exact Dimension Evaluations -/

private lemma natCast_le_asymptoticDim_of_not_le {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    (h : ∀ k < d, ¬ @CoarseSpace.HasAsymptoticDimLE k X (CoarseSpace.ofPseudoMetricSpace X)) :
    (d : WithTop ℕ) ≤ @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) := by
  cases hd : @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) with
  | top => exact le_top
  | coe k =>
    exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hkd ↦ h k hkd <|
      (@CoarseSpace.asymptoticDim_le_natCast_iff X (CoarseSpace.ofPseudoMetricSpace X) k).mp
        (hd ▸ le_rfl))

private lemma dims_eq_of_bounds {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    (hlo : (d : WithTop ℕ) ≤ @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X))
    (hhi : assouadNagataDim X ≤ (d : WithTop ℕ)) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = d ∧
      asymptoticAssouadNagataDim X = d ∧ assouadNagataDim X = d :=
  ⟨le_antisymm ((asymptoticDim_le_assouadNagataDim X).trans hhi) hlo,
   le_antisymm ((asymptoticAssouadNagataDim_le_assouadNagataDim X).trans hhi)
     (hlo.trans (asymptoticDim_le_asymptoticAssouadNagataDim X)),
   le_antisymm hhi (hlo.trans (asymptoticDim_le_assouadNagataDim X))⟩

private lemma isCoarseEquiv_of_isometry_dense {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {R : ℝ} (hR : 0 ≤ R)
    (hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ R) :
    @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f :=
  CoarseSpace.isCoarseEquiv_ofPseudoMetricSpace_iff_isCoarseEmbedding.mpr
    ⟨CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
      ⟨id, id, monotone_id, monotone_id, Filter.tendsto_id,
        fun x₁ x₂ ↦ by simp [hf.dist_eq]⟩, R, hR, hdense⟩

private lemma isometry_intCast_pi (d : ℕ) :
    Isometry (fun (z : Fin d → ℤ) (i : Fin d) ↦ (z i : ℝ)) :=
  Isometry.of_dist_eq fun z₁ z₂ ↦ le_antisymm
    ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
      simpa only [Int.dist_eq, Real.dist_eq] using dist_le_pi_dist z₁ z₂ i)
    ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
      simpa only [Int.dist_eq, Real.dist_eq] using
        dist_le_pi_dist (fun j ↦ (z₁ j : ℝ)) (fun j ↦ (z₂ j : ℝ)) i)

private lemma isometry_nonnegPiInt_nonnegOrthant (d : ℕ) :
    Isometry (fun z : {z : Fin d → ℤ | ∀ i, 0 ≤ z i} ↦
      (⟨fun i ↦ (z.val i : ℝ), fun i ↦ by dsimp only; exact_mod_cast z.property i⟩ :
        {x : Fin d → ℝ | ∀ i, 0 ≤ x i})) :=
  Isometry.of_dist_eq fun z₁ z₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (isometry_intCast_pi d).dist_eq z₁.val z₂.val

/-- Exact Gromov asymptotic dimension of `Fin d → ℝ`: `asdim (Fin d → ℝ) = d`. -/
@[simp] theorem asymptoticDim_pi_real (d : ℕ) :
    @CoarseSpace.asymptoticDim (Fin d → ℝ) (CoarseSpace.ofPseudoMetricSpace _) = d :=
  (dims_eq_of_bounds (natCast_le_asymptoticDim_of_not_le fun _ hk ↦
      not_hasAsymptoticDimLE_pi_real hk)
    (assouadNagataDim_le_natCast_iff.mpr (hasAssouadNagataDimLE_pi_real d))).1

/-- Exact asymptotic Assouad--Nagata dimension of `Fin d → ℝ`: `asdim_AN (Fin d → ℝ) = d`. -/
@[simp] theorem asymptoticAssouadNagataDim_pi_real (d : ℕ) :
    asymptoticAssouadNagataDim (Fin d → ℝ) = d :=
  (dims_eq_of_bounds (natCast_le_asymptoticDim_of_not_le fun _ hk ↦
      not_hasAsymptoticDimLE_pi_real hk)
    (assouadNagataDim_le_natCast_iff.mpr (hasAssouadNagataDimLE_pi_real d))).2.1

/-- Exact Assouad--Nagata dimension of `Fin d → ℝ`: `dim_AN (Fin d → ℝ) = d`. -/
@[simp] theorem assouadNagataDim_pi_real (d : ℕ) :
    assouadNagataDim (Fin d → ℝ) = d :=
  (dims_eq_of_bounds (natCast_le_asymptoticDim_of_not_le fun _ hk ↦
      not_hasAsymptoticDimLE_pi_real hk)
    (assouadNagataDim_le_natCast_iff.mpr (hasAssouadNagataDimLE_pi_real d))).2.2

/-- The canonical equivalence `WithLp.equiv 2 (Fin d → ℝ) : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ)`
is `(√d, 1)`-bi-Lipschitz for all `d : ℕ`. -/
theorem biLipschitzWith_withLp_equiv_pi (d : ℕ) :
    BiLipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg d⟩ 1 (WithLp.equiv 2 (Fin d → ℝ)) := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ⟨?_, ?_⟩
  · change dist x y ≤ Real.sqrt d * dist x.ofLp y.ofLp
    rw [PiLp.dist_eq_of_L2]
    calc Real.sqrt (∑ i : Fin d, dist (x.ofLp i) (y.ofLp i) ^ 2)
        ≤ Real.sqrt (∑ _i : Fin d, dist x.ofLp y.ofLp ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x.ofLp y.ofLp i) 2)
      _ = Real.sqrt (d * dist x.ofLp y.ofLp ^ 2) := by
          simp [Finset.sum_const]
      _ = Real.sqrt d * dist x.ofLp y.ofLp := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]
  · change dist x.ofLp y.ofLp ≤ (1 : ℝ≥0) * dist x y
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
    rw [dist_eq_norm, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (x - y) i).trans_eq (dist_eq_norm x y).symm

/-- Exact Gromov asymptotic dimension of `EuclideanSpace ℝ (Fin d)`: `asdim ℝ^d = d`. -/
theorem asymptoticDim_euclideanSpace (d : ℕ) :
    @CoarseSpace.asymptoticDim (EuclideanSpace ℝ (Fin d))
      (CoarseSpace.ofPseudoMetricSpace _) = d := by
  have hEqv : @CoarseSpace.IsCoarseEquiv (EuclideanSpace ℝ (Fin d)) (Fin d → ℝ)
      (CoarseSpace.ofPseudoMetricSpace _) (CoarseSpace.ofPseudoMetricSpace _)
      (WithLp.equiv 2 (Fin d → ℝ)) := by
    rw [← CoarseSpace.pi_ofPseudoMetricSpace_eq]
    exact CoarseSpace.isCoarseEquiv_euclideanSpace_pi d
  rw [@CoarseSpace.IsCoarseEquiv.asymptoticDim_eq _ _ (CoarseSpace.ofPseudoMetricSpace _)
    (CoarseSpace.ofPseudoMetricSpace _) _ hEqv]
  exact asymptoticDim_pi_real d

/-- Exact Assouad--Nagata dimension of `EuclideanSpace ℝ (Fin d)`: `dim_AN ℝ^d = d`. -/
@[simp] theorem assouadNagataDim_euclideanSpace (d : ℕ) :
    assouadNagataDim (EuclideanSpace ℝ (Fin d)) = d :=
  ((WithLp.equiv 2 (Fin d → ℝ)).assouadNagataDim_eq_of_biLipschitzWith
    (biLipschitzWith_withLp_equiv_pi d)).trans (assouadNagataDim_pi_real d)

/-- Exact asymptotic Assouad--Nagata dimension of `EuclideanSpace ℝ (Fin d)`:
`asdim_AN ℝ^d = d`. -/
@[simp] theorem asymptoticAssouadNagataDim_euclideanSpace (d : ℕ) :
    asymptoticAssouadNagataDim (EuclideanSpace ℝ (Fin d)) = d :=
  (dims_eq_of_bounds (asymptoticDim_euclideanSpace d).symm.le
    (assouadNagataDim_euclideanSpace d).le).2.1

/-- Exact Gromov asymptotic dimension of the nonnegative orthant `{x : Fin d → ℝ | ∀ i, 0 ≤ x i}`
equals `d`. -/
@[simp] theorem asymptoticDim_nonnegOrthant (d : ℕ) :
    @CoarseSpace.asymptoticDim {x : Fin d → ℝ | ∀ i, 0 ≤ x i}
      (CoarseSpace.ofPseudoMetricSpace _) = d :=
  (dims_eq_of_bounds (natCast_le_asymptoticDim_of_not_le fun _ hk ↦
      not_hasAsymptoticDimLE_nonnegOrthant hk)
    ((assouadNagataDim_subtype_le _).trans_eq (assouadNagataDim_pi_real d))).1

/-- Exact asymptotic Assouad--Nagata dimension of `{x : Fin d → ℝ | ∀ i, 0 ≤ x i}` equals `d`. -/
@[simp] theorem asymptoticAssouadNagataDim_nonnegOrthant (d : ℕ) :
    asymptoticAssouadNagataDim {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = d :=
  (dims_eq_of_bounds (natCast_le_asymptoticDim_of_not_le fun _ hk ↦
      not_hasAsymptoticDimLE_nonnegOrthant hk)
    ((assouadNagataDim_subtype_le _).trans_eq (assouadNagataDim_pi_real d))).2.1

/-- Exact Assouad--Nagata dimension of `{x : Fin d → ℝ | ∀ i, 0 ≤ x i}` equals `d`. -/
@[simp] theorem assouadNagataDim_nonnegOrthant (d : ℕ) :
    assouadNagataDim {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = d :=
  (dims_eq_of_bounds (natCast_le_asymptoticDim_of_not_le fun _ hk ↦
      not_hasAsymptoticDimLE_nonnegOrthant hk)
    ((assouadNagataDim_subtype_le _).trans_eq (assouadNagataDim_pi_real d))).2.2

/-- Exact Gromov asymptotic dimension of the integer lattice `Fin d → ℤ`:
`asdim (Fin d → ℤ) = d`. -/
@[simp] theorem asymptoticDim_pi_int (d : ℕ) :
    @CoarseSpace.asymptoticDim (Fin d → ℤ) (CoarseSpace.ofPseudoMetricSpace _) = d := by
  have hEqv := isCoarseEquiv_of_isometry_dense (isometry_intCast_pi d) zero_le_one fun y ↦
    ⟨fun i ↦ ⌊y i⌋, (dist_pi_le_iff zero_le_one).mpr fun i ↦ by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]⟩
  rw [@CoarseSpace.IsCoarseEquiv.asymptoticDim_eq _ _ (CoarseSpace.ofPseudoMetricSpace _)
    (CoarseSpace.ofPseudoMetricSpace _) _ hEqv]
  exact asymptoticDim_pi_real d

/-- Exact asymptotic Assouad--Nagata dimension of `Fin d → ℤ`: `asdim_AN (Fin d → ℤ) = d`. -/
@[simp] theorem asymptoticAssouadNagataDim_pi_int (d : ℕ) :
    asymptoticAssouadNagataDim (Fin d → ℤ) = d :=
  (dims_eq_of_bounds (asymptoticDim_pi_int d).symm.le
    ((isometry_intCast_pi d).assouadNagataDim_le.trans_eq (assouadNagataDim_pi_real d))).2.1

/-- Exact Assouad--Nagata dimension of `Fin d → ℤ`: `dim_AN (Fin d → ℤ) = d`. -/
@[simp] theorem assouadNagataDim_pi_int (d : ℕ) :
    assouadNagataDim (Fin d → ℤ) = d :=
  (dims_eq_of_bounds (asymptoticDim_pi_int d).symm.le
    ((isometry_intCast_pi d).assouadNagataDim_le.trans_eq (assouadNagataDim_pi_real d))).2.2

/-- Exact Gromov asymptotic dimension of the nonnegative integer lattice
`{z : Fin d → ℤ | ∀ i, 0 ≤ z i}` equals `d`. -/
@[simp] theorem asymptoticDim_nonnegPiInt (d : ℕ) :
    @CoarseSpace.asymptoticDim {z : Fin d → ℤ | ∀ i, 0 ≤ z i}
      (CoarseSpace.ofPseudoMetricSpace _) = d := by
  have hEqv := isCoarseEquiv_of_isometry_dense (isometry_nonnegPiInt_nonnegOrthant d) zero_le_one
    fun y ↦ ⟨⟨fun i ↦ ⌊y.val i⌋, fun i ↦ Int.floor_nonneg.mpr (y.property i)⟩, by
      rw [Subtype.dist_eq]
      refine (dist_pi_le_iff zero_le_one).mpr fun i ↦ ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [Int.floor_le (y.val i), Int.lt_floor_add_one (y.val i)]⟩
  rw [@CoarseSpace.IsCoarseEquiv.asymptoticDim_eq _ _ (CoarseSpace.ofPseudoMetricSpace _)
    (CoarseSpace.ofPseudoMetricSpace _) _ hEqv]
  exact asymptoticDim_nonnegOrthant d

/-- Exact asymptotic Assouad--Nagata dimension of `{z : Fin d → ℤ | ∀ i, 0 ≤ z i}` equals `d`. -/
@[simp] theorem asymptoticAssouadNagataDim_nonnegPiInt (d : ℕ) :
    asymptoticAssouadNagataDim {z : Fin d → ℤ | ∀ i, 0 ≤ z i} = d :=
  (dims_eq_of_bounds (asymptoticDim_nonnegPiInt d).symm.le
    ((isometry_nonnegPiInt_nonnegOrthant d).assouadNagataDim_le.trans_eq
      (assouadNagataDim_nonnegOrthant d))).2.1

/-- Exact Assouad--Nagata dimension of `{z : Fin d → ℤ | ∀ i, 0 ≤ z i}` equals `d`. -/
@[simp] theorem assouadNagataDim_nonnegPiInt (d : ℕ) :
    assouadNagataDim {z : Fin d → ℤ | ∀ i, 0 ≤ z i} = d :=
  (dims_eq_of_bounds (asymptoticDim_nonnegPiInt d).symm.le
    ((isometry_nonnegPiInt_nonnegOrthant d).assouadNagataDim_le.trans_eq
      (assouadNagataDim_nonnegOrthant d))).2.2

end Metric
