/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Geometry.Convex.ConstantWidth.Basic

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Pál's Constant-Width Completion Theorem and Minkowski Circumradius Interpolation

This module develops Minkowski convex-combination preservation of constant width, `1`-Lipschitz
Hausdorff continuity and intermediate-value interpolation of the minimal circumradius, Pál's
constant-width completion theorem in finite-dimensional nontrivial real inner product spaces, and
sharp Euclidean constant-width realizations attaining the full circumradius range
`[w / 2, √(n / (2 * (n + 1))) * w]` in `EuclideanSpace ℝ (Fin n)`, all proved unconditionally under
standard Lean axioms:

- **Minkowski preservation and circumradius interpolation**: nonnegative scalar dilation, Minkowski
  addition, and convex combinations preserve constant width; the minimal circumradius
  `Metric.circumradius A (Metric.circumcenter ...)` is `1`-Lipschitz under bilateral distance
  bounds and Hausdorff distance, yielding intermediate-value circumradius interpolation among bodies
  of constant width `w`.
- **Pál's constant-width completion theorem**: every convex body `K` of diameter at most `w ≥ 0`
  in a finite-dimensional nontrivial real inner product space embeds into a convex body `L ≥ K` of
  constant width `w`, proved via Zorn's lemma on diameter-bounded convex supersets, ball-maximality,
  parallelogram-law strict convexity, continuity of the unique support-point map, minimum-width
  chord orthogonality, Hahn–Banach separation on `(ℝ ∙ u₀)ᗮ`, and a quadratic averaging
  contradiction.
- **Sharp Euclidean circumradius realizations**: embedding a scaled regular `n`-simplex into a
  constant-width-`w` body in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`, `w ≥ 0`) attaining Jung's
  circumradius `√(n / (2 * (n + 1))) * w`, and realizing every circumradius in
  `[w / 2, √(n / (2 * (n + 1))) * w]` by Minkowski interpolation from a closed ball.

## Main results

- `PaperLib.Metric.abs_circumradius_circumcenter_sub_le`,
  `PaperLib.ConvexBody.abs_circumradius_circumcenter_sub_le`,
  `PaperLib.ConvexBody.continuous_circumradius`,
  `PaperLib.ConvexBody.continuous_circumradius_convex_combo`: `1`-Lipschitz continuity of the
  minimal circumradius under bilateral distance bounds and the Hausdorff metric.
- `PaperLib.ConvexBody.HasConstantWidth.smul_of_nonneg`,
  `PaperLib.ConvexBody.HasConstantWidth.add`,
  `PaperLib.ConvexBody.HasConstantWidth.convex_combo`,
  `PaperLib.ConvexBody.HasConstantWidth.exists_circumradius_eq_of_mem_Icc`: Minkowski stability of
  constant width and intermediate-value interpolation of constant-width circumradii.
- `PaperLib.ConvexBody.exists_hasConstantWidth_superset_of_diam_le`: Pál's constant-width
  completion theorem in finite-dimensional nontrivial real inner product spaces.
- `PaperLib.ConvexBody.exists_hasConstantWidth_circumradius_eq_jung`,
  `PaperLib.ConvexBody.exists_hasConstantWidth_circumradius_eq_of_mem_Icc`: sharp Jung-equality
  constant-width completion and full circumradius range realization in `EuclideanSpace ℝ (Fin n)`.

## References

- H. Martini, L. Montejano, and D. Oliveros, *Bodies of Constant Width*, Birkhäuser, 2019.
  DOI: `10.1007/978-3-030-03868-7`.
- P. M. Gruber, *Convex and Discrete Geometry*, Springer, 2007.
  DOI: `10.1007/978-3-540-71133-9`.
- G. D. Chakerian and H. Groemer, *Convex Bodies of Constant Width*, in *Convexity and Its
  Applications*, Birkhäuser, 1983. DOI: `10.1007/978-3-0348-5858-8_3`.
- R. Howard, *Convex bodies of constant width and constant brightness*, Advances in Mathematics
  (2006). DOI: `10.1016/j.aim.2005.05.015`.
* Yunjiang Jiang, *A 0.41275 lower bound for the three-dimensional Blaschke-Lebesgue problem*,
  arXiv:2610.13964 (2026) (source licensed under CC BY 4.0).

## Tags

convex body, constant width, Pál completion theorem, circumradius, Minkowski sum, Jung theorem
-/

public section

open Filter Set
open scoped Pointwise RealInnerProductSpace Topology

namespace PaperLib

/-! ### Minimal Circumradius Continuity under Bilateral Distance Bounds -/

namespace Metric

open _root_.Metric

/-- For two nonempty bounded subsets `A, B` of a complete `CAT(0)` metric space `X`, if every
point of `A` lies within `ε` of some point of `B` and vice versa, then the minimal circumradii of
`A` and `B` differ by at most `ε`. -/
theorem abs_circumradius_circumcenter_sub_le {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] [CompleteSpace X] {A B : Set X} (hA : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hB : B.Nonempty) (hBbdd : Bornology.IsBounded B) {ε : ℝ}
    (hAB : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ε) (hBA : ∀ b ∈ B, ∃ a ∈ A, dist b a ≤ ε) :
    |circumradius A (circumcenter hA hAbdd) - circumradius B (circumcenter hB hBbdd)| ≤ ε := by
  have hdir : ∀ {S T : Set X} (hS : S.Nonempty) (hSbdd : Bornology.IsBounded S)
      (hT : T.Nonempty) (hTbdd : Bornology.IsBounded T),
      (∀ s ∈ S, ∃ t ∈ T, dist s t ≤ ε) →
      circumradius S (circumcenter hS hSbdd) ≤ circumradius T (circumcenter hT hTbdd) + ε := by
    intro S T hS hSbdd hT hTbdd hST
    let cS := circumcenter hS hSbdd
    let cT := circumcenter hT hTbdd
    have hcS_min : circumradius S cS ≤ circumradius S cT :=
      (isCircumcenter_iff.mp (isCircumcenter_circumcenter hS hSbdd)) cT
    have hcT_bound : circumradius S cT ≤ circumradius T cT + ε := by
      refine circumradius_le hS fun s hs ↦ ?_
      obtain ⟨t, ht, hst⟩ := hST s hs
      calc dist cT s ≤ dist cT t + dist t s := dist_triangle cT t s
        _ = dist cT t + dist s t := by rw [dist_comm t s]
        _ ≤ circumradius T cT + ε := add_le_add (dist_le_circumradius hTbdd ht cT) hst
    exact hcS_min.trans hcT_bound
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (hdir hA hAbdd hB hBbdd hAB),
    sub_le_iff_le_add'.mpr (hdir hB hBbdd hA hAbdd hBA)⟩

end Metric

/-! ### Minkowski Constant-Width Preservation and Circumradius Interpolation -/

namespace ConvexBody

open _root_.ConvexBody

section MinkowskiOperations

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Nonnegative scalar dilation of a body of constant width `w` has constant width `c * w`. -/
theorem HasConstantWidth.smul_of_nonneg {K : _root_.ConvexBody V} {w c : ℝ}
    (hw : K.HasConstantWidth w) (hc : 0 ≤ c) : (c • K).HasConstantWidth (c * w) := by
  rw [hasConstantWidth_iff]
  intro f hf
  rw [width_smul_of_nonneg hc, (hasConstantWidth_iff.mp hw) f hf]

/-- Minkowski addition of bodies of constant widths `w₁` and `w₂` has constant width
`w₁ + w₂`. -/
theorem HasConstantWidth.add {K L : _root_.ConvexBody V} {w₁ w₂ : ℝ} (hK : K.HasConstantWidth w₁)
    (hL : L.HasConstantWidth w₂) : (K + L).HasConstantWidth (w₁ + w₂) := by
  rw [hasConstantWidth_iff]
  intro f hf
  rw [width_add, (hasConstantWidth_iff.mp hK) f hf, (hasConstantWidth_iff.mp hL) f hf]

/-- Convex combinations `(1 - t) • K + t • L` (`0 ≤ t ≤ 1`) preserve constant width `w`. -/
theorem HasConstantWidth.convex_combo {K L : _root_.ConvexBody V} {w t : ℝ}
    (hK : K.HasConstantWidth w) (hL : L.HasConstantWidth w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • K + t • L).HasConstantWidth w := by
  have hcomb := HasConstantWidth.add
    (HasConstantWidth.smul_of_nonneg hK (sub_nonneg.mpr ht1))
    (HasConstantWidth.smul_of_nonneg hL ht0)
  have hw : (1 - t) * w + t * w = w := by ring
  rwa [hw] at hcomb

end MinkowskiOperations

section CircumradiusContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, the minimal circumradii of two convex bodies `K` and
`L` differ by at most their Hausdorff distance `dist K L`. -/
theorem abs_circumradius_circumcenter_sub_le (K L : _root_.ConvexBody E) :
    |_root_.Metric.circumradius (K : Set E)
          (_root_.Metric.circumcenter K.nonempty K.isCompact.isBounded) -
        _root_.Metric.circumradius (L : Set E)
          (_root_.Metric.circumcenter L.nonempty L.isCompact.isBounded)| ≤
      dist K L := by
  refine Metric.abs_circumradius_circumcenter_sub_le K.nonempty K.isCompact.isBounded
    L.nonempty L.isCompact.isBounded ?_ ?_
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
    refine ⟨y, hy, ?_⟩
    rw [← hxy, ← hausdorffDist_coe]
    exact _root_.Metric.infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty y
    refine ⟨x, hx, ?_⟩
    rw [← hyx, ← hausdorffDist_coe, _root_.Metric.hausdorffDist_comm]
    exact _root_.Metric.infDist_le_hausdorffDist_of_mem hy hausdorffEDist_ne_top

/-- The minimal circumradius functional
`K ↦ Metric.circumradius (K : Set E) (Metric.circumcenter ...)` is continuous on `ConvexBody E`
with respect to the Hausdorff metric. -/
theorem continuous_circumradius :
    Continuous fun K : _root_.ConvexBody E ↦
      _root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isCompact.isBounded) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun K L ↦ ?_).continuous
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    abs_circumradius_circumcenter_sub_le K L

/-- Along the Minkowski interpolation `t ↦ (1 - t) • K + t • L`, the minimal circumradius varies
continuously with `t : ℝ`. -/
theorem continuous_circumradius_convex_combo (K L : _root_.ConvexBody E) :
    Continuous fun t : ℝ ↦
      _root_.Metric.circumradius (((1 - t) • K + t • L : _root_.ConvexBody E) : Set E)
        (_root_.Metric.circumcenter ((1 - t) • K + t • L).nonempty
          ((1 - t) • K + t • L).isCompact.isBounded) := by
  have hpath : Continuous fun t : ℝ ↦ (1 - t) • K + t • L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact continuous_circumradius.comp hpath

omit [CompleteSpace E] in
private lemma zero_smul_convexBody (K : _root_.ConvexBody E) : (0 : ℝ) • K = 0 := by
  ext x
  change x ∈ (0 : ℝ) • (K : Set E) ↔ x = 0
  rw [Set.zero_smul_set K.nonempty]
  rfl

/-- **Intermediate-value interpolation of constant-width circumradii**: if `K` and `L` both have
constant width `w` in a complete real inner product space, then every radius `r` between their
minimal circumradii is realized as the minimal circumradius of a body of constant width `w`. -/
theorem HasConstantWidth.exists_circumradius_eq_of_mem_Icc {K L : _root_.ConvexBody E} {w : ℝ}
    (hK : K.HasConstantWidth w) (hL : L.HasConstantWidth w) {r : ℝ}
    (hr : r ∈ Icc
      (_root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isCompact.isBounded))
      (_root_.Metric.circumradius (L : Set E)
        (_root_.Metric.circumcenter L.nonempty L.isCompact.isBounded))) :
    ∃ M : _root_.ConvexBody E, M.HasConstantWidth w ∧
      _root_.Metric.circumradius (M : Set E)
        (_root_.Metric.circumcenter M.nonempty M.isCompact.isBounded) = r := by
  let R : _root_.ConvexBody E → ℝ := fun M ↦
    _root_.Metric.circumradius (M : Set E)
      (_root_.Metric.circumcenter M.nonempty M.isCompact.isBounded)
  let f : ℝ → ℝ := fun t ↦ R ((1 - t) • K + t • L)
  have hf0 : f 0 = R K := by
    have h0 : (1 - (0 : ℝ)) • K + (0 : ℝ) • L = K := by
      rw [sub_zero, one_smul, zero_smul_convexBody, add_zero]
    simp only [f, h0]
  have hf1 : f 1 = R L := by
    have h1 : (1 - (1 : ℝ)) • K + (1 : ℝ) • L = L := by
      rw [sub_self, one_smul, zero_smul_convexBody, zero_add]
    simp only [f, h1]
  have hcont : ContinuousOn f (Icc 0 1) :=
    (continuous_circumradius_convex_combo K L).continuousOn
  have hmem : r ∈ Icc (f 0) (f 1) := by simpa only [hf0, hf1] using hr
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hcont hmem
  exact ⟨(1 - t) • K + t • L, HasConstantWidth.convex_combo hK hL ht.1 ht.2, hft⟩

end CircumradiusContinuity

/-! ### Pál's Constant-Width Completion Theorem -/

section PalCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_hasConstantWidth_zero_of_diam_le_zero (K : _root_.ConvexBody E)
    (hdiam : _root_.Metric.diam (K : Set E) ≤ 0) :
    ∃ L : _root_.ConvexBody E, K ≤ L ∧ L.HasConstantWidth 0 := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hdiam0 : _root_.Metric.diam (K : Set E) = 0 := le_antisymm hdiam _root_.Metric.diam_nonneg
  have hsing : K = singleton x₀ := by
    ext x
    change x ∈ K ↔ x ∈ singleton x₀
    rw [_root_.ConvexBody.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hx₀⟩
    have hd : dist x x₀ ≤ 0 := hdiam0 ▸ _root_.Metric.dist_le_diam_of_mem K.isBounded hx hx₀
    exact dist_le_zero.mp hd
  have hcw : K.HasConstantWidth 0 := by
    rw [hsing, hasConstantWidth_iff]
    intro f _
    rw [width_def, supportFun_def, supportFun_def, coe_singleton, image_singleton,
      image_singleton, csSup_singleton, csSup_singleton, neg_apply, add_neg_cancel]
  exact ⟨K, le_rfl, hcw⟩

private noncomputable def supportPoint (L : _root_.ConvexBody E) (u : E) : E :=
  (L.exists_mem_inner_eq_innerSupportFun u).choose

private lemma supportPoint_mem (L : _root_.ConvexBody E) (u : E) : supportPoint L u ∈ L :=
  (L.exists_mem_inner_eq_innerSupportFun u).choose_spec.1

private lemma inner_supportPoint_eq (L : _root_.ConvexBody E) (u : E) :
    ⟪supportPoint L u, u⟫ = L.innerSupportFun u :=
  (L.exists_mem_inner_eq_innerSupportFun u).choose_spec.2

private lemma innerSupportFun_add_neg_nonneg (L : _root_.ConvexBody E) (u : E) :
    0 ≤ L.innerSupportFun u + L.innerSupportFun (-u) := by
  obtain ⟨x, hx⟩ := L.nonempty
  have h1 := L.inner_le_innerSupportFun u hx
  have h2 := L.inner_le_innerSupportFun (-u) hx
  rw [inner_neg_right] at h2
  linarith

private lemma continuous_innerSupportFun [CompleteSpace E] (L : _root_.ConvexBody E) :
    Continuous L.innerSupportFun := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (L : Set E)), L.sSup_norm_image_nonneg⟩
      L.innerSupportFun := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, L.innerSupportFun_eq_supportFun_toDual u,
      L.innerSupportFun_eq_supportFun_toDual v]
    have h := L.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E u)
      (InnerProductSpace.toDual ℝ E v)
    rwa [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at h
  exact hlip.continuous

private lemma eq_supportPoint_of_strictConvex {L : _root_.ConvexBody E}
    (hStrict : StrictConvex ℝ (L : Set E)) {u y : E} (hu : u ≠ 0) (hy : y ∈ L)
    (hy_eq : ⟪y, u⟫ = L.innerSupportFun u) : y = supportPoint L u := by
  let x := supportPoint L u
  have hx_mem : x ∈ (L : Set E) := supportPoint_mem L u
  have hx_eq : ⟪x, u⟫ = L.innerSupportFun u := inner_supportPoint_eq L u
  have hx_not_int : x ∉ interior (L : Set E) := fun hx_int ↦ by
    obtain ⟨r, hr_pos, hr_ball⟩ := _root_.Metric.isOpen_iff.mp isOpen_interior x hx_int
    have hpert : x + ((r / 2) / ‖u‖) • u ∈ (L : Set E) := interior_subset <| hr_ball <| by
      rw [_root_.Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
      linarith
    have hle := L.inner_le_innerSupportFun u hpert
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx_eq] at hle
    linarith [show 0 < (r / 2) / ‖u‖ * ‖u‖ ^ 2 from by positivity]
  let uHat : E := ‖u‖⁻¹ • u
  have hx_out : L.IsOuterNormal x uHat := by
    refine isOuterNormal_iff.mpr
      ⟨⟨subset_closure hx_mem, hx_not_int⟩, norm_smul_inv_norm hu, fun z hz ↦ ?_⟩
    rw [real_inner_smul_left, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_pos_iff.mpr hu).le)
    rw [real_inner_comm z u, real_inner_comm x u, hx_eq]
    exact L.inner_le_innerSupportFun u hz
  have hy_inner : ⟪uHat, y⟫ = ⟪uHat, x⟫ := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm y u, real_inner_comm x u,
      hy_eq, hx_eq]
  exact L.eq_of_isOuterNormal_of_strictConvex hStrict hx_out hy hy_inner

private lemma continuousAt_supportPoint {L : _root_.ConvexBody E}
    (hStrict : StrictConvex ℝ (L : Set E)) {u₀ : E} (hu₀ : u₀ ≠ 0) :
    ContinuousAt (supportPoint L) u₀ := by
  rw [_root_.Metric.continuousAt_iff]
  intro ε hε
  by_contra hnot; push Not at hnot
  choose u hu_dist hu_sep using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hu_tend : Tendsto u atTop (𝓝 u₀) := by
    rw [_root_.Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (hu_dist n).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  obtain ⟨y, hy_mem, φ, hφ_mono, hφ_tend⟩ :=
    L.isCompact.tendsto_subseq (fun n ↦ supportPoint_mem L (u n))
  have hy_eq : ⟪y, u₀⟫ = L.innerSupportFun u₀ := by
    refine le_antisymm (L.inner_le_innerSupportFun u₀ hy_mem) (L.innerSupportFun_le_iff.mpr ?_)
    intro z hz
    have h1' : Tendsto (fun k ↦ ⟪z, u (φ k)⟫) atTop (𝓝 ⟪z, u₀⟫) :=
      tendsto_const_nhds.inner (hu_tend.comp hφ_mono.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ ⟪supportPoint L (u (φ k)), u (φ k)⟫) atTop (𝓝 ⟪y, u₀⟫) :=
      hφ_tend.inner (hu_tend.comp hφ_mono.tendsto_atTop)
    refine le_of_tendsto_of_tendsto h1' h2 (Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [inner_supportPoint_eq]; exact L.inner_le_innerSupportFun (u (φ k)) hz
  rw [eq_supportPoint_of_strictConvex hStrict hu₀ hy_mem hy_eq] at hφ_tend
  obtain ⟨k, hk⟩ := _root_.Metric.tendsto_atTop.mp hφ_tend ε hε
  exact (hu_sep (φ k)).not_gt (hk k le_rfl)

private lemma pal_maximal_body [FiniteDimensional ℝ E] (K : _root_.ConvexBody E) {w : ℝ}
    (hw_pos : 0 < w) (hdiam : _root_.Metric.diam (K : Set E) ≤ w) :
    ∃ L : _root_.ConvexBody E, K ≤ L ∧ (∀ x ∈ L, ∀ y ∈ L, dist x y ≤ w) ∧
      ∀ p : E, (∀ y ∈ L, dist p y ≤ w) → p ∈ L := by
  let ℱ : Set (Set E) :=
    {S : Set E | (K : Set E) ⊆ S ∧ Convex ℝ S ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ w}
  have hK_mem : (K : Set E) ∈ ℱ := ⟨Subset.rfl, K.convex, fun x hx y hy ↦
    (_root_.Metric.dist_le_diam_of_mem K.isBounded hx hy).trans hdiam⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
    intro c hcℱ hcc
    rcases c.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
    · exact ⟨K, hK_mem, fun _ h ↦ h.elim⟩
    · refine ⟨⋃₀ c, ⟨(hcℱ hS₀).1.trans (subset_sUnion_of_mem hS₀),
        hcc.directedOn.convex_sUnion fun S hS ↦ (hcℱ hS).2.1, ?_⟩,
        fun s hs ↦ subset_sUnion_of_mem hs⟩
      rintro x ⟨S₁, hS₁, hx⟩ y ⟨S₂, hS₂, hy⟩
      rcases hcc.total hS₁ hS₂ with h12 | h21
      · exact (hcℱ hS₂).2.2 x (h12 hx) y hy
      · exact (hcℱ hS₁).2.2 x hx y (h21 hy)
  obtain ⟨M, hM_max⟩ := zorn_subset ℱ hchain
  have hM_mem : M ∈ ℱ := hM_max.prop
  have hcl_mem : closure M ∈ ℱ := by
    refine ⟨hM_mem.1.trans subset_closure, hM_mem.2.1.closure, fun x hx y hy ↦ ?_⟩
    have hsub1 : ∀ z ∈ M, closure M ⊆ _root_.Metric.closedBall z w := fun z hz ↦ closure_minimal
      (fun a ha ↦ _root_.Metric.mem_closedBall.mpr (hM_mem.2.2 a ha z hz))
      _root_.Metric.isClosed_closedBall
    have hsub2 : M ⊆ _root_.Metric.closedBall x w := fun z hz ↦ by
      rw [_root_.Metric.mem_closedBall, dist_comm]
      exact _root_.Metric.mem_closedBall.mp (hsub1 z hz hx)
    rw [dist_comm]
    exact _root_.Metric.mem_closedBall.mp
      (closure_minimal hsub2 _root_.Metric.isClosed_closedBall hy)
  have hM_eq_cl : closure M = M := subset_antisymm (hM_max.le_of_ge hcl_mem subset_closure)
    subset_closure
  have hM_ne : M.Nonempty := K.nonempty.mono hM_mem.1
  have hM_bdd : Bornology.IsBounded M := by
    obtain ⟨x₀, hx₀⟩ := hM_ne
    exact (_root_.Metric.isBounded_iff_subset_closedBall x₀).mpr ⟨w, fun y hy ↦ by
      rw [_root_.Metric.mem_closedBall, dist_comm]; exact hM_mem.2.2 x₀ hx₀ y hy⟩
  let L : _root_.ConvexBody E := ⟨M, hM_mem.2.1,
    _root_.Metric.isCompact_of_isClosed_isBounded (hM_eq_cl ▸ isClosed_closure) hM_bdd, hM_ne⟩
  refine ⟨L, hM_mem.1, hM_mem.2.2, fun p hp ↦ ?_⟩
  let S' : Set E := convexHull ℝ (insert p (L : Set E))
  have hS'_mem : S' ∈ ℱ := by
    refine ⟨hM_mem.1.trans ((subset_insert p M).trans (subset_convexHull ℝ _)),
      convex_convexHull ℝ _, fun x hx y hy ↦ ?_⟩
    have hball_p : S' ⊆ _root_.Metric.closedBall p w := convexHull_min (by
      rintro z (rfl | hz); exacts [_root_.Metric.mem_closedBall_self hw_pos.le,
        by rw [_root_.Metric.mem_closedBall, dist_comm]; exact hp z hz]) (convex_closedBall p w)
    have hball_L : ∀ z ∈ L, S' ⊆ _root_.Metric.closedBall z w := fun z hz ↦ convexHull_min (by
      rintro a (rfl | ha); exacts [_root_.Metric.mem_closedBall.mpr (hp z hz),
        _root_.Metric.mem_closedBall.mpr (hM_mem.2.2 a ha z hz)]) (convex_closedBall z w)
    have hball_x : S' ⊆ _root_.Metric.closedBall x w := convexHull_min (by
      rintro a (rfl | ha)
      · rw [_root_.Metric.mem_closedBall, dist_comm]
        exact _root_.Metric.mem_closedBall.mp (hball_p hx)
      · rw [_root_.Metric.mem_closedBall, dist_comm]
        exact _root_.Metric.mem_closedBall.mp (hball_L a ha hx))
      (convex_closedBall x w)
    rw [dist_comm]; exact _root_.Metric.mem_closedBall.mp (hball_x hy)
  exact hM_max.le_of_ge hS'_mem ((subset_insert p M).trans (subset_convexHull ℝ _))
    (subset_convexHull ℝ _ (mem_insert p M))

private lemma pal_strictConvex [Nontrivial E] {L : _root_.ConvexBody E} {w : ℝ} (hw_pos : 0 < w)
    (hdiam : ∀ x ∈ L, ∀ y ∈ L, dist x y ≤ w)
    (hball_max : ∀ p : E, (∀ y ∈ L, dist p y ≤ w) → p ∈ L) :
    StrictConvex ℝ (L : Set E) ∧ (interior (L : Set E)).Nonempty := by
  have hmid_int : ∀ x ∈ (L : Set E), ∀ y ∈ (L : Set E), x ≠ y →
      (1 / 2 : ℝ) • (x + y) ∈ interior (L : Set E) := by
    intro x hx y hy hxy
    let m : E := (1 / 2 : ℝ) • (x + y)
    have hdist_sq : ∀ z ∈ (L : Set E), ‖m - z‖ ^ 2 ≤ w ^ 2 - ‖x - y‖ ^ 2 / 4 := fun z hz ↦ by
      have hpar := parallelogram_law_with_norm ℝ (x - z) (y - z)
      have h1 : (x - z) + (y - z) = (2 : ℝ) • (m - z) := by simp only [m]; module
      have h2 : (x - z) - (y - z) = x - y := by abel
      rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow] at hpar
      have hxz : ‖x - z‖ ^ 2 ≤ w ^ 2 := (dist_eq_norm x z).symm ▸ pow_le_pow_left₀ dist_nonneg
        (hdiam x hx z hz) 2
      have hyz : ‖y - z‖ ^ 2 ≤ w ^ 2 := (dist_eq_norm y z).symm ▸ pow_le_pow_left₀ dist_nonneg
        (hdiam y hy z hz) 2
      linarith
    have hrad_nonneg : 0 ≤ w ^ 2 - ‖x - y‖ ^ 2 / 4 := (sq_nonneg ‖m - x‖).trans (hdist_sq x hx)
    let r : ℝ := Real.sqrt (w ^ 2 - ‖x - y‖ ^ 2 / 4)
    have hxy_pos : 0 < ‖x - y‖ ^ 2 / 4 :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))) (by norm_num)
    have hδ_pos : 0 < w - r := sub_pos.mpr ((Real.sqrt_lt' hw_pos).mpr (by linarith))
    have hsub : _root_.Metric.closedBall m (w - r) ⊆ (L : Set E) :=
        fun p hp ↦ hball_max p fun z hz ↦ by
      have hmz : dist m z ≤ r := (dist_eq_norm m z).symm ▸ Real.le_sqrt_of_sq_le (hdist_sq z hz)
      calc dist p z ≤ dist p m + dist m z := dist_triangle p m z
        _ ≤ (w - r) + r := add_le_add (_root_.Metric.mem_closedBall.mp hp) hmz
        _ = w := sub_add_cancel w r
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (_root_.Metric.closedBall_mem_nhds m hδ_pos) hsub)
  have hStrict : StrictConvex ℝ (L : Set E) := L.convex.strictConvex' fun x hx y hy hne ↦
    ⟨1 / 2, by rw [AffineMap.lineMap_apply_module, show (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y =
      (1 / 2 : ℝ) • (x + y) by module]; exact hmid_int x hx.1 y hy.1 hne⟩
  have htwo : ∃ x ∈ L, ∃ y ∈ L, x ≠ y := by
    obtain ⟨x₀, hx₀⟩ := L.nonempty; obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let u : E := ‖v‖⁻¹ • v; have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
    by_contra hnot; push Not at hnot
    have hp_eq : x₀ + w • u = x₀ := hnot (x₀ + w • u) (hball_max (x₀ + w • u) fun y hy ↦ by
      rw [hnot y hy x₀ hx₀, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hw_pos.le, hu_norm, mul_one]) x₀ hx₀
    have hnorm0 := congrArg norm (by simpa using hp_eq : w • u = 0)
    rw [norm_smul, Real.norm_of_nonneg hw_pos.le, hu_norm, mul_one, norm_zero] at hnorm0
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := htwo
  exact ⟨hStrict, ⟨(1 / 2 : ℝ) • (x + y), hmid_int x hx y hy hxy⟩⟩

private lemma pal_perturbation_contradiction {L : _root_.ConvexBody E} {w c₀ : ℝ} (hw_pos : 0 < w)
    (hc₀_pos : 0 < c₀) (hdiam : ∀ x ∈ L, ∀ y ∈ L, dist x y ≤ w)
    (hball_max : ∀ p : E, (∀ y ∈ L, dist p y ≤ w) → p ∈ L) {x₀ u v : E} (hx₀_mem : x₀ ∈ L)
    (hx₀_sup : ⟪x₀, u⟫ = L.innerSupportFun u) (hu_norm : ‖u‖ = 1) (hv_norm : ‖v‖ = 1)
    (hv_orth : ⟪v, u⟫ = 0)
    (hv_sep : ∀ y ∈ {y ∈ (L : Set E) | dist x₀ y = w}, c₀ < ⟪x₀ - y, v⟫) : False := by
  -- Step 1: Compactness gives a strict distance gap M < w on the non-separated slice L₁.
  let L₁ : Set E := {y ∈ (L : Set E) | ⟪x₀ - y, v⟫ ≤ c₀ / 2}
  have hL₁_cpt : IsCompact L₁ := by
    rw [show L₁ = (L : Set E) ∩ {y : E | ⟪x₀ - y, v⟫ ≤ c₀ / 2} from rfl]
    exact L.isCompact.inter_right
      (isClosed_le ((continuous_const.sub continuous_id).inner continuous_const) continuous_const)
  obtain ⟨M, hM_lt, hM_le⟩ : ∃ M < w, ∀ y ∈ L₁, dist x₀ y ≤ M := by
    rcases L₁.eq_empty_or_nonempty with hL₁_emp | hL₁_ne
    · exact ⟨0, hw_pos, fun y hy ↦ by rw [hL₁_emp] at hy; exact hy.elim⟩
    · obtain ⟨y₁, hy₁, hmax₁⟩ :=
        hL₁_cpt.exists_isMaxOn hL₁_ne (continuous_const.dist continuous_id).continuousOn
      exact ⟨dist x₀ y₁, lt_of_le_of_ne (hdiam x₀ hx₀_mem y₁ hy₁.1) fun heq ↦
        by linarith [hv_sep y₁ ⟨hy₁.1, heq⟩, hy₁.2], fun y hy ↦ hmax₁ hy⟩
  -- Step 2: Show a small step ε • (-v + δ • u) stays within distance w of L, hence lies in L.
  let δ : ℝ := c₀ / (4 * w)
  have hδ_pos : 0 < δ := by positivity
  let d : E := -v + δ • u
  have hd_sq : ‖d‖ ^ 2 = 1 + δ ^ 2 := by
    rw [show d = δ • u - v by dsimp only [d]; abel, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, real_inner_smul_left, real_inner_comm v u, hv_orth,
      hv_norm, hu_norm]
    ring
  have hd_pos : 0 < ‖d‖ :=
    (by rw [← Real.sqrt_sq (norm_nonneg d), hd_sq] : ‖d‖ = Real.sqrt (1 + δ ^ 2)) ▸
      Real.sqrt_pos.mpr (by positivity)
  let ε : ℝ := min (c₀ / (2 * (1 + δ ^ 2))) ((w - M) / ‖d‖)
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hM_lt) hd_pos)
  have hp_mem : x₀ + ε • d ∈ L := by
    refine hball_max (x₀ + ε • d) fun y hy ↦ ?_
    by_cases hy₁ : ⟪x₀ - y, v⟫ ≤ c₀ / 2
    · have h1 : dist (x₀ + ε • d) x₀ ≤ w - M := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg d)).trans_eq
          (div_mul_cancel₀ _ hd_pos.ne')
      calc dist (x₀ + ε • d) y ≤ dist (x₀ + ε • d) x₀ + dist x₀ y := dist_triangle _ _ _
        _ ≤ (w - M) + M := add_le_add h1 (hM_le y ⟨hy, hy₁⟩)
        _ = w := sub_add_cancel w M
    · push Not at hy₁
      have hxy_sq : ‖x₀ - y‖ ^ 2 ≤ w ^ 2 :=
        (dist_eq_norm x₀ y).symm ▸ pow_le_pow_left₀ dist_nonneg (hdiam x₀ hx₀_mem y hy) 2
      have hxy_u : ⟪x₀ - y, u⟫ ≤ w := (real_inner_le_norm (x₀ - y) u).trans
        (by rw [hu_norm, mul_one, ← dist_eq_norm]; exact hdiam x₀ hx₀_mem y hy)
      have hid : ⟪x₀ - y, d⟫ = -⟪x₀ - y, v⟫ + δ * ⟪x₀ - y, u⟫ := by
        dsimp only [d]; rw [inner_add_right, inner_neg_right]; congr 1
        exact real_inner_smul_right (x₀ - y) u δ
      have hexp : dist (x₀ + ε • d) y ^ 2 =
          ‖x₀ - y‖ ^ 2 + 2 * ε * (-⟪x₀ - y, v⟫ + δ * ⟪x₀ - y, u⟫) + ε ^ 2 * ‖d‖ ^ 2 := by
        rw [dist_eq_norm, show x₀ + ε • d - y = (x₀ - y) + ε • d by abel, norm_add_sq_real,
          norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow, inner_smul_right, hid]; ring
      have hε_le : ε * (1 + δ ^ 2) ≤ c₀ / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
      have hdw : δ * w = c₀ / 4 := by dsimp only [δ]; field_simp [hw_pos.ne']
      have hinner_neg : -⟪x₀ - y, v⟫ + δ * ⟪x₀ - y, u⟫ ≤ -(c₀ / 4) := by
        linarith [mul_le_mul_of_nonneg_left hxy_u hδ_pos.le]
      have hsq_le : dist (x₀ + ε • d) y ^ 2 ≤ w ^ 2 := by
        calc dist (x₀ + ε • d) y ^ 2
            ≤ w ^ 2 + 2 * ε * (-(c₀ / 4)) + ε ^ 2 * (1 + δ ^ 2) := by
                rw [hexp, hd_sq]
                linarith [mul_le_mul_of_nonneg_left hinner_neg (by positivity : 0 ≤ 2 * ε)]
          _ = w ^ 2 + ε * (ε * (1 + δ ^ 2) - c₀ / 2) := by ring
          _ ≤ w ^ 2 + ε * 0 := by gcongr; linarith
          _ = w ^ 2 := by ring
      nlinarith [dist_nonneg (x := x₀ + ε • d) (y := y), hw_pos.le]
  -- Step 3: The perturbed point strictly exceeds the support functional along u.
  have hle := L.inner_le_innerSupportFun u hp_mem
  have hdu : ⟪d, u⟫ = δ := by
    dsimp only [d]; rw [inner_add_left, inner_neg_left, hv_orth, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu_norm]; ring
  rw [inner_add_left, hx₀_sup, real_inner_smul_left, hdu] at hle
  linarith [mul_pos hε_pos hδ_pos]

private lemma pal_contact_zero_mem_convexHull [FiniteDimensional ℝ E] {L : _root_.ConvexBody E}
    (hStrict : StrictConvex ℝ (L : Set E)) {w : ℝ} (hw_pos : 0 < w)
    (hdiam : ∀ x ∈ L, ∀ y ∈ L, dist x y ≤ w)
    (hball_max : ∀ p : E, (∀ y ∈ L, dist p y ≤ w) → p ∈ L)
    {x₀ u : E} (hu_norm : ‖u‖ = 1) (hx₀_eq : x₀ = supportPoint L u) :
    let S : Set E := {y ∈ (L : Set E) | dist x₀ y = w}
    S.Nonempty ∧ IsCompact S ∧ (∀ y ∈ S, 0 < ⟪x₀ - y, u⟫) ∧
      (0 : E) ∈ convexHull ℝ ((ℝ ∙ u)ᗮ.starProjection '' ((fun y ↦ x₀ - y) '' S)) := by
  intro S
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hx₀_mem : x₀ ∈ L := hx₀_eq ▸ supportPoint_mem L u
  have hx₀_sup : ⟪x₀, u⟫ = L.innerSupportFun u := hx₀_eq ▸ inner_supportPoint_eq L u
  have hS_cpt : IsCompact S :=
    L.isCompact.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
  have hS_ne : S.Nonempty := by
    by_contra hS_emp; rw [Set.not_nonempty_iff_eq_empty] at hS_emp
    have hlt : ∀ y ∈ (L : Set E), dist x₀ y < w := fun y hy ↦
      lt_of_le_of_ne (hdiam x₀ hx₀_mem y hy) fun heq ↦ by
        have hyS : y ∈ S := ⟨hy, heq⟩; rwa [hS_emp] at hyS
    obtain ⟨y₀, hy₀, hmax⟩ :=
      L.isCompact.exists_isMaxOn L.nonempty (continuous_const.dist continuous_id).continuousOn
    let ε : ℝ := w - dist x₀ y₀
    have hε_pos : 0 < ε := sub_pos.mpr (hlt y₀ hy₀)
    have hp_mem : x₀ + ε • u ∈ L := hball_max (x₀ + ε • u) fun y hy ↦ by
      have hdx : dist (x₀ + ε • u) x₀ = ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le, hu_norm,
          mul_one]
      have hy_dist : dist x₀ y ≤ dist x₀ y₀ := hmax hy
      linarith [dist_triangle (x₀ + ε • u) x₀ y, show ε + dist x₀ y₀ = w from sub_add_cancel w _]
    have hle := L.inner_le_innerSupportFun u hp_mem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one, hx₀_sup] at hle
    linarith
  have hS_pos : ∀ y ∈ S, 0 < ⟪x₀ - y, u⟫ := fun y ⟨hy, hyd⟩ ↦ by
    have hle : ⟪y, u⟫ ≤ ⟪x₀, u⟫ := hx₀_sup ▸ L.inner_le_innerSupportFun u hy
    rw [inner_sub_left]
    refine lt_of_le_of_ne (sub_nonneg.mpr hle) fun heq ↦ ?_
    have hy_eq : y = x₀ := (eq_supportPoint_of_strictConvex hStrict hu_ne hy
      (by linarith : ⟪y, u⟫ = L.innerSupportFun u)).trans hx₀_eq.symm
    rw [hy_eq, dist_self] at hyd; linarith
  refine ⟨hS_ne, hS_cpt, hS_pos, ?_⟩
  by_contra hnot
  let K₀ : Set E := (ℝ ∙ u)ᗮ.starProjection '' ((fun y ↦ x₀ - y) '' S)
  obtain ⟨f, c, hf0, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K₀)
    ((hS_cpt.image (continuous_const.sub continuous_id)).image
      (ℝ ∙ u)ᗮ.starProjection.continuous).convexHull.isClosed hnot
  let w₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  let v₀ : E := (ℝ ∙ u)ᗮ.starProjection w₀
  have hv₀_orth : ⟪v₀, u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (Submodule.starProjection_apply_mem (ℝ ∙ u)ᗮ w₀)
  have hv₀_sep : ∀ y ∈ S, c < ⟪x₀ - y, v₀⟫ := fun y hy ↦ by
    have hlt := hfK _ (subset_convexHull ℝ K₀ ⟨x₀ - y, ⟨y, hy, rfl⟩, rfl⟩)
    have hw₀ : f ((ℝ ∙ u)ᗮ.starProjection (x₀ - y)) =
        ⟪w₀, (ℝ ∙ u)ᗮ.starProjection (x₀ - y)⟫ := by simp [w₀]
    rwa [hw₀, ← Submodule.inner_starProjection_left_eq_right, real_inner_comm] at hlt
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
    have h := hv₀_sep y₀ hy₀; rw [hv0, inner_zero_right] at h
    linarith [show 0 < c by simpa using hf0]
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  exact pal_perturbation_contradiction hw_pos (mul_pos (inv_pos.mpr hv₀_pos) (by simpa using hf0))
    hdiam hball_max hx₀_mem hx₀_sup hu_norm (norm_smul_inv_norm hv₀_ne)
    (by rw [real_inner_smul_left, hv₀_orth, mul_zero])
    (fun y hy ↦ by
      rw [real_inner_smul_right]; exact mul_lt_mul_of_pos_left (hv₀_sep y hy) (inv_pos.mpr hv₀_pos))

private lemma pal_min_chord_eq [FiniteDimensional ℝ E] [Nontrivial E] {L : _root_.ConvexBody E}
    (hStrict : StrictConvex ℝ (L : Set E)) :
    ∃ u₀ : E, ‖u₀‖ = 1 ∧
      (∀ u : E, ‖u‖ = 1 → L.innerSupportFun u₀ + L.innerSupportFun (-u₀) ≤
        L.innerSupportFun u + L.innerSupportFun (-u)) ∧
      supportPoint L u₀ - supportPoint L (-u₀) =
        (L.innerSupportFun u₀ + L.innerSupportFun (-u₀)) • u₀ := by
  let W : E → ℝ := fun u ↦ L.innerSupportFun u + L.innerSupportFun (-u)
  have hW_cont : Continuous W :=
    (continuous_innerSupportFun L).add ((continuous_innerSupportFun L).comp continuous_neg)
  have hW_smul : ∀ (c : ℝ) (u : E), 0 ≤ c → W (c • u) = c * W u := fun c u hc ↦ by
    simp only [W, ← smul_neg, L.innerSupportFun_smul_of_nonneg u hc,
      L.innerSupportFun_smul_of_nonneg (-u) hc, mul_add]
  have hs_ne : (_root_.Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [_root_.Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hv
  -- Step 1: Minimize directional width W on the compact unit sphere.
  obtain ⟨u₀, hu₀_sph, hu₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne hW_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [_root_.Metric.mem_sphere, dist_zero_right] using hu₀_sph
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hW_nonneg : 0 ≤ W u₀ := innerSupportFun_add_neg_nonneg L u₀
  -- Step 2: One-sided perturbations along v ⊥ u₀ force 0 ≤ ⟪xPos - xNeg, v⟫.
  have horth : ∀ v : E, ⟪v, u₀⟫ = 0 →
      0 ≤ ⟪supportPoint L u₀ - supportPoint L (-u₀), v⟫ := fun v hvu ↦ by
    have hpos : ∀ t : ℝ, 0 < t →
        0 ≤ ⟪supportPoint L (u₀ + t • v) - supportPoint L (-(u₀ + t • v)), v⟫ := fun t ht ↦ by
      let ut := u₀ + t • v
      have hut_sq : ‖ut‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
        dsimp only [ut]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le,
          real_inner_smul_right, hu₀_norm, real_inner_comm, hvu]; ring
      have hut_ge : 1 ≤ ‖ut‖ := by
        have h1 : (1 : ℝ) ≤ ‖ut‖ ^ 2 := by rw [hut_sq]; nlinarith [sq_nonneg (t * ‖v‖)]
        nlinarith [norm_nonneg ut]
      have hut_ne : ut ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hut_unit : ‖ut‖⁻¹ • ut ∈ _root_.Metric.sphere (0 : E) 1 := by
        rw [_root_.Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm hut_ne
      have hWu_ge : W u₀ ≤ W ut := calc
        W u₀ ≤ ‖ut‖ * W u₀ := le_mul_of_one_le_left hW_nonneg hut_ge
        _ ≤ ‖ut‖ * W (‖ut‖⁻¹ • ut) := mul_le_mul_of_nonneg_left (hu₀_min hut_unit) (norm_nonneg ut)
        _ = W (‖ut‖ • (‖ut‖⁻¹ • ut)) := (hW_smul ‖ut‖ _ (norm_nonneg ut)).symm
        _ = W ut := by rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hut_ne)]
      let pt := supportPoint L ut; let qt := supportPoint L (-ut)
      have hpt_le : ⟪pt, u₀⟫ ≤ L.innerSupportFun u₀ :=
        L.inner_le_innerSupportFun u₀ (supportPoint_mem L ut)
      have hqt_le : ⟪qt, -u₀⟫ ≤ L.innerSupportFun (-u₀) :=
        L.inner_le_innerSupportFun (-u₀) (supportPoint_mem L (-ut))
      have hWu_eq : W ut = ⟪pt - qt, u₀⟫ + t * ⟪pt - qt, v⟫ := by
        change L.innerSupportFun ut + L.innerSupportFun (-ut) = _
        rw [← inner_supportPoint_eq L ut, ← inner_supportPoint_eq L (-ut)]
        change ⟪pt, ut⟫ + ⟪qt, -ut⟫ = _
        rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]; dsimp only [ut]
        rw [inner_add_right, real_inner_smul_right]
      rw [inner_neg_right] at hqt_le
      have hsub_le : ⟪pt - qt, u₀⟫ ≤ W u₀ := by
        rw [inner_sub_left]; change _ ≤ L.innerSupportFun u₀ + L.innerSupportFun (-u₀); linarith
      exact nonneg_of_mul_nonneg_right (by linarith) ht
    have ht_line : Tendsto (fun t : ℝ ↦ u₀ + t • v) (𝓝[>] 0) (𝓝 u₀) := by
      have hcont : Continuous fun t : ℝ ↦ u₀ + t • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htp : Tendsto (fun t : ℝ ↦ supportPoint L (u₀ + t • v)) (𝓝[>] 0)
        (𝓝 (supportPoint L u₀)) :=
      (continuousAt_supportPoint hStrict hu₀_ne).tendsto.comp ht_line
    have htq : Tendsto (fun t : ℝ ↦ supportPoint L (-(u₀ + t • v))) (𝓝[>] 0)
        (𝓝 (supportPoint L (-u₀))) :=
      (continuousAt_supportPoint hStrict (neg_ne_zero.mpr hu₀_ne)).tendsto.comp ht_line.neg
    exact ge_of_tendsto ((htp.sub htq).inner tendsto_const_nhds)
      (eventually_nhdsWithin_of_forall hpos)
  -- Step 3: Conclude the chord xPos - xNeg is collinear with u₀.
  let xPos := supportPoint L u₀; let xNeg := supportPoint L (-u₀)
  let d := (xPos - xNeg) - W u₀ • u₀
  have hWu_inner : ⟪xPos - xNeg, u₀⟫ = W u₀ := by
    have h1 : ⟪xPos, u₀⟫ = L.innerSupportFun u₀ := inner_supportPoint_eq L u₀
    have h2 : ⟪xNeg, -u₀⟫ = L.innerSupportFun (-u₀) := inner_supportPoint_eq L (-u₀)
    rw [inner_neg_right] at h2; rw [inner_sub_left]
    change ⟪xPos, u₀⟫ - ⟪xNeg, u₀⟫ = L.innerSupportFun u₀ + L.innerSupportFun (-u₀); linarith
  have hd_orth : ⟪d, u₀⟫ = 0 := by
    dsimp only [d]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu₀_norm, one_pow, mul_one, hWu_inner, sub_self]
  have hd_zero_inner : ⟪xPos - xNeg, d⟫ = 0 := by
    have hd1 := horth d hd_orth
    have hd2 := horth (-d) (by rw [inner_neg_left, hd_orth, neg_zero])
    rw [inner_neg_right] at hd2; linarith
  have hdu : ⟪u₀, d⟫ = 0 := by rw [real_inner_comm]; exact hd_orth
  have hd_sq : ‖d‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; change ⟪(xPos - xNeg) - W u₀ • u₀, d⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, hdu, mul_zero, sub_zero]; exact hd_zero_inner
  refine ⟨u₀, hu₀_norm, fun u hu ↦ hu₀_min (by simpa [_root_.Metric.mem_sphere] using hu),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd_sq))⟩

private lemma convexHull_starProjection_eq_zero_mem {u₀ : E}
    (hu₀_norm : ‖u₀‖ = 1) {S : Set E}
    (h0 : (0 : E) ∈ convexHull ℝ ((ℝ ∙ u₀)ᗮ.starProjection '' S)) :
    ∃ (ι : Type) (_ : Fintype ι) (α : ι → ℝ) (v : ι → E),
      (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ (∀ i, v i ∈ S) ∧
        ∑ i, α i • v i = (∑ i, α i * ⟪v i, u₀⟫) • u₀ := by
  let U : Submodule ℝ E := (ℝ ∙ u₀)ᗮ
  have h1 : U.starProjection.toLinearMap '' convexHull ℝ S =
      convexHull ℝ (U.starProjection.toLinearMap '' S) :=
    LinearMap.image_convexHull U.starProjection.toLinearMap S
  have h0' : (0 : E) ∈ U.starProjection.toLinearMap '' convexHull ℝ S := by
    rw [h1]; exact h0
  obtain ⟨z, hz_hull, hz_proj⟩ := h0'
  have hz_proj' : U.starProjection z = 0 := hz_proj
  obtain ⟨ι, hι, α, v, hα_nonneg, hα_sum, hvS, hzv⟩ :=
    (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hz_hull
  have hproj_u : U.starProjection u₀ = 0 := by
    have hmem := Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (Submodule.starProjection_apply_mem U u₀)
    have hid := Submodule.inner_starProjection_left_eq_right U (U.starProjection u₀) u₀
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U u₀)] at hid
    exact inner_self_eq_zero (𝕜 := ℝ).mp (by rw [← hid, hmem])
  have hz_eq : z = ⟪z, u₀⟫ • u₀ := by
    let r := z - ⟪z, u₀⟫ • u₀
    have hr_orth : r ∈ U := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; dsimp only [r]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
        mul_one, sub_self]
    have hr0 : r = 0 := by
      rw [← Submodule.starProjection_eq_self_iff.mpr hr_orth]; dsimp only [r]
      rw [map_sub, map_smul, hz_proj', hproj_u, smul_zero, sub_zero]
    exact sub_eq_zero.mp hr0
  have hzu : ⟪z, u₀⟫ = ∑ i, α i * ⟪v i, u₀⟫ := by
    rw [← hzv, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
  refine ⟨ι, hι, α, v, hα_nonneg, hα_sum, hvS, ?_⟩
  rw [hzv, hz_eq, hzu]

private lemma double_sum_inner_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α : ι → ℝ) (β : κ → ℝ) (a : ι → E) (c : κ → E) :
    ∑ i, ∑ j, (α i * β j) * ⟪a i, c j⟫ = ⟪∑ i, α i • a i, ∑ j, β j • c j⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

private lemma double_sum_mul_const {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → ℝ} {β : κ → ℝ} (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ j, β j = 1) (c : ℝ) :
    ∑ i, ∑ j, (α i * β j) * c = c := by
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hβ_sum, one_mul, hα_sum, one_mul]

private lemma pal_double_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → ℝ} {β : κ → ℝ} (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ j, β j = 1)
    {y : ι → E} {z : κ → E} {xPos xNeg u₀ : E} {b p q w : ℝ}
    (hu₀_norm : ‖u₀‖ = 1) (hb_nonneg : 0 ≤ b) (hchord : xPos - xNeg = b • u₀)
    (hy_dist : ∀ i, dist xPos (y i) = w) (hz_dist : ∀ j, dist (z j) xNeg = w)
    (hp_eq : ∑ i, α i • (xPos - y i) = p • u₀) (hq_eq : ∑ j, β j • (z j - xNeg) = q • u₀) :
    ∑ i, ∑ j, (α i * β j) * ‖y i - z j‖ ^ 2 =
      w ^ 2 + (w ^ 2 - b ^ 2) + 2 * (b - p) * (b - q) := by
  let a : ι → E := fun i ↦ y i - xPos
  let c : κ → E := fun j ↦ xNeg - z j
  have ha_sum : ∑ i, α i • a i = -(p • u₀) := by
    rw [show ∑ i, α i • a i = -(∑ i, α i • (xPos - y i)) from by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [a]; rw [← smul_neg, neg_sub], hp_eq]
  have hc_sum : ∑ j, β j • c j = -(q • u₀) := by
    rw [show ∑ j, β j • c j = -(∑ j, β j • (z j - xNeg)) from by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; rw [← smul_neg, neg_sub], hq_eq]
  have h1 : ∑ i, ∑ j, (α i * β j) * (2 * w ^ 2 + b ^ 2) = 2 * w ^ 2 + b ^ 2 :=
    double_sum_mul_const hα_sum hβ_sum _
  have hmul : ∀ (f : ι → E) (g : κ → E),
      ∑ i, ∑ j, (α i * β j) * (2 * ⟪f i, g j⟫) = 2 * ⟪∑ i, α i • f i, ∑ j, β j • g j⟫ :=
    fun f g ↦ by
      rw [← double_sum_inner_eq α β f g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, ∑ j, (α i * β j) * (2 * ⟪a i, b • u₀⟫) = -2 * b * p := by
    have hconst : ∑ _j : κ, β _j • (b • u₀) = b • u₀ := by
      rw [← Finset.sum_smul, hβ_sum, one_smul]
    rw [hmul a (fun _ ↦ b • u₀), hconst, ha_sum, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm]; ring
  have h3 : ∑ i, ∑ j, (α i * β j) * (2 * ⟪c j, b • u₀⟫) = -2 * b * q := by
    have hconst : ∑ _i : ι, α _i • (b • u₀) = b • u₀ := by
      rw [← Finset.sum_smul, hα_sum, one_smul]
    have hcomm : ∑ i, ∑ j, (α i * β j) * (2 * ⟪c j, b • u₀⟫) =
        ∑ i, ∑ j, (α i * β j) * (2 * ⟪b • u₀, c j⟫) := by
      simp_rw [real_inner_comm (c _) (b • u₀)]
    rw [hcomm, hmul (fun _ ↦ b • u₀) c, hconst, hc_sum, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm]; ring
  have h4 : ∑ i, ∑ j, (α i * β j) * (2 * ⟪a i, c j⟫) = 2 * p * q := by
    rw [hmul a c, ha_sum, hc_sum, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm]; ring
  have hterm (i : ι) (j : κ) :
      (α i * β j) * ‖y i - z j‖ ^ 2 =
        (α i * β j) * (2 * w ^ 2 + b ^ 2) + (α i * β j) * (2 * ⟪a i, b • u₀⟫) +
          (α i * β j) * (2 * ⟪c j, b • u₀⟫) + (α i * β j) * (2 * ⟪a i, c j⟫) := by
    have hsplit : y i - z j = (a i + b • u₀) + c j := by dsimp only [a, c]; rw [← hchord]; abel
    have ha_sq : ‖a i‖ ^ 2 = w ^ 2 := by
      dsimp only [a]; rw [← dist_eq_norm, dist_comm, hy_dist i]
    have hc_sq : ‖c j‖ ^ 2 = w ^ 2 := by
      dsimp only [c]; rw [← dist_eq_norm, dist_comm, hz_dist j]
    rw [hsplit, norm_add_sq_real, norm_add_sq_real, ha_sq, hc_sq, norm_smul,
      Real.norm_of_nonneg hb_nonneg, hu₀_norm, mul_one, inner_add_left,
      real_inner_comm (b • u₀) (c j)]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]; ring

private lemma pal_quadratic_contradiction [FiniteDimensional ℝ E] {L : _root_.ConvexBody E}
    (hStrict : StrictConvex ℝ (L : Set E)) {w : ℝ} (hw_pos : 0 < w)
    (hL_diam : ∀ x ∈ L, ∀ y ∈ L, dist x y ≤ w)
    (hball_max : ∀ p : E, (∀ y ∈ L, dist p y ≤ w) → p ∈ L)
    {u₀ : E} (hu₀_norm : ‖u₀‖ = 1)
    (hchord : supportPoint L u₀ - supportPoint L (-u₀) =
      (L.innerSupportFun u₀ + L.innerSupportFun (-u₀)) • u₀)
    (hb_nonneg : 0 ≤ L.innerSupportFun u₀ + L.innerSupportFun (-u₀))
    (hb_lt : L.innerSupportFun u₀ + L.innerSupportFun (-u₀) < w) : False := by
  let b : ℝ := L.innerSupportFun u₀ + L.innerSupportFun (-u₀)
  let xPos := supportPoint L u₀
  let xNeg := supportPoint L (-u₀)
  -- Step 1: Extract finite convex combinations of w-contact vectors balanced on (ℝ ∙ u₀)ᗮ.
  obtain ⟨_, _, hSPos_pos, h0Pos⟩ :=
    pal_contact_zero_mem_convexHull hStrict hw_pos hL_diam hball_max hu₀_norm rfl
  obtain ⟨_, _, hSNeg_pos_neg, h0Neg_neg⟩ := pal_contact_zero_mem_convexHull hStrict hw_pos hL_diam
    hball_max (by rw [norm_neg, hu₀_norm] : ‖-u₀‖ = 1) rfl
  let SPos : Set E := {y ∈ (L : Set E) | dist xPos y = w}
  let SNeg : Set E := {z ∈ (L : Set E) | dist z xNeg = w}
  have hSNeg_eq : {z ∈ (L : Set E) | dist xNeg z = w} = SNeg := by
    ext z; simp only [SNeg, dist_comm]
  have horth_eq : (ℝ ∙ (-u₀))ᗮ = (ℝ ∙ u₀)ᗮ := by
    ext v; simp only [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right,
      neg_eq_zero]
  have h0Neg :
      (0 : E) ∈ convexHull ℝ ((ℝ ∙ u₀)ᗮ.starProjection '' ((fun z ↦ z - xNeg) '' SNeg)) := by
    have hneg_hull : (0 : E) ∈ -convexHull ℝ ((ℝ ∙ (-u₀))ᗮ.starProjection ''
        ((fun z ↦ xNeg - z) '' {z ∈ (L : Set E) | dist xNeg z = w})) := by simpa using h0Neg_neg
    rw [← convexHull_neg] at hneg_hull
    have himg : -(⇑(ℝ ∙ (-u₀))ᗮ.starProjection ''
        ((fun z ↦ xNeg - z) '' {z ∈ (L : Set E) | dist xNeg z = w})) =
        (ℝ ∙ u₀)ᗮ.starProjection '' ((fun z ↦ z - xNeg) '' SNeg) := by
      ext v; simp only [Set.mem_neg, Set.mem_image, hSNeg_eq, horth_eq]
      refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hv⟩ ↦ ⟨z - xNeg, ⟨z, hz, rfl⟩, ?_⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hv⟩ ↦ ⟨xNeg - z, ⟨z, hz, rfl⟩, ?_⟩⟩
      · calc (ℝ ∙ u₀)ᗮ.starProjection (z - xNeg)
            = -((ℝ ∙ u₀)ᗮ.starProjection (xNeg - z)) := by rw [← map_neg, neg_sub]
          _ = -(-v) := by rw [hv]
          _ = v := neg_neg v
      · rw [← neg_sub z xNeg, map_neg, hv]
    rwa [himg] at hneg_hull
  obtain ⟨ι, _, α, v, hα_nonneg, hα_sum, hvS, hv_eq⟩ :=
    convexHull_starProjection_eq_zero_mem hu₀_norm h0Pos
  obtain ⟨κ, _, β, wv, hβ_nonneg, hβ_sum, hwvS, hwv_eq⟩ :=
    convexHull_starProjection_eq_zero_mem hu₀_norm h0Neg
  choose y hyS hvy using fun i ↦ hvS i
  choose z hzS hwvz using fun j ↦ hwvS j
  -- Step 2: Bound the projected chord averages p, q ≤ b.
  let p : ℝ := ∑ i, α i * ⟪xPos - y i, u₀⟫
  let q : ℝ := ∑ j, β j * ⟪z j - xNeg, u₀⟫
  have hp_eq : ∑ i, α i • (xPos - y i) = p • u₀ := by
    have h1 : ∑ i, α i • v i = ∑ i, α i • (xPos - y i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hvy i]
    have h2 : ∑ i, α i * ⟪v i, u₀⟫ = p := Finset.sum_congr rfl fun i _ ↦ by rw [← hvy i]
    rwa [h1, h2] at hv_eq
  have hq_eq : ∑ j, β j • (z j - xNeg) = q • u₀ := by
    have h1 : ∑ j, β j • wv j = ∑ j, β j • (z j - xNeg) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← hwvz j]
    have h2 : ∑ j, β j * ⟪wv j, u₀⟫ = q := Finset.sum_congr rfl fun j _ ↦ by rw [← hwvz j]
    rwa [h1, h2] at hwv_eq
  have hy_le : ∀ i, ⟪xPos - y i, u₀⟫ ≤ b := fun i ↦ by
    rw [inner_sub_left]
    have h1 : ⟪xPos, u₀⟫ = L.innerSupportFun u₀ := inner_supportPoint_eq L u₀
    have h2 : -⟪y i, u₀⟫ ≤ L.innerSupportFun (-u₀) := by
      rw [← inner_neg_right]; exact L.inner_le_innerSupportFun (-u₀) (hyS i).1
    change _ ≤ L.innerSupportFun u₀ + L.innerSupportFun (-u₀); linarith
  have hz_le : ∀ j, ⟪z j - xNeg, u₀⟫ ≤ b := fun j ↦ by
    rw [inner_sub_left]
    have h1 : ⟪z j, u₀⟫ ≤ L.innerSupportFun u₀ := L.inner_le_innerSupportFun u₀ (hzS j).1
    have h2 : -⟪xNeg, u₀⟫ = L.innerSupportFun (-u₀) := by
      rw [← inner_neg_right]; exact inner_supportPoint_eq L (-u₀)
    change _ ≤ L.innerSupportFun u₀ + L.innerSupportFun (-u₀); linarith
  have hp_le : p ≤ b :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy_le i) (hα_nonneg i)).trans_eq
      (by rw [← Finset.sum_mul, hα_sum, one_mul])
  have hq_le : q ≤ b :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz_le j) (hβ_nonneg j)).trans_eq
      (by rw [← Finset.sum_mul, hβ_sum, one_mul])
  -- Step 3: Compare the exact quadratic average against the diameter upper bound w².
  have hdouble_eq := pal_double_sum_eq hα_sum hβ_sum hu₀_norm hb_nonneg hchord
    (fun i ↦ (hyS i).2) (fun j ↦ (hzS j).2) hp_eq hq_eq
  have hdouble_le : ∑ i, ∑ j, (α i * β j) * ‖y i - z j‖ ^ 2 ≤ w ^ 2 := by
    have hle1 : ∑ i, ∑ j, (α i * β j) * ‖y i - z j‖ ^ 2 ≤ ∑ i, ∑ j, (α i * β j) * w ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((dist_eq_norm (y i) (z j)) ▸
          pow_le_pow_left₀ dist_nonneg (hL_diam (y i) (hyS i).1 (z j) (hzS j).1) 2)
          (mul_nonneg (hα_nonneg i) (hβ_nonneg j))
    exact hle1.trans_eq (double_sum_mul_const hα_sum hβ_sum (w ^ 2))
  nlinarith [show 0 < w ^ 2 - b ^ 2 by nlinarith,
    show 0 ≤ 2 * (b - p) * (b - q) by nlinarith]

end PalCompletion

/-- **Pál's Constant-Width Completion Theorem**: every convex body `K` with
`Metric.diam (K : Set E) ≤ w` (`0 ≤ w`) in a finite-dimensional nontrivial real inner product
space `E` is contained in a convex body `L` of constant width `w`. -/
theorem exists_hasConstantWidth_superset_of_diam_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : _root_.ConvexBody E) {w : ℝ} (hw : 0 ≤ w) (hdiam : _root_.Metric.diam (K : Set E) ≤ w) :
    ∃ L : _root_.ConvexBody E, K ≤ L ∧ L.HasConstantWidth w := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · exact exists_hasConstantWidth_zero_of_diam_le_zero K hdiam
  -- Step 1: Take a maximal diameter-≤-w convex superset L and a minimum-width unit direction u₀.
  obtain ⟨L, hKL, hL_diam, hball_max⟩ := pal_maximal_body K hw_pos hdiam
  obtain ⟨hStrict, _⟩ := pal_strictConvex hw_pos hL_diam hball_max
  obtain ⟨u₀, hu₀_norm, hu₀_min, hchord⟩ := pal_min_chord_eq hStrict
  let b : ℝ := L.innerSupportFun u₀ + L.innerSupportFun (-u₀)
  let xPos := supportPoint L u₀
  let xNeg := supportPoint L (-u₀)
  -- Step 2: Prove the minimal directional width b equals w.
  have hb_nonneg : 0 ≤ b := innerSupportFun_add_neg_nonneg L u₀
  have hb_le_w : b ≤ w := by
    have h1 : ‖xPos - xNeg‖ ≤ w := (dist_eq_norm xPos xNeg) ▸
      hL_diam xPos (supportPoint_mem L u₀) xNeg (supportPoint_mem L (-u₀))
    have h2 : ‖b • u₀‖ ≤ w := hchord ▸ h1
    rwa [norm_smul, Real.norm_of_nonneg hb_nonneg, hu₀_norm, mul_one] at h2
  have hw_le_b : w ≤ b := by
    by_contra hb
    push Not at hb
    exact pal_quadratic_contradiction hStrict hw_pos hL_diam hball_max hu₀_norm hchord
      hb_nonneg hb
  have hb_eq_w : b = w := le_antisymm hb_le_w hw_le_b
  -- Step 3: Conclude every unit functional f has directional width w.
  refine ⟨L, hKL, ?_⟩
  rw [hasConstantWidth_iff]
  intro f hf
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hu_norm : ‖u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hf]
  have hf_eq : InnerProductSpace.toDual ℝ E u = f :=
    (InnerProductSpace.toDual ℝ E).apply_symm_apply f
  have hw_le_u : L.width f ≤ w := by
    obtain ⟨p, hp⟩ := L.exists_mem_supportFace f
    rcases L.mem_supportFace.mp hp with ⟨hp_mem, hp_eq⟩
    obtain ⟨q, hq⟩ := L.exists_mem_supportFace (-f)
    rcases L.mem_supportFace.mp hq with ⟨hq_mem, hq_eq⟩
    rw [width_def, ← hp_eq, ← hq_eq, neg_apply, ← sub_eq_add_neg, ← map_sub]
    calc f (p - q) ≤ ‖f (p - q)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖p - q‖ := f.le_opNorm (p - q)
      _ = dist p q := by rw [hf, one_mul, dist_eq_norm]
      _ ≤ w := hL_diam p hp_mem q hq_mem
  have hw_ge_u : w ≤ L.width f := by
    have hmin := hu₀_min u hu_norm
    rw [L.innerSupportFun_eq_supportFun_toDual u, L.innerSupportFun_eq_supportFun_toDual (-u),
      map_neg, hf_eq, ← width_def] at hmin
    linarith
  exact le_antisymm hw_le_u hw_ge_u

/-! ### Sharp Euclidean Jung Realizations and Full Circumradius Range -/

section EuclideanCircumradius

private lemma isCircumcenter_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    let B := closedBall (0 : E) r hr
    _root_.Metric.IsCircumcenter (B : Set E) 0 ∧
      _root_.Metric.circumradius (B : Set E) 0 = r := by
  intro B
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hrad0 : _root_.Metric.circumradius (B : Set E) 0 = r := by
    refine le_antisymm (_root_.Metric.circumradius_le B.nonempty fun x hx ↦ by
      rw [coe_closedBall, _root_.Metric.mem_closedBall, dist_zero_right] at hx
      simpa [dist_zero_left] using hx) ?_
    let e₀ : E := r • u
    have he₀_norm : ‖e₀‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr, hu_norm, mul_one]
    have he₀_mem : e₀ ∈ (B : Set E) := by
      rw [coe_closedBall, _root_.Metric.mem_closedBall, dist_zero_right, he₀_norm]
    exact (by rw [dist_zero_left, he₀_norm] : dist (0 : E) e₀ = r) ▸
      _root_.Metric.dist_le_circumradius B.isCompact.isBounded he₀_mem 0
  refine ⟨_root_.Metric.isCircumcenter_iff.mpr fun y ↦ ?_, hrad0⟩
  rw [hrad0]
  by_cases hy : y = 0
  · subst hy; rw [hrad0]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let z : E := (-(r / ‖y‖)) • y
  have hz_mem : z ∈ (B : Set E) := by
    rw [coe_closedBall, _root_.Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']
  have hz_dist : dist y z = ‖y‖ + r := by
    rw [dist_eq_norm, show y - z = (1 + r / ‖y‖) • y by simp only [z]; module, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne', add_comm]
  calc r ≤ ‖y‖ + r := le_add_of_nonneg_left hy_pos.le
    _ = dist y z := hz_dist.symm
    _ ≤ _root_.Metric.circumradius (B : Set E) y :=
        _root_.Metric.dist_le_circumradius B.isCompact.isBounded hz_mem y

/-- **Sharp Jung-equality constant-width completion in `ℝⁿ`**: for every dimension `n ≥ 1` and
width `w ≥ 0`, there exists a convex body `K` in `EuclideanSpace ℝ (Fin n)` of constant width `w`
whose minimal circumradius attains Jung's upper bound `√(n / (2 * (n + 1))) * w`. -/
theorem exists_hasConstantWidth_circumradius_eq_jung
    {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    ∃ K : _root_.ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.HasConstantWidth w ∧
      _root_.Metric.circumradius (K : Set (EuclideanSpace ℝ (Fin n)))
        (_root_.Metric.circumcenter K.nonempty K.isCompact.isBounded) =
        Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * w := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases hw.eq_or_lt with rfl | hw_pos
  · refine ⟨closedBall (0 : EuclideanSpace ℝ (Fin n)) 0 le_rfl, ?_, ?_⟩
    · simpa only [mul_zero] using
        hasConstantWidth_closedBall (0 : EuclideanSpace ℝ (Fin n)) le_rfl
    · obtain ⟨hB_cc, hB_rad⟩ :=
        isCircumcenter_closedBall_zero (E := EuclideanSpace ℝ (Fin n)) le_rfl
      have hB_c_eq :
          _root_.Metric.circumcenter (closedBall (0 : EuclideanSpace ℝ (Fin n)) 0 le_rfl).nonempty
            (closedBall (0 : EuclideanSpace ℝ (Fin n)) 0 le_rfl).isCompact.isBounded = 0 :=
        (_root_.Metric.eq_circumcenter_of_isCircumcenter _ _ hB_cc).symm
      rw [hB_c_eq, hB_rad, mul_zero]
  obtain ⟨A, hA, hcomp, hdiam, heq⟩ := _root_.Metric.exists_jung_equality (d := n) hn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have heq' : 2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 1) *
      _root_.Metric.circumradius A (_root_.Metric.circumcenter hA hcomp.isBounded) ^ 2 =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * _root_.Metric.diam A ^ 2 := by
    simpa [hdim] using heq
  obtain ⟨z, _, hpair⟩ :=
    (_root_.Metric.jung_sq_eq_iff_exists_regular_simplex hA hcomp hdiam).mp heq'
  let e : Fin (n + 1) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) :=
    finCongr (by rw [hdim])
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (w / _root_.Metric.diam A) • z (e i)
  have hv_pair : Pairwise fun i j ↦ dist (v i) (v j) = w := fun i j hij ↦ by
    have hdist : dist (v i) (v j) = (w / _root_.Metric.diam A) * dist (z (e i)) (z (e j)) := by
      dsimp only [v]
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (div_nonneg hw_pos.le hdiam.le)]
    change dist (v i) (v j) = w
    rw [hdist, hpair (e.injective.ne hij), div_mul_cancel₀ _ hdiam.ne']
  let T : _root_.ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    { carrier := convexHull ℝ (range v)
      convex' := convex_convexHull ℝ (range v)
      isCompact' := (finite_range v).isCompact.convexHull
      nonempty' := (range_nonempty v).convexHull }
  have hT_diam : _root_.Metric.diam (T : Set (EuclideanSpace ℝ (Fin n))) ≤ w := by
    refine _root_.Metric.diam_le_of_forall_dist_le hw_pos.le fun a ha b hb ↦ ?_
    have hball_v : ∀ i,
        (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ _root_.Metric.closedBall (v i) w := fun i ↦
      convexHull_min (fun _ ⟨j, hj⟩ ↦ by
        rw [← hj, _root_.Metric.mem_closedBall, dist_comm]
        by_cases hij : i = j
        · subst hij; simp [hw_pos.le]
        · exact (hv_pair hij).le) (convex_closedBall (v i) w)
    have hball_a : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ _root_.Metric.closedBall a w :=
      convexHull_min (fun _ ⟨i, hi⟩ ↦ by
        rw [← hi, _root_.Metric.mem_closedBall, dist_comm]
        exact _root_.Metric.mem_closedBall.mp (hball_v i ha)) (convex_closedBall a w)
    rw [dist_comm]; exact _root_.Metric.mem_closedBall.mp (hball_a hb)
  obtain ⟨K, hTK, hK_cw⟩ := exists_hasConstantWidth_superset_of_diam_le T hw_pos.le hT_diam
  let c := _root_.Metric.circumcenter K.nonempty K.isCompact.isBounded
  let R := _root_.Metric.circumradius (K : Set (EuclideanSpace ℝ (Fin n))) c
  have hK_diam : _root_.Metric.diam (K : Set (EuclideanSpace ℝ (Fin n))) = w := hK_cw.diam_coe
  have hR_nonneg : 0 ≤ R :=
    _root_.Metric.circumradius_nonneg (K : Set (EuclideanSpace ℝ (Fin n))) c
  have hv_mem : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1),
      v (e.symm i) ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := fun i ↦
    hTK (subset_convexHull ℝ (range v) (mem_range_self (e.symm i)))
  have hjung_eq :
      2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 1) * R ^ 2 =
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
          _root_.Metric.diam (K : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
    refine (_root_.Metric.jung_sq_eq_iff_exists_regular_simplex K.nonempty K.isCompact
      (by rw [hK_diam]; exact hw_pos)).mpr ⟨fun i ↦ v (e.symm i), hv_mem, fun i j hij ↦ ?_⟩
    rw [hK_diam]; exact hv_pair (e.symm.injective.ne hij)
  rw [hdim, hK_diam] at hjung_eq
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hR_sq : R ^ 2 = ((n : ℝ) / (2 * ((n : ℝ) + 1))) * w ^ 2 := by
    field_simp [hden.ne']
    linarith
  have hR_eq : R = Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * w := by
    rw [← Real.sqrt_sq hR_nonneg, hR_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq hw_pos.le]
  exact ⟨K, hK_cw, hR_eq⟩

/-- **Full circumradius range for constant-width bodies in `ℝⁿ`**: for every dimension `n ≥ 1`,
width `w ≥ 0`, and radius `r ∈ [w / 2, √(n / (2 * (n + 1))) * w]`, there exists a convex body
`K` in `EuclideanSpace ℝ (Fin n)` of constant width `w` with minimal circumradius equal to `r`. -/
theorem exists_hasConstantWidth_circumradius_eq_of_mem_Icc
    {n : ℕ} (hn : 1 ≤ n) {w r : ℝ} (hw : 0 ≤ w)
    (hr : r ∈ Icc (w / 2) (Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * w)) :
    ∃ K : _root_.ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.HasConstantWidth w ∧
      _root_.Metric.circumradius (K : Set (EuclideanSpace ℝ (Fin n)))
        (_root_.Metric.circumcenter K.nonempty K.isCompact.isBounded) = r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw2 : 0 ≤ w / 2 := by positivity
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) (w / 2) hw2
  have hB_cw : B.HasConstantWidth w := by
    simpa only [mul_div_cancel₀ w two_ne_zero] using
      hasConstantWidth_closedBall (0 : EuclideanSpace ℝ (Fin n)) hw2
  obtain ⟨hB_cc, hB_rad⟩ := isCircumcenter_closedBall_zero (E := EuclideanSpace ℝ (Fin n)) hw2
  have hB_c_eq : _root_.Metric.circumcenter B.nonempty B.isCompact.isBounded = 0 :=
    (_root_.Metric.eq_circumcenter_of_isCircumcenter B.nonempty B.isCompact.isBounded hB_cc).symm
  have hB_R : _root_.Metric.circumradius (B : Set (EuclideanSpace ℝ (Fin n)))
      (_root_.Metric.circumcenter B.nonempty B.isCompact.isBounded) = w / 2 := by
    rw [hB_c_eq, hB_rad]
  obtain ⟨K_jung, hK_cw, hK_R⟩ := exists_hasConstantWidth_circumradius_eq_jung hn hw
  exact HasConstantWidth.exists_circumradius_eq_of_mem_Icc hB_cw hK_cw
    (by simpa only [hB_R, hK_R] using hr)

end EuclideanCircumradius

end ConvexBody

end PaperLib
