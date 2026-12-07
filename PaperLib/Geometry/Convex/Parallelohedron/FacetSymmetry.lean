/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.TilingPolytope
public import PaperLib.Geometry.Convex.Polytope.MinkowskiUniqueness

import PaperLib.Geometry.Convex.Parallelohedron.Belts
import PaperLib.Geometry.Convex.Parallelohedron.CentralSymmetry
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Central Symmetry of Facets of Convex Translational Tiles

This module proves the facet-symmetry theorem of McMullen (1980, Theorem 2) for an arbitrary
countable translational tiling `(P, T)` of a finite-dimensional real inner product space, without
lattice or face-to-face assumptions: every facet `F` of `P` is centrally symmetric
(`IsTranslationalTilingData.facet_isCentrallySymmetric`).

The proof factors cleanly through a self-contained ambient-dimension theorem:

1. **Polynomial-growth ratio lemma (`exists_ratio_le_of_poly_growth`)**: any sequence `f : ℕ → ℝ`
   with `1 ≤ f k ≤ C * (k + 1) ^ m` satisfies `f (k + 1) ≤ (1 + ε) * f k` for some `k` for every
   `ε > 0`.
2. **Hausdorff nullity for lower-dimensional and transverse faces**: compact sets of vector-span
   dimension `< k` are `μHE[k]`-null
   (`euclideanHausdorffMeasure_eq_zero_of_isCompact_of_finrank_lt`), and intersections of compact
   `k`-dimensional sets with distinct vector spans are `μHE[k]`-null.
3. **Matched opposite-tile cover theorem (`isCentrallySymmetric_of_matched_opposite_cover`)**: if
   `K ⊆ V` is a full-dimensional convex polytope and countable interior-disjoint packings
   `{a +ᵥ K | a ∈ A₀}` (nonempty) and `{b +ᵥ (-K) | b ∈ B₀}` cover the exact same set `U ⊆ V`,
   then splitting `A₀`-facets and `B₀`-facets into interior-ray (`rayPosSet U (±v)`) and
   boundary-ray (`(rayPosSet U (±v))ᶜ`) pieces outside a countable `μHE[n - 1]`-null bad set
   yields `(#A_R + #B_R) * μ(G) ≤ (#A_{R+2D} + #B_{R+2D}) * μ(G')`. Applying the polynomial-growth
   ratio lemma and Minkowski uniqueness shows `K` is centrally symmetric.
4. **Facet central symmetry (`IsTranslationalTilingData.facet_isCentrallySymmetric`)**: translating
   `P` to `-P = P` and `T` to `0 ∈ T`, restricting a facet `F` with outward unit normal `u` to the
   hyperplane `H = {x | ⟪x, u⟫ = h_F}` produces matched opposite covers `A₀, B₀ ⊆ (ℝ ∙ u)ᗮ` of
   `K = φ ⁻¹' F`, proving `F` is centrally symmetric.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.exists_ratio_le_of_poly_growth`
- `PaperLib.Geometry.Convex.Parallelohedron.isCentrallySymmetric_of_matched_opposite_cover`
- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.facet_isCentrallySymmetric`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 2.
- P. M. Gruber, *Convex and Discrete Geometry*, Springer, 2007, Chapter 32.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Polynomial-Growth Ratio Lemma -/

section PolyGrowth

/-- **Polynomial-growth ratio lemma**: if `1 ≤ f k ≤ C * (k + 1) ^ m` for all `k : ℕ`, then for
every `ε > 0` there exists `k : ℕ` with `f (k + 1) ≤ (1 + ε) * f k`. -/
theorem exists_ratio_le_of_poly_growth {f : ℕ → ℝ} {C : ℝ} {m : ℕ}
    (h1 : ∀ k : ℕ, 1 ≤ f k) (hpoly : ∀ k : ℕ, f k ≤ C * ((k : ℝ) + 1) ^ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, f (k + 1) ≤ (1 + ε) * f k := by
  by_contra hnot
  push Not at hnot
  have hexp : ∀ k : ℕ, (1 + ε) ^ k ≤ f k := by
    intro k
    induction k with
    | zero => simpa using h1 0
    | succ k ih =>
      calc (1 + ε) ^ (k + 1) = (1 + ε) * (1 + ε) ^ k := by rw [pow_succ']
        _ ≤ (1 + ε) * f k := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ f (k + 1) := (hnot k).le
  have hC_pos : 0 < C := by
    have h0 := (h1 0).trans (hpoly 0)
    simpa using lt_of_lt_of_le zero_lt_one h0
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ m) / (1 + ε) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt m (by linarith)
  have hpos_const : 0 < 1 / (C * (2 : ℝ) ^ m) := by positivity
  have hev := (tendsto_order.mp htend).right (1 / (C * (2 : ℝ) ^ m)) hpos_const
  obtain ⟨k, hk1, hklt⟩ := (eventually_ge_atTop 1 |>.and hev).exists
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have h2k : ((k : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * (k : ℝ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) m
  have hbd : (1 + ε) ^ k ≤ C * (2 : ℝ) ^ m * (k : ℝ) ^ m := by
    calc (1 + ε) ^ k ≤ f k := hexp k
      _ ≤ C * ((k : ℝ) + 1) ^ m := hpoly k
      _ ≤ C * ((2 : ℝ) ^ m * (k : ℝ) ^ m) := mul_le_mul_of_nonneg_left h2k hC_pos.le
      _ = C * (2 : ℝ) ^ m * (k : ℝ) ^ m := by ring
  have hdiv_ge : 1 / (C * (2 : ℝ) ^ m) ≤ (k : ℝ) ^ m / (1 + ε) ^ k := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos (by linarith) k)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbd
  linarith

end PolyGrowth

/-! ### 2. Hausdorff Nullity for Lower-Dimensional and Transverse Compact Sets -/

section HausdorffNullity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Any compact subset of `V` whose vector span has dimension strictly less than `k` has zero
`k`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_eq_zero_of_isCompact_of_finrank_lt
    {S : Set V} (hScpt : IsCompact S) {k : ℕ}
    (hdim : Module.finrank ℝ (vectorSpan ℝ S) < k) :
    μHE[k] S = 0 := by
  by_cases hSne : S.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hSne
    let s : AffineSubspace ℝ V := affineSpan ℝ S
    let q : s := ⟨q₀, subset_affineSpan ℝ S hq₀⟩
    have _ : Nonempty s := ⟨q⟩
    have hfin : μHE[Module.finrank ℝ s.direction] S < ∞ := by
      have hvol := AffineSubspace.volume_preimage_coe_vadd s q S
      rw [Set.inter_eq_left.mpr (subset_affineSpan ℝ S)] at hvol
      rw [← hvol]
      exact ((AffineSubspace.isometry_coe_vadd s q).isClosedEmbedding.isCompact_preimage
        hScpt).measure_lt_top
    have hsdir : Module.finrank ℝ s.direction < k := by
      rwa [direction_affineSpan]
    rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hsdir S with hz | htop
    · exact hz
    · exact (hfin.ne htop).elim
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]

/-- The intersection of two compact `k`-dimensional sets with distinct vector spans has zero
`k`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_inter_eq_zero_of_vectorSpan_ne
    {H₁ H₂ : Set V} (hH₁cpt : IsCompact H₁) (hH₂cpt : IsCompact H₂) {k : ℕ}
    (hdim₁ : Module.finrank ℝ (vectorSpan ℝ H₁) = k)
    (hdim₂ : Module.finrank ℝ (vectorSpan ℝ H₂) = k)
    (hne : vectorSpan ℝ H₁ ≠ vectorSpan ℝ H₂) :
    μHE[k] (H₁ ∩ H₂) = 0 := by
  refine euclideanHausdorffMeasure_eq_zero_of_isCompact_of_finrank_lt
    (hH₁cpt.inter_right hH₂cpt.isClosed) ?_
  have hle : vectorSpan ℝ (H₁ ∩ H₂) ≤ vectorSpan ℝ H₁ ⊓ vectorSpan ℝ H₂ :=
    le_inf (vectorSpan_mono ℝ Set.inter_subset_left) (vectorSpan_mono ℝ Set.inter_subset_right)
  have hlt : vectorSpan ℝ H₁ ⊓ vectorSpan ℝ H₂ < vectorSpan ℝ H₁ := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
    have hsub : vectorSpan ℝ H₁ ≤ vectorSpan ℝ H₂ := heq ▸ inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hsub (hdim₁.trans hdim₂.symm)
  calc Module.finrank ℝ (vectorSpan ℝ (H₁ ∩ H₂))
      ≤ Module.finrank ℝ ↥(vectorSpan ℝ H₁ ⊓ vectorSpan ℝ H₂) := Submodule.finrank_mono hle
    _ < Module.finrank ℝ (vectorSpan ℝ H₁) := Submodule.finrank_lt_finrank_of_lt hlt
    _ = k := hdim₁

end HausdorffNullity

/-! ### 3. Matched Opposite-Tile Cover Theorem -/

section MatchedOppositeCover

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def rayPosSet (U : Set V) (v : V) : Set V :=
  {x : V | ∃ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • v ∈ U}

private lemma exists_tile_hitting_ray_of_packing
    {K A : Set V} (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    {v x : V} (hv : ‖v‖ = 1) (hfreq : x ∈ rayPosSet (⋃ a ∈ A, a +ᵥ K) v) :
    ∃ a₀ ∈ A, x ∈ a₀ +ᵥ K ∧ ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ a₀ +ᵥ K := by
  have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (n + 1 : ℝ) ∧
      ∃ a ∈ A, x + ε • v ∈ a +ᵥ K := fun n ↦ by
    have hnhds : Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨ε, hεU, hε0, hε1⟩ := (hfreq.and_eventually hnhds).exists
    obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp hεU
    exact ⟨ε, hε0, hε1, a, haA, hxa⟩
  choose ε hε_pos hε_lt a haA hxa using hseq
  let S : Set V := {r ∈ A | ((r +ᵥ K) ∩ Metric.closedBall x 1).Nonempty}
  have hSfin : S.Finite :=
    finite_inter_bounded_of_disjoint_interior hKcomp hKint hAc hAdisj Metric.isBounded_closedBall
  have haS (n : ℕ) : a n ∈ S := by
    refine ⟨haA n, x + ε n • v, hxa n, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε_pos n).le, hv, mul_one]
    exact (hε_lt n).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  let _ : Finite S := hSfin.to_subtype
  obtain ⟨⟨a₀, ha₀A, _⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨a n, haS n⟩ : S))
  have hinf_eq : {n : ℕ | a n = a₀}.Infinite :=
    (Set.infinite_coe_iff.mp hinf).mono fun _ hn ↦ congrArg Subtype.val hn
  have hxa₀ : x ∈ a₀ +ᵥ K := by
    rw [← (hKcomp.vadd a₀).isClosed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨n, han, hn_ge⟩ := (hinf_eq.sdiff (Set.finite_lt_nat N)).nonempty
    have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hn_ge)
    refine ⟨x + ε n • v, han ▸ hxa n, ?_⟩
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε_pos n).le, hv, mul_one]
    have hinv : 1 / (n + 1 : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    exact (hε_lt n).trans hinv
  obtain ⟨n₀, han₀⟩ := hinf_eq.nonempty
  exact ⟨a₀, ha₀A, hxa₀, ε n₀, hε_pos n₀, han₀ ▸ hxa n₀⟩

private lemma rayPosSet_eq_biUnion_of_packing
    {K A : Set V} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    {v : V} (hv : ‖v‖ = 1) :
    rayPosSet (⋃ a ∈ A, a +ᵥ K) v =
      ⋃ a ∈ A, ((a +ᵥ K) ∩ ⋃ m : ℕ, ((-(1 / (m + 1 : ℝ)) • v) +ᵥ (a +ᵥ K))) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · intro hfreq
    obtain ⟨a₀, ha₀A, hxa₀, ε₀, hε₀_pos, hstep₀⟩ :=
      exists_tile_hitting_ray_of_packing hKcomp hKint hAc hAdisj hv hfreq
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε₀)
    have hinv_le : 1 / (m + 1 : ℝ) ≤ ε₀ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)]
      have h1 : 1 < (m : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hm
      nlinarith
    let t : ℝ := (1 / (m + 1 : ℝ)) / ε₀
    have hcomb : (1 - t) • x + t • (x + ε₀ • v) = x + (1 / (m + 1 : ℝ)) • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hε₀_pos.ne']
      module
    have hmem_m : x + (1 / (m + 1 : ℝ)) • v ∈ a₀ +ᵥ K :=
      hcomb ▸ (hKconv.vadd a₀) hxa₀ hstep₀
        (sub_nonneg.mpr ((div_le_one hε₀_pos).mpr hinv_le))
        (div_nonneg (by positivity) hε₀_pos.le) (sub_add_cancel 1 t)
    refine ⟨a₀, ha₀A, hxa₀, m, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_smul, neg_neg, vadd_eq_add, add_comm]
    exact hmem_m
  · rintro ⟨a, haA, hxa, m, hxm⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_smul, neg_neg, vadd_eq_add, add_comm] at hxm
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • v ∈ ⋃ a' ∈ A, a' +ᵥ K := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))] with ε ⟨hε0, hε1⟩
      let t : ℝ := ε * (m + 1 : ℝ)
      have ht1 : t ≤ 1 := ((lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hε1).le
      have hcomb : (1 - t) • x + t • (x + (1 / (m + 1 : ℝ)) • v) = x + ε • v := by
        rw [smul_add, smul_smul]
        have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmul : t * (1 / (m + 1 : ℝ)) = ε := by dsimp [t]; field_simp [hm0]
        rw [hmul]; module
      refine Set.mem_iUnion₂.mpr ⟨a, haA, hcomb ▸ (hKconv.vadd a) hxa hxm
        (sub_nonneg.mpr ht1) (mul_nonneg hε0.le (by positivity)) (sub_add_cancel 1 t)⟩
    exact hev.frequently

private lemma measurableSet_rayPosSet [MeasurableSpace V] [BorelSpace V]
    {K A : Set V} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    {v : V} (hv : ‖v‖ = 1) :
    MeasurableSet (rayPosSet (⋃ a ∈ A, a +ᵥ K) v) := by
  rw [rayPosSet_eq_biUnion_of_packing hKconv hKcomp hKint hAc hAdisj hv]
  refine MeasurableSet.biUnion hAc fun a _ ↦
    (hKcomp.vadd a).isClosed.measurableSet.inter (MeasurableSet.iUnion fun m ↦ ?_)
  exact ((hKcomp.vadd a).vadd (-(1 / (m + 1 : ℝ)) • v)).isClosed.measurableSet

omit [FiniteDimensional ℝ V] in
private lemma isPolytope_neg {K : Set V} (hK : IsPolytope K) : IsPolytope (-K) := by
  classical
  obtain ⟨S, rfl⟩ := hK
  refine ⟨S.image (-·), ?_⟩
  rw [Finset.coe_image]
  let f : V →ᵃ[ℝ] V := (-LinearMap.id (R := ℝ) (M := V)).toAffineMap
  have h1 : (-·) '' (S : Set V) = f '' (S : Set V) := rfl
  have h2 : -(convexHull ℝ (S : Set V)) = f '' convexHull ℝ (S : Set V) := by
    rw [← Set.image_neg_eq_neg]; rfl
  rw [h1, h2, AffineMap.image_convexHull]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma interior_neg_nonempty {K : Set V} (hKint : (interior K).Nonempty) :
    (interior (-K)).Nonempty := by
  obtain ⟨x, hx⟩ := hKint
  refine ⟨-x, ?_⟩
  have h := (Homeomorph.neg V).image_interior K
  simp only [Homeomorph.coe_neg, Set.image_neg_eq_neg] at h
  exact h ▸ Set.neg_mem_neg.mpr hx

omit [FiniteDimensional ℝ V] in
private lemma isFacet_neg_iff {K G : Set V} : IsFacet (-K) (-G) ↔ IsFacet K G := by
  let e : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ
  have himg (S : Set V) : e '' S = -S := Set.image_neg_eq_neg
  rw [← himg K, ← himg G]
  exact isFacet_image_linearIsometryEquiv e K G

private lemma eq_or_eq_neg_of_unit_mem_orthogonal_facet
    {K G : Set V} (hKint : (interior K).Nonempty) (hG : IsFacet K G)
    {v w : V} (hv_norm : ‖v‖ = 1) (hw_norm : ‖w‖ = 1)
    (hv_orth : v ∈ (vectorSpan ℝ G)ᗮ) (hw_orth : w ∈ (vectorSpan ℝ G)ᗮ) :
    w = v ∨ w = -v := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ one_ne_zero)
  have htop : affineSpan ℝ K = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hKint) ▸ affineSpan_mono ℝ interior_subset)
  have hdimK : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ V := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
  have hdim_orth : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ G)
    have h2 := hG.finrank_vectorSpan
    omega
  have hspan : Submodule.span ℝ ({v} : Set V) = (vectorSpan ℝ G)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_orth))
      (by rw [finrank_span_singleton hv_ne, hdim_orth])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hw_orth)
  have hc_abs : |c| = 1 := by
    have := congrArg norm hc
    simpa [norm_smul, Real.norm_eq_abs, hv_norm, hw_norm] using this
  rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
  · left; simpa using hc.symm
  · right; simpa using hc.symm

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma shift_norm_le_of_mem_vadd_inter
    {K S : Set V} {D R : ℝ} {a s x : V}
    (hKD : K ⊆ Metric.closedBall (0 : V) D) (hSD : S ⊆ Metric.closedBall (0 : V) D)
    (haR : ‖a‖ ≤ R) (hxa : x ∈ a +ᵥ K) (hxs : x ∈ s +ᵥ S) :
    ‖s‖ ≤ R + 2 * D := by
  obtain ⟨p, hpK, hpa⟩ := hxa
  obtain ⟨q, hqS, hqs⟩ := hxs
  have hpD : ‖p‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hKD hpK
  have hqD : ‖q‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hSD hqS
  have hs_eq : s = a + p - q := by
    simp only [vadd_eq_add] at hpa hqs
    rw [← hqs] at hpa
    exact eq_sub_of_add_eq hpa.symm
  rw [hs_eq]
  calc ‖a + p - q‖ ≤ ‖a + p‖ + ‖q‖ := norm_sub_le _ _
    _ ≤ (‖a‖ + ‖p‖) + ‖q‖ := add_le_add (norm_add_le a p) le_rfl
    _ ≤ (R + D) + D := add_le_add (add_le_add haR hpD) hqD
    _ = R + 2 * D := by ring

private lemma matched_cover_pos_ray_inclusion
    {K A G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G)
    {D R : ℝ} (hKD : K ⊆ Metric.closedBall (0 : V) D)
    {a x : V} (haR : a ∈ tileBall A R) (hx : x ∈ a +ᵥ intrinsicInterior ℝ G)
    (hx_pos : x ∈ rayPosSet (⋃ a' ∈ A, a' +ᵥ K) v) :
    x ∈ (⋃ a' ∈ tileBall A (R + 2 * D), a' +ᵥ Convex.supportFaceSet K (-v)) ∩
      rayPosSet (⋃ a' ∈ A, a' +ᵥ K) (-v) := by
  obtain ⟨haA, ha_norm⟩ := haR
  have hxP : x ∈ a +ᵥ K := Set.vadd_set_mono (intrinsicInterior_subset.trans hG.isFace.subset) hx
  obtain ⟨a', ha'A, _, hxa'⟩ :=
    exists_mem_vadd_supportFaceSet_neg_of_frequently hK hKint hAc hAdisj hG hv_norm hv_mem
      haA hx hx_pos
  have ha'R' : ‖a'‖ ≤ R + 2 * D :=
    shift_norm_le_of_mem_vadd_inter hKD hKD ha_norm hxP
      (Set.vadd_set_mono (supportFaceSet_subset K (-v)) hxa')
  refine ⟨Set.mem_iUnion₂.mpr ⟨a', ⟨ha'A, ha'R'⟩, hxa'⟩, ?_⟩
  obtain ⟨r, hr_pos, hstep⟩ := exists_pos_inward_mem_interior_facet hK hKint hG hv_norm hv_mem
    (Set.mem_vadd_set_iff_neg_vadd_mem.mp hx)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • (-v) ∈ ⋃ a' ∈ A, a' +ᵥ K := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
    have hnorm : ‖ε • (-v)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le, norm_neg, hv_norm, mul_one]; exact hεr
    have hinner : ⟪ε • (-v), v⟫ < 0 := by
      rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq, hv_norm, one_pow]
      linarith
    have hmem := interior_subset (hstep (ε • (-v)) hnorm hinner)
    refine Set.mem_iUnion₂.mpr ⟨a, haA, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    convert hmem using 1
    simp only [vadd_eq_add]; abel
  exact hev.frequently

omit [FiniteDimensional ℝ V] in
private lemma not_mem_interior_neg_of_not_mem_rayPosSet
    {K A B : Set V} (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    {v b x : V} (hv_norm : ‖v‖ = 1) (hbB : b ∈ B)
    (hx_bdy : x ∉ rayPosSet (⋃ a ∈ A, a +ᵥ K) v) :
    (-b) +ᵥ x ∉ interior (-K) := by
  intro hint_b
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ((-b) +ᵥ x) hint_b
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • v ∈ ⋃ a ∈ A, a +ᵥ K := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
    have hm : (-b) +ᵥ x + ε • v ∈ -K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le, hv_norm, mul_one]
      exact hεr
    rw [hUeq]
    refine Set.mem_iUnion₂.mpr ⟨b, hbB, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    convert hm using 1
  exact hx_bdy hev.frequently

private lemma minimalFace_isFacet_of_not_interior_and_avoid_low
    {M : Set V} (hM : IsPolytope M) (hMint : (interior M).Nonempty)
    {y : V} (hyM : y ∈ M) (hy_not_int : y ∉ interior M)
    (hnot_le2 : ¬ (affineDim (minimalFace M y) + 2 ≤ Module.finrank ℝ V)) :
    IsFacet M (minimalFace M y) := by
  set H : Set V := minimalFace M y
  have hH_face : IsFace M H := isFace_minimalFace hM hyM
  have hy_riH : y ∈ intrinsicInterior ℝ H := mem_intrinsicInterior_minimalFace hM hyM
  have hH_ne : H ≠ M := by
    intro heq
    have hy_riM : y ∈ intrinsicInterior ℝ M := heq ▸ hy_riH
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hy_riM
    have haff_top : affineSpan ℝ M = ⊤ :=
      hM.convex.interior_nonempty_iff_affineSpan_eq_top.mp hMint
    exact hy_not_int (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hy_riM.right fun z hz ↦ hz (haff_top ▸ AffineSubspace.mem_top ℝ V z)))
  obtain ⟨F₁, hF₁_fac, hHF₁⟩ := exists_isFacet_superset hM hH_face (minimalFace_nonempty M y) hH_ne
  have hdim_M : affineDim M = Module.finrank ℝ V := by
    rw [affineDim_def, ← direction_affineSpan,
      hM.convex.interior_nonempty_iff_affineSpan_eq_top.mp hMint,
      AffineSubspace.direction_top, finrank_top]
  have hdim_F₁ : affineDim F₁ + 1 = Module.finrank ℝ V := by
    have := hF₁_fac.finrank_vectorSpan
    rw [affineDim_def] at hdim_M ⊢; omega
  have hdim_H_le : affineDim H ≤ affineDim F₁ := affineDim_mono hHF₁
  rw [isFacet_iff_finrank_vectorSpan]
  refine ⟨hH_face, minimalFace_nonempty M y, ?_⟩
  rw [affineDim_def] at hdim_M hdim_F₁ hnot_le2
  rw [affineDim_def, affineDim_def] at hdim_H_le
  omega

private lemma mem_rayPosSet_of_neg_normal_facet
    {K A B H : Set V} (hnegK : IsPolytope (-K)) (hnegKint : (interior (-K)).Nonempty)
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    {b x v : V} (hbB : b ∈ B) (hH_fac : IsFacet (-K) H) (hv_norm : ‖v‖ = 1)
    (hv_neg_mem : -v ∈ normalCone (-K) H) (hx_ri : (-b) +ᵥ x ∈ intrinsicInterior ℝ H) :
    x ∈ rayPosSet (⋃ a' ∈ A, a' +ᵥ K) v := by
  obtain ⟨r, hr_pos, hstep⟩ := exists_pos_inward_mem_interior_facet hnegK hnegKint hH_fac
    (by rw [norm_neg, hv_norm]) hv_neg_mem hx_ri
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • v ∈ ⋃ a' ∈ A, a' +ᵥ K := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
    have hnorm : ‖ε • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le, hv_norm, mul_one]; exact hεr
    have hinner : ⟪ε • v, -v⟫ < 0 := by
      rw [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, hv_norm, one_pow]
      linarith
    have hm := interior_subset (hstep (ε • v) hnorm hinner)
    rw [hUeq]
    refine Set.mem_iUnion₂.mpr ⟨b, hbB, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    convert hm using 1; simp only [vadd_eq_add]; abel
  exact hev.frequently

private lemma matched_cover_bdy_ray_inclusion
    {K A B G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G)
    {D R : ℝ} (hKD : K ⊆ Metric.closedBall (0 : V) D)
    {a x : V} (haR : a ∈ tileBall A R) (hx : x ∈ a +ᵥ intrinsicInterior ℝ G)
    (hnotZ₁ : ∀ b ∈ B, ∀ H : Set V, IsFace (-K) H →
      affineDim H + 2 ≤ Module.finrank ℝ V → x ∉ b +ᵥ H)
    (hnotZ₂ : ∀ b ∈ B, ∀ H : Set V, IsFacet (-K) H →
      vectorSpan ℝ G ≠ vectorSpan ℝ H → x ∉ (a +ᵥ G) ∩ (b +ᵥ H))
    (hx_bdy : x ∉ rayPosSet (⋃ a' ∈ A, a' +ᵥ K) v) :
    x ∈ (⋃ b ∈ tileBall B (R + 2 * D), b +ᵥ (-Convex.supportFaceSet K (-v))) ∩
      (rayPosSet (⋃ a' ∈ A, a' +ᵥ K) v)ᶜ := by
  obtain ⟨haA, ha_norm⟩ := haR
  have hnegK : IsPolytope (-K) := isPolytope_neg hK
  have hnegKint : (interior (-K)).Nonempty := interior_neg_nonempty hKint
  have hxG : x ∈ a +ᵥ G := Set.vadd_set_mono intrinsicInterior_subset hx
  have hxP : x ∈ a +ᵥ K := Set.vadd_set_mono hG.isFace.subset hxG
  have hnegKD : -K ⊆ Metric.closedBall (0 : V) D := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKD hy
  obtain ⟨b, hbB, hxb⟩ := Set.mem_iUnion₂.mp (hUeq ▸ Set.mem_iUnion₂.mpr ⟨a, haA, hxP⟩)
  have hbR' : ‖b‖ ≤ R + 2 * D := shift_norm_le_of_mem_vadd_inter hKD hnegKD ha_norm hxP hxb
  let y : V := (-b) +ᵥ x
  have hy_negK : y ∈ -K := Set.mem_vadd_set_iff_neg_vadd_mem.mp hxb
  let H : Set V := minimalFace (-K) y
  have hxbH : x ∈ b +ᵥ H := Set.mem_vadd_set_iff_neg_vadd_mem.mpr (mem_minimalFace (-K) y)
  have hH_fac : IsFacet (-K) H :=
    minimalFace_isFacet_of_not_interior_and_avoid_low hnegK hnegKint hy_negK
      (not_mem_interior_neg_of_not_mem_rayPosSet hUeq hv_norm hbB hx_bdy)
      (fun hle ↦ hnotZ₁ b hbB H (isFace_minimalFace hnegK hy_negK) hle hxbH)
  have hspan_eq : vectorSpan ℝ G = vectorSpan ℝ H :=
    by_contra fun hne ↦ hnotZ₂ b hbB H hH_fac hne ⟨hxG, hxbH⟩
  obtain ⟨w, ⟨hw_norm, hw_mem⟩, -⟩ := hnegK.existsUnique_unit_normal_of_isFacet hnegKint hH_fac
  have hv_orth : v ∈ (vectorSpan ℝ G)ᗮ := normalCone_subset_orthogonal_vectorSpan K G hv_mem
  have hw_orth : w ∈ (vectorSpan ℝ G)ᗮ :=
    hspan_eq ▸ normalCone_subset_orthogonal_vectorSpan (-K) H hw_mem
  rcases eq_or_eq_neg_of_unit_mem_orthogonal_facet hKint hG hv_norm hw_norm hv_orth hw_orth with
      hw_eq | hw_eq
  · rw [hw_eq] at hw_mem
    have hH_eq : H = -Convex.supportFaceSet K (-v) := by
      rw [(hnegK.normalCone_eq_ray_and_supportFaceSet_of_isFacet hnegKint hH_fac
        hv_norm hw_mem).left, supportFaceSet_neg]
    exact ⟨Set.mem_iUnion₂.mpr ⟨b, ⟨hbB, hbR'⟩, hH_eq ▸ hxbH⟩, hx_bdy⟩
  · rw [hw_eq] at hw_mem
    exact (hx_bdy (mem_rayPosSet_of_neg_normal_facet hnegK hnegKint hUeq hbB hH_fac hv_norm
      hw_mem (mem_intrinsicInterior_minimalFace hnegK hy_negK))).elim

private lemma measure_lowFaces_biUnion_zero [MeasurableSpace V] [BorelSpace V]
    {K A : Set V} (hK : IsPolytope K) (hAc : A.Countable) :
    μHE[Module.finrank ℝ V - 1]
      (⋃ a ∈ A, ⋃ H ∈ {H : Set V | IsFace K H ∧ affineDim H + 2 ≤ Module.finrank ℝ V},
        a +ᵥ H) = 0 := by
  let Flow : Set (Set V) := {H : Set V | IsFace K H ∧ affineDim H + 2 ≤ Module.finrank ℝ V}
  have hFlow_sub : Flow ⊆ {Q : Set V | IsFace K Q} := fun _ h ↦ h.left
  have hFlow_c : Flow.Countable := (hK.finite_faces.subset hFlow_sub).countable
  refine (measure_biUnion_null_iff hAc).mpr fun a _ ↦
    (measure_biUnion_null_iff hFlow_c).mpr fun H ⟨hHface, hHdim⟩ ↦ ?_
  rw [measure_vadd]
  exact euclideanHausdorffMeasure_eq_zero_of_isCompact_of_finrank_lt (hHface.isCompact hK.isCompact)
    (by rw [affineDim_def] at hHdim; omega)

private lemma measure_transverseFacets_biUnion_zero [MeasurableSpace V] [BorelSpace V]
    {K A B : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable) (hBc : B.Countable) :
    μHE[Module.finrank ℝ V - 1]
      (⋃ a ∈ A, ⋃ b ∈ B, ⋃ H₁ ∈ {H | IsFacet K H}, ⋃ H₂ ∈ {H | IsFacet (-K) H},
        if vectorSpan ℝ H₁ = vectorSpan ℝ H₂ then ∅ else (a +ᵥ H₁) ∩ (b +ᵥ H₂)) = 0 := by
  have hnegK : IsPolytope (-K) := isPolytope_neg hK
  have hnegKint : (interior (-K)).Nonempty := interior_neg_nonempty hKint
  have hdim_K : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ V := by
    rw [← direction_affineSpan, hK.convex.interior_nonempty_iff_affineSpan_eq_top.mp hKint,
      AffineSubspace.direction_top, finrank_top]
  have hdim_negK : Module.finrank ℝ (vectorSpan ℝ (-K)) = Module.finrank ℝ V := by
    rw [← direction_affineSpan, hnegK.convex.interior_nonempty_iff_affineSpan_eq_top.mp hnegKint,
      AffineSubspace.direction_top, finrank_top]
  refine (measure_biUnion_null_iff hAc).mpr fun a _ ↦
    (measure_biUnion_null_iff hBc).mpr fun b _ ↦
    (measure_biUnion_null_iff hK.finite_facets.countable).mpr fun H₁ hH₁ ↦
    (measure_biUnion_null_iff hnegK.finite_facets.countable).mpr fun H₂ hH₂ ↦ ?_
  by_cases hsp : vectorSpan ℝ H₁ = vectorSpan ℝ H₂
  · simp [hsp]
  · simp only [hsp, ↓reduceIte]
    have hdim₁ : Module.finrank ℝ (vectorSpan ℝ (a +ᵥ H₁)) = Module.finrank ℝ V - 1 := by
      rw [vectorSpan_vadd]; have := hH₁.finrank_vectorSpan; omega
    have hdim₂ : Module.finrank ℝ (vectorSpan ℝ (b +ᵥ H₂)) = Module.finrank ℝ V - 1 := by
      rw [vectorSpan_vadd]; have := hH₂.finrank_vectorSpan; omega
    have hne' : vectorSpan ℝ (a +ᵥ H₁) ≠ vectorSpan ℝ (b +ᵥ H₂) := by
      rwa [vectorSpan_vadd, vectorSpan_vadd]
    exact euclideanHausdorffMeasure_inter_eq_zero_of_vectorSpan_ne
      ((hH₁.isFace.isCompact hK.isCompact).vadd a)
      ((hH₂.isFace.isCompact hnegK.isCompact).vadd b) hdim₁ hdim₂ hne'

private lemma tileBall_facet_ri_measure_eq [MeasurableSpace V] [BorelSpace V]
    {K A G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hG : IsFacet K G) (R : ℝ) :
    μHE[Module.finrank ℝ V - 1] (⋃ a ∈ tileBall A R, a +ᵥ intrinsicInterior ℝ G) =
      ((tileBall A R).ncard : ℝ≥0∞) * μHE[Module.finrank ℝ V - 1] G := by
  have hfin : (tileBall A R).Finite :=
    finite_tileBall_of_disjoint_interior hK.isCompact hKint hAc hAdisj R
  have hrew : (⋃ a ∈ tileBall A R, a +ᵥ intrinsicInterior ℝ G) =
      ⋃ a ∈ hfin.toFinset, a +ᵥ intrinsicInterior ℝ G := by
    ext z; simp only [Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
  rw [hrew, measure_biUnion_finset
    (fun a₁ ha₁ a₂ ha₂ hne ↦ pairwise_disjoint_vadd_intrinsicInterior_facet hK hKint hAdisj hG
      a₁ (hfin.mem_toFinset.mp ha₁).left a₂ (hfin.mem_toFinset.mp ha₂).left hne)
    (fun a _ ↦ (Homeomorph.addLeft a).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_intrinsicInterior G))]
  have hterm (a : V) :
      μHE[Module.finrank ℝ V - 1] (a +ᵥ intrinsicInterior ℝ G) = μHE[Module.finrank ℝ V - 1] G := by
    rw [measure_vadd, euclideanHausdorffMeasure_intrinsicInterior_facet_eq hK hKint hG]
  simp_rw [hterm]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]

private lemma tileBall_vadd_measure_le [MeasurableSpace V] [BorelSpace V]
    {K A S : Set V} (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (R : ℝ) :
    μHE[Module.finrank ℝ V - 1] (⋃ a ∈ tileBall A R, a +ᵥ S) ≤
      ((tileBall A R).ncard : ℝ≥0∞) * μHE[Module.finrank ℝ V - 1] S := by
  have hfin : (tileBall A R).Finite :=
    finite_tileBall_of_disjoint_interior hKcomp hKint hAc hAdisj R
  have hrew : (⋃ a ∈ tileBall A R, a +ᵥ S) = ⋃ a ∈ hfin.toFinset, a +ᵥ S := by
    ext z; simp only [Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
  rw [hrew]
  refine (measure_biUnion_finset_le hfin.toFinset _).trans_eq ?_
  simp_rw [measure_vadd]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]

private lemma matched_cover_one_side_measure_le [MeasurableSpace V] [BorelSpace V]
    {K A B G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable) (hBc : B.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G)
    {D : ℝ} (hKD : K ⊆ Metric.closedBall (0 : V) D) (R : ℝ) :
    let U := ⋃ a ∈ A, a +ᵥ K
    let G' := Convex.supportFaceSet K (-v)
    μHE[Module.finrank ℝ V - 1] ((⋃ a ∈ tileBall A R, a +ᵥ intrinsicInterior ℝ G) ∩ rayPosSet U v) ≤
      μHE[Module.finrank ℝ V - 1]
        ((⋃ a ∈ tileBall A (R + 2 * D), a +ᵥ G') ∩ rayPosSet U (-v)) ∧
    μHE[Module.finrank ℝ V - 1]
        ((⋃ a ∈ tileBall A R, a +ᵥ intrinsicInterior ℝ G) ∩ (rayPosSet U v)ᶜ) ≤
      μHE[Module.finrank ℝ V - 1]
        ((⋃ b ∈ tileBall B (R + 2 * D), b +ᵥ (-G')) ∩ (rayPosSet U v)ᶜ) := by
  intro U G'
  let Z₁ : Set V := ⋃ b ∈ B,
    ⋃ H ∈ {H : Set V | IsFace (-K) H ∧ affineDim H + 2 ≤ Module.finrank ℝ V}, b +ᵥ H
  let Z₂ : Set V := ⋃ a ∈ A, ⋃ b ∈ B, ⋃ H₁ ∈ {H | IsFacet K H}, ⋃ H₂ ∈ {H | IsFacet (-K) H},
    if vectorSpan ℝ H₁ = vectorSpan ℝ H₂ then ∅ else (a +ᵥ H₁) ∩ (b +ᵥ H₂)
  have hZ_zero : μHE[Module.finrank ℝ V - 1] (Z₁ ∪ Z₂) = 0 :=
    measure_union_null (measure_lowFaces_biUnion_zero (isPolytope_neg hK) hBc)
      (measure_transverseFacets_biUnion_zero hK hKint hAc hBc)
  refine ⟨?_, ?_⟩
  · rw [← measure_sdiff_null hZ_zero]
    refine measure_mono fun x ⟨⟨hxAG, hxpos⟩, _⟩ ↦ ?_
    obtain ⟨a, haR, hxa⟩ := Set.mem_iUnion₂.mp hxAG
    exact matched_cover_pos_ray_inclusion hK hKint hAc hAdisj hG hv_norm hv_mem hKD haR hxa hxpos
  · rw [← measure_sdiff_null hZ_zero]
    refine measure_mono fun x ⟨⟨hxAG, hxbdy⟩, hxZ⟩ ↦ ?_
    obtain ⟨a, haR, hxa⟩ := Set.mem_iUnion₂.mp hxAG
    exact matched_cover_bdy_ray_inclusion hK hKint hUeq hG hv_norm hv_mem hKD haR hxa
      (fun b hbB H hH hdim hxbH ↦ hxZ (Or.inl (Set.mem_iUnion₂.mpr
        ⟨b, hbB, Set.mem_iUnion₂.mpr ⟨H, ⟨hH, hdim⟩, hxbH⟩⟩)))
      (fun b hbB H hH hne hmem ↦ hxZ (Or.inr (Set.mem_iUnion₂.mpr
        ⟨a, haR.left, Set.mem_iUnion₂.mpr ⟨b, hbB, Set.mem_iUnion₂.mpr
          ⟨G, hG, Set.mem_iUnion₂.mpr ⟨H, hH, by simp [hne, hmem]⟩⟩⟩⟩)))
      hxbdy

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma measure_add_le_of_four_split [MeasurableSpace V]
    {μ : Measure V} {AG BG AG' BG' Spos Sneg : Set V}
    (hSpos : MeasurableSet Spos) (hSneg : MeasurableSet Sneg)
    (hm1 : μ (AG ∩ Spos) ≤ μ (AG' ∩ Sneg)) (hm2 : μ (AG ∩ Sposᶜ) ≤ μ (BG' ∩ Sposᶜ))
    (hm3 : μ (BG ∩ Sneg) ≤ μ (BG' ∩ Spos)) (hm4 : μ (BG ∩ Snegᶜ) ≤ μ (AG' ∩ Snegᶜ)) :
    μ AG + μ BG ≤ μ AG' + μ BG' := by
  have hsplit (S T : Set V) (hT : MeasurableSet T) : μ S = μ (S ∩ T) + μ (S ∩ Tᶜ) := by
    rw [← Set.sdiff_eq, measure_inter_add_sdiff S hT]
  calc μ AG + μ BG
      = (μ (AG ∩ Spos) + μ (AG ∩ Sposᶜ)) + (μ (BG ∩ Sneg) + μ (BG ∩ Snegᶜ)) := by
          rw [hsplit AG _ hSpos, hsplit BG _ hSneg]
    _ ≤ (μ (AG' ∩ Sneg) + μ (BG' ∩ Sposᶜ)) + (μ (BG' ∩ Spos) + μ (AG' ∩ Snegᶜ)) :=
          add_le_add (add_le_add hm1 hm2) (add_le_add hm3 hm4)
    _ = (μ (AG' ∩ Sneg) + μ (AG' ∩ Snegᶜ)) + (μ (BG' ∩ Spos) + μ (BG' ∩ Sposᶜ)) := by ring
    _ = μ AG' + μ BG' := by rw [← hsplit AG' _ hSneg, ← hsplit BG' _ hSpos]

private lemma matched_cover_step_ineq [MeasurableSpace V] [BorelSpace V]
    {K A B G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable) (hBc : B.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hBdisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))))
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G)
    {D : ℝ} (hKD : K ⊆ Metric.closedBall (0 : V) D) (R : ℝ) :
    (((tileBall A R).ncard + (tileBall B R).ncard : ℕ) : ℝ) *
        (μHE[Module.finrank ℝ V - 1]).real G ≤
      (((tileBall A (R + 2 * D)).ncard + (tileBall B (R + 2 * D)).ncard : ℕ) : ℝ) *
        (μHE[Module.finrank ℝ V - 1]).real (Convex.supportFaceSet K (-v)) := by
  let n := Module.finrank ℝ V
  let U := ⋃ a ∈ A, a +ᵥ K
  let G' := Convex.supportFaceSet K (-v)
  have hnegK : IsPolytope (-K) := isPolytope_neg hK
  have hnegKint : (interior (-K)).Nonempty := interior_neg_nonempty hKint
  have hnegG : IsFacet (-K) (-G) := isFacet_neg_iff.mpr hG
  have hv_neg_norm : ‖-v‖ = 1 := by rw [norm_neg, hv_norm]
  have hv_neg_mem : -v ∈ normalCone (-K) (-G) := by
    rw [normalCone_neg]; exact Set.neg_mem_neg.mpr hv_mem
  have hnegKD : -K ⊆ Metric.closedBall (0 : V) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKD hp
  obtain ⟨hm1, hm2⟩ := matched_cover_one_side_measure_le hK hKint hAc hBc hAdisj hUeq hG
    hv_norm hv_mem hKD R
  obtain ⟨hm3, hm4⟩ := matched_cover_one_side_measure_le hnegK hnegKint hBc hAc hBdisj
    (by simpa only [neg_neg] using hUeq.symm) hnegG hv_neg_norm hv_neg_mem hnegKD R
  rw [← hUeq, neg_neg, supportFaceSet_neg] at hm3 hm4
  rw [neg_neg] at hm4
  have hneg_meas (S : Set V) : μHE[n - 1] (-S) = μHE[n - 1] S := by
    simpa [Set.image_neg_eq_neg] using
      (LinearIsometryEquiv.neg (R := ℝ) (E := V)).isometry.euclideanHausdorffMeasure_image
        (d := n - 1) S
  have hAG_val := tileBall_facet_ri_measure_eq hK hKint hAc hAdisj hG R
  have hBG_val := hneg_meas G ▸ tileBall_facet_ri_measure_eq hnegK hnegKint hBc hBdisj hnegG R
  have hAG'_le := tileBall_vadd_measure_le (S := G') hK.isCompact hKint hAc hAdisj (R + 2 * D)
  have hBG'_le := hneg_meas G' ▸
    tileBall_vadd_measure_le (S := -G') hnegK.isCompact hnegKint hBc hBdisj (R + 2 * D)
  have hsum_enn : (((tileBall A R).ncard + (tileBall B R).ncard : ℕ) : ℝ≥0∞) * μHE[n - 1] G ≤
      (((tileBall A (R + 2 * D)).ncard + (tileBall B (R + 2 * D)).ncard : ℕ) : ℝ≥0∞) *
        μHE[n - 1] G' := by
    calc _ = μHE[n - 1] (⋃ a ∈ tileBall A R, a +ᵥ intrinsicInterior ℝ G) +
              μHE[n - 1] (⋃ b ∈ tileBall B R, b +ᵥ intrinsicInterior ℝ (-G)) := by
            rw [Nat.cast_add, add_mul, hAG_val, hBG_val]
      _ ≤ μHE[n - 1] (⋃ a ∈ tileBall A (R + 2 * D), a +ᵥ G') +
            μHE[n - 1] (⋃ b ∈ tileBall B (R + 2 * D), b +ᵥ (-G')) :=
          measure_add_le_of_four_split
            (measurableSet_rayPosSet hK.convex hK.isCompact hKint hAc hAdisj hv_norm)
            (measurableSet_rayPosSet hK.convex hK.isCompact hKint hAc hAdisj hv_neg_norm)
            hm1 hm2 hm3 hm4
      _ ≤ _ := by rw [Nat.cast_add, add_mul]; exact add_le_add hAG'_le hBG'_le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (euclideanHausdorffMeasure_supportFaceSet_lt_top hK.isCompact hv_neg_norm).ne) hsum_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    at hreal

private lemma tileBall_ncard_mul_toReal_le_ball [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ] {K T₀ : Set V} {R D : ℝ} (hRD_nn : 0 ≤ R + D)
    (hle : ((tileBall T₀ R).ncard : ℝ≥0∞) * μ K ≤ μ (Metric.closedBall (0 : V) (R + D))) :
    ((tileBall T₀ R).ncard : ℝ) * (μ K).toReal ≤
      (R + D) ^ Module.finrank ℝ V * (μ (Metric.ball (0 : V) 1)).toReal := by
  rw [Measure.addHaar_closedBall μ 0 hRD_nn] at hle
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hRD_nn _)] at hr

private lemma tileBall_ncard_add_le_poly [MeasurableSpace V] [BorelSpace V]
    {K A B : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable) (hBc : B.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hBdisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))))
    {D : ℝ} (hD_pos : 0 < D) (hKD : K ⊆ Metric.closedBall (0 : V) D) :
    ∃ C : ℝ, ∀ k : ℕ,
      (((tileBall A ((k : ℝ) * (2 * D))).ncard +
        (tileBall B ((k : ℝ) * (2 * D))).ncard : ℕ) : ℝ) ≤
        C * ((k : ℝ) + 1) ^ (Module.finrank ℝ V) := by
  let n := Module.finrank ℝ V
  let μ : Measure V := (Module.finBasis ℝ V).addHaar
  have hnegK : IsPolytope (-K) := isPolytope_neg hK
  have hnegKint : (interior (-K)).Nonempty := interior_neg_nonempty hKint
  have hnegKD : -K ⊆ Metric.closedBall (0 : V) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKD hp
  have hKpos : 0 < (μ K).toReal :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos μ hKint).trans_le (measure_mono interior_subset)).ne'
      hK.isCompact.measure_lt_top.ne
  have hnegK_eq : μ (-K) = μ K := by
    have hsm : -K = (-1 : ℝ) • K := by ext x; simp
    rw [hsm, Measure.addHaar_smul]; simp
  have hBpos : 0 < (μ (Metric.ball (0 : V) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨2 * ((2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal) / (μ K).toReal, fun k ↦ ?_⟩
  let R : ℝ := (k : ℝ) * (2 * D)
  have hRD_nn : 0 ≤ R + D := by dsimp [R]; positivity
  have hA_real := tileBall_ncard_mul_toReal_le_ball μ hRD_nn
    (ncard_tileBall_mul_addHaar_le μ hK.convex hK.isCompact hKint hAc hAdisj hKD R)
  have hB_real := tileBall_ncard_mul_toReal_le_ball μ hRD_nn
    (hnegK_eq ▸ ncard_tileBall_mul_addHaar_le μ hnegK.convex hnegK.isCompact
      hnegKint hBc hBdisj hnegKD R)
  have hpow_le : (R + D) ^ n ≤ ((k : ℝ) + 1) ^ n * (2 * D) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hRD_nn (by dsimp [R]; linarith) n
  have hsum_real :
      (((tileBall A R).ncard + (tileBall B R).ncard : ℕ) : ℝ) * (μ K).toReal ≤
        2 * (((k : ℝ) + 1) ^ n * (2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal) := by
    rw [Nat.cast_add, add_mul]
    have hmul := mul_le_mul_of_nonneg_right hpow_le hBpos.le
    linarith
  have hrew : 2 * ((2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal) / (μ K).toReal *
        ((k : ℝ) + 1) ^ n =
      (2 * (((k : ℝ) + 1) ^ n * (2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal)) /
        (μ K).toReal := by ring
  rw [hrew]
  exact (le_div_iff₀ hKpos).mpr hsum_real

private lemma matched_cover_facet_area_le [MeasurableSpace V] [BorelSpace V]
    {K A B G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable) (hBc : B.Countable) (h0A : (0 : V) ∈ A)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hBdisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))))
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G) :
    (μHE[Module.finrank ℝ V - 1]).real G ≤
      (μHE[Module.finrank ℝ V - 1]).real (Convex.supportFaceSet K (-v)) := by
  let n := Module.finrank ℝ V
  let G' := Convex.supportFaceSet K (-v)
  obtain ⟨D, hD_pos, hD⟩ := hK.isCompact.isBounded.exists_pos_norm_le
  have hKD : K ⊆ Metric.closedBall (0 : V) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD p hp
  let f : ℕ → ℝ := fun k ↦
    (((tileBall A ((k : ℝ) * (2 * D))).ncard + (tileBall B ((k : ℝ) * (2 * D))).ncard : ℕ) : ℝ)
  have hf1 : ∀ k : ℕ, 1 ≤ f k := fun k ↦ by
    have hfinA := finite_tileBall_of_disjoint_interior hK.isCompact hKint hAc hAdisj
      ((k : ℝ) * (2 * D))
    have h0mem : (0 : V) ∈ tileBall A ((k : ℝ) * (2 * D)) :=
      ⟨h0A, by simp only [norm_zero]; positivity⟩
    have hpos : 1 ≤ (tileBall A ((k : ℝ) * (2 * D))).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos hfinA).mpr ⟨0, h0mem⟩)
    dsimp [f]; exact_mod_cast le_trans hpos (Nat.le_add_right _ _)
  obtain ⟨C, hfpoly⟩ :=
    tileBall_ncard_add_le_poly hK hKint hAc hBc hAdisj hBdisj hD_pos hKD
  have hstep : ∀ k : ℕ, f k * (μHE[n - 1]).real G ≤ f (k + 1) * (μHE[n - 1]).real G' := fun k ↦ by
    have hk := matched_cover_step_ineq hK hKint hAc hBc hAdisj hBdisj hUeq hG hv_norm hv_mem hKD
      ((k : ℝ) * (2 * D))
    have hrew : (k : ℝ) * (2 * D) + 2 * D = ((k + 1 : ℕ) : ℝ) * (2 * D) := by push_cast; ring
    rwa [hrew] at hk
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hG'0 : (μHE[n - 1]).real G' = 0
  · obtain ⟨k, _⟩ := exists_ratio_le_of_poly_growth hf1 hfpoly zero_lt_one
    have hk_step := hstep k
    rw [hG'0, mul_zero] at hk_step
    have hG0 := nonpos_of_mul_nonpos_right hk_step (lt_of_lt_of_le zero_lt_one (hf1 k))
    linarith
  · have hG'_pos : 0 < (μHE[n - 1]).real G' :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hG'0)
    obtain ⟨k, hk⟩ := exists_ratio_le_of_poly_growth hf1 hfpoly (div_pos hδ hG'_pos)
    have hfk_pos : 0 < f k := lt_of_lt_of_le zero_lt_one (hf1 k)
    have hchain : f k * (μHE[n - 1]).real G ≤ f k * ((1 + δ / (μHE[n - 1]).real G') *
        (μHE[n - 1]).real G') := by
      calc f k * (μHE[n - 1]).real G ≤ f (k + 1) * (μHE[n - 1]).real G' := hstep k
        _ ≤ ((1 + δ / (μHE[n - 1]).real G') * f k) * (μHE[n - 1]).real G' :=
              mul_le_mul_of_nonneg_right hk hG'_pos.le
        _ = f k * ((1 + δ / (μHE[n - 1]).real G') * (μHE[n - 1]).real G') := by ring
    have hdiv := le_of_mul_le_mul_left hchain hfk_pos
    have hsimp : (1 + δ / (μHE[n - 1]).real G') * (μHE[n - 1]).real G' =
        (μHE[n - 1]).real G' + δ := by field_simp [hG'_pos.ne']
    linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma disjoint_interior_vadd_shifts_set {K T : Set V}
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ K)) (interior (t₂ +ᵥ K)))
    (v : V) :
    ∀ t₁ ∈ v +ᵥ T, ∀ t₂ ∈ v +ᵥ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ K)) (interior (t₂ +ᵥ K)) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
  have hne' : t₁ ≠ t₂ := fun heq ↦ hne (heq ▸ rfl)
  rw [vadd_assoc, vadd_assoc, interior_vadd_set v, interior_vadd_set v, Set.disjoint_left]
  rintro _ ⟨y, hy₁, rfl⟩ ⟨z, hz₂, heq⟩
  have hyz : z = y := by simpa [vadd_eq_add] using heq
  exact Set.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne') hy₁ (hyz ▸ hz₂)

/-- **Matched opposite-tile cover theorem**: if `K ⊆ V` is a full-dimensional convex polytope and
countable interior-disjoint packings `{a +ᵥ K | a ∈ A₀}` (nonempty) and `{b +ᵥ (-K) | b ∈ B₀}`
cover the same subset of `V`, then `K` is centrally symmetric. -/
theorem isCentrallySymmetric_of_matched_opposite_cover
    {K A₀ B₀ : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A₀.Countable) (hBc : B₀.Countable) (hAne : A₀.Nonempty)
    (hAdisj : ∀ a₁ ∈ A₀, ∀ a₂ ∈ A₀, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hBdisj : ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))))
    (hUeq : (⋃ a ∈ A₀, a +ᵥ K) = (⋃ b ∈ B₀, b +ᵥ (-K))) :
    PaperLib.Convex.IsCentrallySymmetric K := by
  by_cases hdim1 : Module.finrank ℝ V ≤ 1
  · have haff : affineDim K ≤ 1 := by
      rw [affineDim_def]; exact (Submodule.finrank_le _).trans hdim1
    exact PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one hK.convex hK.isCompact
      (hKint.mono interior_subset) haff
  obtain ⟨a₀, ha₀⟩ := hAne
  let A : Set V := (-a₀) +ᵥ A₀
  let B : Set V := (-a₀) +ᵥ B₀
  have h0A : (0 : V) ∈ A := ⟨a₀, ha₀, neg_add_cancel a₀⟩
  have hAc' : A.Countable := hAc.image ((-a₀) +ᵥ ·)
  have hBc' : B.Countable := hBc.image ((-a₀) +ᵥ ·)
  have hAdisj' := disjoint_interior_vadd_shifts_set hAdisj (-a₀)
  have hBdisj' := disjoint_interior_vadd_shifts_set hBdisj (-a₀)
  have hUeq' : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)) := by
    have hsh (S T : Set V) : (⋃ t ∈ (-a₀) +ᵥ T, t +ᵥ S) = (-a₀) +ᵥ (⋃ t ∈ T, t +ᵥ S) := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, y, hy, hxy⟩ ↦ ⟨t + y, ⟨t, ht, y, hy, rfl⟩, by rw [← hxy]; abel⟩,
        fun ⟨_, ⟨t, ht, y, hy, rfl⟩, hxy⟩ ↦ ⟨-a₀ + t, ⟨t, ht, rfl⟩, y, hy, by rw [← hxy]; abel⟩⟩
    rw [hsh, hsh, hUeq]
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  refine PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq hK hKint
    fun G hG v hv_norm hv_mem ↦ ?_
  have hle₁ := matched_cover_facet_area_le hK hKint hAc' hBc' h0A hAdisj' hBdisj' hUeq'
    hG hv_norm hv_mem
  have hG_pos : 0 < (μHE[Module.finrank ℝ V - 1]).real G :=
    ENNReal.toReal_pos
      (PaperLib.Convex.euclideanHausdorffMeasure_facet_pos hK hKint hG).ne'
      (PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top hK hKint hG).ne
  have hG'_pos : 0 < μHE[Module.finrank ℝ V - 1] (Convex.supportFaceSet K (-v)) :=
    (ENNReal.toReal_pos_iff.mp (hG_pos.trans_le hle₁)).left
  have hv_neg_norm : ‖-v‖ = 1 := by rw [norm_neg, hv_norm]
  have hG'_fac : IsFacet K (Convex.supportFaceSet K (-v)) :=
    PaperLib.Convex.isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos (by omega) hK hKint
      hv_neg_norm hG'_pos
  have hle₂ := matched_cover_facet_area_le hK hKint hAc' hBc' h0A hAdisj' hBdisj' hUeq'
    hG'_fac hv_neg_norm (by rw [mem_normalCone_iff])
  have hG_supp := (hK.normalCone_eq_ray_and_supportFaceSet_of_isFacet hKint hG hv_norm hv_mem).left
  rw [neg_neg, ← hG_supp] at hle₂
  exact le_antisymm hle₂ hle₁

end MatchedOppositeCover

/-! ### 4. Central Symmetry of Every Facet of a Convex Translational Tile -/

section FacetSymmetryTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma facet_orth_preimage_isPolytope
    {P F : Set E} (hP : IsPolytope P) (hF : IsFacet P F)
    {u : E} (hu_norm : ‖u‖ = 1) {hF_val : ℝ} (hF_inner : ∀ x ∈ F, ⟪x, u⟫ = hF_val) :
    let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ hF_val • u + (w : E)
    φ '' (φ ⁻¹' F) = F ∧ IsPolytope (φ ⁻¹' F) := by
  classical
  intro φ
  let V := (ℝ ∙ u)ᗮ
  let ψ : V →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.constVAdd ℝ E (hF_val • u)).toAffineIsometry.comp
      V.subtypeₗᵢ.toAffineIsometry
  have hψ_eq : ⇑ψ = φ := funext fun w ↦ by simp [ψ, φ, vadd_eq_add]
  have hφ_inj : Function.Injective φ := fun _ _ heq ↦ Subtype.ext (add_left_cancel heq)
  have hφK : φ '' (φ ⁻¹' F) = F := by
    ext x
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ?_⟩
    have hx_orth : x - hF_val • u ∈ V := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner x hx]
      ring
    exact ⟨⟨x - hF_val • u, hx_orth⟩, by simpa [φ] using hx, by simp [φ]⟩
  refine ⟨hφK, ?_⟩
  obtain ⟨S, hSF⟩ := hP.of_isFace hF.isFace
  have hSsub : (S : Set E) ⊆ F := hSF ▸ subset_convexHull ℝ (S : Set E)
  have hSorth (s : S) : s.val - hF_val • u ∈ V := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner s.val (hSsub s.property)]
    ring
  let S₀ : Finset V := Finset.univ.image (fun s : S ↦ (⟨s.val - hF_val • u, hSorth s⟩ : V))
  refine ⟨S₀, ?_⟩
  have himg_S₀ : ψ.toAffineMap '' (S₀ : Set V) = (S : Set E) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      have hval : ψ.toAffineMap ⟨s.val - hF_val • u, hSorth s⟩ = s.val := by
        simp [ψ, vadd_eq_add]
      rw [hval]; exact s.property
    · intro hxS
      exact ⟨⟨x - hF_val • u, hSorth ⟨x, hxS⟩⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, rfl⟩),
        by simp [ψ, vadd_eq_add]⟩
  have himg_hull : φ '' convexHull ℝ (S₀ : Set V) = F := by
    have h1 : φ '' convexHull ℝ (S₀ : Set V) = ψ.toAffineMap '' convexHull ℝ (S₀ : Set V) := by
      rw [← hψ_eq]; rfl
    rw [h1, AffineMap.image_convexHull, himg_S₀, hSF]
  ext w
  rw [← hφ_inj.mem_set_image, himg_hull]
  rfl

private lemma facet_orth_preimage_interior_and_ri
    {P F : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hF : IsFacet P F)
    {u : E} (hu_norm : ‖u‖ = 1) {hF_val : ℝ}
    (hφK : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) ''
      ((fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) ⁻¹' F) = F)
    (hK_poly : IsPolytope ((fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) ⁻¹' F)) :
    let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ hF_val • u + (w : E)
    (interior (φ ⁻¹' F)).Nonempty ∧ φ '' interior (φ ⁻¹' F) = intrinsicInterior ℝ F := by
  intro φ
  let V := (ℝ ∙ u)ᗮ
  let K : Set V := φ ⁻¹' F
  let ψ : V →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.constVAdd ℝ E (hF_val • u)).toAffineIsometry.comp
      V.subtypeₗᵢ.toAffineIsometry
  have hψ_eq : ⇑ψ = φ := funext fun w ↦ by simp [ψ, φ, vadd_eq_add]
  have hdim_F : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ E - 1 := by
    have hfac := hF.finrank_vectorSpan
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [← direction_affineSpan, hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp hPint,
        AffineSubspace.direction_top, finrank_top]
    omega
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  have hfin_V : Module.finrank ℝ V = Module.finrank ℝ E - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at h1; dsimp only [V]; omega
  have hmap_span : (vectorSpan ℝ K).map V.subtype = vectorSpan ℝ F := by
    have himgψ : ψ.toAffineMap '' K = F := by
      have hcoe : (⇑ψ.toAffineMap : V → E) = φ := hψ_eq
      rw [hcoe]
      exact hφK
    rw [← direction_affineSpan, ← direction_affineSpan, ← himgψ, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
    rfl
  have hfin_K : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ V := by
    rw [← Submodule.finrank_map_subtype_eq V (vectorSpan ℝ K), hmap_span, hdim_F, hfin_V]
  have hKne : K.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hF.nonempty
    obtain ⟨w, hw, _⟩ := hφK.symm ▸ hy₀
    exact ⟨w, hw⟩
  have haff_top : affineSpan ℝ K = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hKne.mono (subset_affineSpan ℝ K))).mp
        (by rw [direction_affineSpan]; exact Submodule.eq_top_of_finrank_eq hfin_K)
  have hK_int : (interior K).Nonempty :=
    hK_poly.convex.interior_nonempty_iff_affineSpan_eq_top.mpr haff_top
  have hri_K : intrinsicInterior ℝ K = interior K := by
    ext w
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
    simp [haff_top]
  refine ⟨hK_int, ?_⟩
  have himgψ : ψ '' K = F := by rwa [hψ_eq]
  rw [← hri_K, ← hψ_eq, ← AffineIsometry.intrinsicInterior_image, himgψ]

omit [FiniteDimensional ℝ E] in
private lemma facet_orth_embed_vadd_and_neg {u : E} (hF_val : ℝ) :
    let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ hF_val • u + (w : E)
    (∀ (a : (ℝ ∙ u)ᗮ) (S : Set (ℝ ∙ u)ᗮ), φ '' (a +ᵥ S) = (a : E) +ᵥ (φ '' S)) ∧
    (∀ (b : (ℝ ∙ u)ᗮ) (S : Set (ℝ ∙ u)ᗮ),
      φ '' (b +ᵥ (-S)) = ((b : E) + (2 * hF_val) • u) +ᵥ (-(φ '' S))) := by
  intro φ
  refine ⟨fun a S ↦ ?_, fun b S ↦ ?_⟩
  · ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨φ w, ⟨w, hw, rfl⟩, by simp only [φ, Submodule.coe_add]; abel⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨a + w, ⟨w, hw, rfl⟩, by simp only [φ, Submodule.coe_add]; abel⟩
  · ext x
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_neg, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨-φ (-w), ⟨-w, hw, (neg_neg _).symm⟩, ?_⟩
      simp only [φ, Submodule.coe_add, Submodule.coe_neg]; rw [two_mul, add_smul]; abel
    · rintro ⟨z, ⟨w, hw, hneg⟩, rfl⟩
      have hz : z = -φ w := neg_eq_iff_eq_neg.mp hneg.symm
      refine ⟨b + (-w), ⟨-w, by simpa using hw, rfl⟩, ?_⟩
      rw [hz]; simp only [φ, Submodule.coe_add, Submodule.coe_neg]; rw [two_mul, add_smul]; abel

private lemma facet_orth_union_subset_opposite
    {P T' F : Set E} (hT' : IsTranslationalTilingData P T') (hP : IsPolytope P)
    (hF : IsFacet P F) {u : E} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ normalCone P F)
    {hF_val : ℝ} (hnegF_supp : -F = Convex.supportFaceSet P (-u))
    (hnegF_inner : ∀ x ∈ -F, ⟪x, u⟫ = -hF_val)
    {K : Set (ℝ ∙ u)ᗮ} (hK_poly : IsPolytope K) (hK_int : (interior K).Nonempty)
    (hφK : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) '' K = F)
    (hφ_ri : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) '' interior K = intrinsicInterior ℝ F)
    (hUB_cl : IsClosed (⋃ b ∈ {b : (ℝ ∙ u)ᗮ | (b : E) + (2 * hF_val) • u ∈ T'}, b +ᵥ (-K))) :
    (⋃ a ∈ {a : (ℝ ∙ u)ᗮ | (a : E) ∈ T'}, a +ᵥ K) ⊆
      ⋃ b ∈ {b : (ℝ ∙ u)ᗮ | (b : E) + (2 * hF_val) • u ∈ T'}, b +ᵥ (-K) := by
  let V := (ℝ ∙ u)ᗮ
  let φ : V → E := fun w ↦ hF_val • u + (w : E)
  have hφ_inj : Function.Injective φ := fun _ _ heq ↦ Subtype.ext (add_left_cancel heq)
  obtain ⟨hφ_vadd, hφ_neg⟩ := facet_orth_embed_vadd_and_neg (u := u) hF_val
  have hcl_K : closure (interior K) = K := by
    rw [hK_poly.convex.closure_interior_eq_closure_of_nonempty_interior hK_int,
      hK_poly.isCompact.isClosed.closure_eq]
  refine Set.iUnion₂_subset fun a haA ↦ ?_
  have hsub_int : a +ᵥ interior K ⊆
      ⋃ b ∈ {b : V | (b : E) + (2 * hF_val) • u ∈ T'}, b +ᵥ (-K) := by
    intro w hw
    have hφw : φ w ∈ (a : E) +ᵥ intrinsicInterior ℝ F := by
      rw [← hφ_ri, ← hφ_vadd]; exact ⟨w, hw, rfl⟩
    obtain ⟨s, hsT', _, hxs⟩ :=
      exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri hT' hP hF hu_norm hu_mem haA hφw
    rw [← hnegF_supp] at hxs
    have hφw_u : ⟪φ w, u⟫ = hF_val := by
      have hw_orth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
      simp [φ, inner_add_left, real_inner_smul_left, hu_norm, hw_orth]
    have hs_u : ⟪s, u⟫ = 2 * hF_val := by
      have h1 := hnegF_inner ((-s) +ᵥ φ w) (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxs)
      rw [vadd_eq_add, inner_add_left, inner_neg_left, hφw_u] at h1; linarith
    have hb_orth : s - (2 * hF_val) • u ∈ V := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hs_u]; ring
    let b : V := ⟨s - (2 * hF_val) • u, hb_orth⟩
    have hb_eq : (b : E) + (2 * hF_val) • u = s := sub_add_cancel s _
    refine Set.mem_iUnion₂.mpr ⟨b, by simpa [hb_eq] using hsT', ?_⟩
    rw [← hφ_inj.mem_set_image, hφ_neg, hφK, hb_eq]
    exact hxs
  have hcl_vadd : closure (a +ᵥ interior K) = a +ᵥ K := by
    have h1 : a +ᵥ interior K = (Homeomorph.addLeft a) '' interior K := rfl
    have h2 : a +ᵥ K = (Homeomorph.addLeft a) '' K := rfl
    rw [h1, h2, ← (Homeomorph.addLeft a).image_closure, hcl_K]
  exact hcl_vadd ▸ closure_minimal hsub_int hUB_cl

private lemma facet_orth_opposite_union_subset
    {P T' F : Set E} (hT' : IsTranslationalTilingData P T') (hP : IsPolytope P)
    (hnegF_fac : IsFacet P (-F)) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_neg_mem : -u ∈ normalCone P (-F))
    {hF_val : ℝ} (hF_supp : F = Convex.supportFaceSet P u)
    (hF_inner : ∀ x ∈ F, ⟪x, u⟫ = hF_val)
    {K : Set (ℝ ∙ u)ᗮ} (hK_poly : IsPolytope K) (hK_int : (interior K).Nonempty)
    (hφK : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) '' K = F)
    (hφ_ri : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) '' interior K = intrinsicInterior ℝ F)
    (hUA_cl : IsClosed (⋃ a ∈ {a : (ℝ ∙ u)ᗮ | (a : E) ∈ T'}, a +ᵥ K)) :
    (⋃ b ∈ {b : (ℝ ∙ u)ᗮ | (b : E) + (2 * hF_val) • u ∈ T'}, b +ᵥ (-K)) ⊆
      ⋃ a ∈ {a : (ℝ ∙ u)ᗮ | (a : E) ∈ T'}, a +ᵥ K := by
  let V := (ℝ ∙ u)ᗮ
  let φ : V → E := fun w ↦ hF_val • u + (w : E)
  have hφ_inj : Function.Injective φ := fun _ _ heq ↦ Subtype.ext (add_left_cancel heq)
  obtain ⟨hφ_vadd, hφ_neg⟩ := facet_orth_embed_vadd_and_neg (u := u) hF_val
  have hri_negF : intrinsicInterior ℝ (-F) = -(intrinsicInterior ℝ F) := by
    simpa [Set.image_neg_eq_neg] using
      (LinearIsometryEquiv.neg (R := ℝ) (E := E)).toLinearIsometry.toAffineIsometry
        |>.intrinsicInterior_image (s := F)
  have hint_neg : interior (-K) = -(interior K) := by
    simpa [Set.image_neg_eq_neg] using ((Homeomorph.neg V).image_interior K).symm
  have hcl_negK : closure (interior (-K)) = -K := by
    rw [hK_poly.convex.neg.closure_interior_eq_closure_of_nonempty_interior
        (interior_neg_nonempty hK_int), hK_poly.isCompact.neg.isClosed.closure_eq]
  refine Set.iUnion₂_subset fun b hbB ↦ ?_
  have hsub_int : b +ᵥ interior (-K) ⊆ ⋃ a ∈ {a : V | (a : E) ∈ T'}, a +ᵥ K := by
    intro w hw
    have hφw : φ w ∈ ((b : E) + (2 * hF_val) • u) +ᵥ intrinsicInterior ℝ (-F) := by
      rw [hri_negF, ← hφ_ri, ← hφ_neg, ← hint_neg]; exact ⟨w, hw, rfl⟩
    obtain ⟨s, hsT', _, hxs⟩ := exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri hT' hP
      hnegF_fac (by rw [norm_neg, hu_norm]) hu_neg_mem hbB hφw
    rw [neg_neg, ← hF_supp] at hxs
    have hφw_u : ⟪φ w, u⟫ = hF_val := by
      have hw_orth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
      simp [φ, inner_add_left, real_inner_smul_left, hu_norm, hw_orth]
    have hs_u : ⟪s, u⟫ = 0 := by
      have h1 := hF_inner ((-s) +ᵥ φ w) (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxs)
      rw [vadd_eq_add, inner_add_left, inner_neg_left, hφw_u] at h1; linarith
    refine Set.mem_iUnion₂.mpr
      ⟨⟨s, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hs_u⟩, hsT', ?_⟩
    rw [← hφ_inj.mem_set_image, hφ_vadd, hφK]
    exact hxs
  have hcl_vadd : closure (b +ᵥ interior (-K)) = b +ᵥ (-K) := by
    have h1 : b +ᵥ interior (-K) = (Homeomorph.addLeft b) '' interior (-K) := rfl
    have h2 : b +ᵥ (-K) = (Homeomorph.addLeft b) '' (-K) := rfl
    rw [h1, h2, ← (Homeomorph.addLeft b).image_closure, hcl_negK]
  exact hcl_vadd ▸ closure_minimal hsub_int hUA_cl

private lemma facet_orth_packings_disjoint
    {P T' F : Set E} (hT' : IsTranslationalTilingData P T') (hP : IsPolytope P)
    (hF : IsFacet P F) (hnegF_fac : IsFacet P (-F))
    {u : E} (hF_val : ℝ) {K : Set (ℝ ∙ u)ᗮ}
    (hφ_ri : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) '' interior K = intrinsicInterior ℝ F) :
    (∀ a₁ ∈ {a : (ℝ ∙ u)ᗮ | (a : E) ∈ T'}, ∀ a₂ ∈ {a : (ℝ ∙ u)ᗮ | (a : E) ∈ T'}, a₁ ≠ a₂ →
      Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K))) ∧
    (∀ b₁ ∈ {b : (ℝ ∙ u)ᗮ | (b : E) + (2 * hF_val) • u ∈ T'},
      ∀ b₂ ∈ {b : (ℝ ∙ u)ᗮ | (b : E) + (2 * hF_val) • u ∈ T'}, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K)))) := by
  let V := (ℝ ∙ u)ᗮ
  let φ : V → E := fun w ↦ hF_val • u + (w : E)
  obtain ⟨hφ_vadd, hφ_neg⟩ := facet_orth_embed_vadd_and_neg (u := u) hF_val
  refine ⟨fun a₁ ha₁ a₂ ha₂ hne ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
  · rw [interior_vadd_set, interior_vadd_set, Set.disjoint_left]
    intro w hw₁ hw₂
    have h1 : φ w ∈ (a₁ : E) +ᵥ intrinsicInterior ℝ F := by
      rw [← hφ_ri, ← hφ_vadd]; exact ⟨w, hw₁, rfl⟩
    have h2 : φ w ∈ (a₂ : E) +ᵥ intrinsicInterior ℝ F := by
      rw [← hφ_ri, ← hφ_vadd]; exact ⟨w, hw₂, rfl⟩
    exact Set.disjoint_left.mp (pairwise_disjoint_vadd_intrinsicInterior_facet hP
      hT'.nonempty_interior hT'.disjoint_interior hF a₁ ha₁ a₂ ha₂
      (Subtype.coe_ne_coe.mpr hne)) h1 h2
  · rw [interior_vadd_set, interior_vadd_set, Set.disjoint_left]
    intro w hw₁ hw₂
    have hri_negF : intrinsicInterior ℝ (-F) = -(intrinsicInterior ℝ F) := by
      simpa [Set.image_neg_eq_neg] using
        (LinearIsometryEquiv.neg (R := ℝ) (E := E)).toLinearIsometry.toAffineIsometry
          |>.intrinsicInterior_image (s := F)
    have hint_neg : interior (-K) = -(interior K) := by
      simpa [Set.image_neg_eq_neg] using ((Homeomorph.neg V).image_interior K).symm
    rw [hint_neg] at hw₁ hw₂
    have h1 : φ w ∈ ((b₁ : E) + (2 * hF_val) • u) +ᵥ intrinsicInterior ℝ (-F) := by
      rw [hri_negF, ← hφ_ri, ← hφ_neg]; exact ⟨w, hw₁, rfl⟩
    have h2 : φ w ∈ ((b₂ : E) + (2 * hF_val) • u) +ᵥ intrinsicInterior ℝ (-F) := by
      rw [hri_negF, ← hφ_ri, ← hφ_neg]; exact ⟨w, hw₂, rfl⟩
    have hneE : (b₁ : E) + (2 * hF_val) • u ≠ (b₂ : E) + (2 * hF_val) • u :=
      fun heq ↦ hne (Subtype.ext (add_right_cancel heq))
    exact Set.disjoint_left.mp (pairwise_disjoint_vadd_intrinsicInterior_facet hP
      hT'.nonempty_interior hT'.disjoint_interior hnegF_fac _ hb₁ _ hb₂ hneE) h1 h2

omit [FiniteDimensional ℝ E] in
private lemma isCentrallySymmetric_of_orth_preimage
    {F : Set E} {u : E} {hF_val : ℝ}
    (hφK : (fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) ''
      ((fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) ⁻¹' F) = F)
    (hK_sym : PaperLib.Convex.IsCentrallySymmetric
      ((fun w : (ℝ ∙ u)ᗮ ↦ hF_val • u + (w : E)) ⁻¹' F)) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  let φ : (ℝ ∙ u)ᗮ → E := fun w ↦ hF_val • u + (w : E)
  obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hK_sym
  refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨φ c, fun x hx ↦ ?_⟩
  obtain ⟨w, hwK, rfl⟩ := hφK.symm ▸ hx
  have heq : 2 • φ c - φ w = φ (2 • c - w) := by
    simp only [φ, two_smul, Submodule.coe_add, Submodule.coe_sub]; abel
  rw [heq]
  exact hφK ▸ ⟨2 • c - w, hc w hwK, rfl⟩

private lemma facet_isCentrallySymmetric_of_neg_eq
    {P T F : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hnegP : -P = P) (hF : IsFacet P F) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  obtain ⟨T', h0T', hT'⟩ := h.exists_zero_mem_shifts
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet h.nonempty_interior hF
  have hF_supp : F = Convex.supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet h.nonempty_interior hF hu_norm hu_mem).left
  obtain ⟨y₀, hy₀F⟩ := hF.nonempty
  let hF_val : ℝ := ⟪y₀, u⟫
  have hF_inner : ∀ x ∈ F, ⟪x, u⟫ = hF_val := fun x hxF ↦
    le_antisymm ((hu_mem hy₀F).right x (hF.isFace.subset hxF))
      ((hu_mem hxF).right y₀ (hF.isFace.subset hy₀F))
  have hnegF_supp : -F = Convex.supportFaceSet P (-u) := by
    have h1 := Convex.supportFaceSet_neg P u
    rw [hnegP, ← hF_supp] at h1; rw [h1, neg_neg]
  have hnegF_fac : IsFacet P (-F) := by
    have h1 := isFacet_neg_iff (K := P) (G := F).mpr hF; rwa [hnegP] at h1
  have hu_neg_mem : -u ∈ normalCone P (-F) := by rw [mem_normalCone_iff, ← hnegF_supp]
  have hnegF_inner : ∀ x ∈ -F, ⟪x, u⟫ = -hF_val := fun x hx ↦ by
    have h1 := hF_inner (-x) hx; rw [inner_neg_left] at h1; linarith
  let V := (ℝ ∙ u)ᗮ
  let φ : V → E := fun w ↦ hF_val • u + (w : E)
  let K : Set V := φ ⁻¹' F
  obtain ⟨hφK, hK_poly⟩ := facet_orth_preimage_isPolytope hP hF hu_norm hF_inner
  obtain ⟨hK_int, hφ_ri⟩ :=
    facet_orth_preimage_interior_and_ri hP h.nonempty_interior hF hu_norm hφK hK_poly
  let A₀ : Set V := {a : V | (a : E) ∈ T'}
  let B₀ : Set V := {b : V | (b : E) + (2 * hF_val) • u ∈ T'}
  have hA₀c : A₀.Countable := hT'.countable.preimage Subtype.val_injective
  have hB₀c : B₀.Countable :=
    hT'.countable.preimage (fun _ _ heq ↦ Subtype.ext (add_right_cancel heq))
  obtain ⟨hAdisj, hBdisj⟩ := facet_orth_packings_disjoint hT' hP hF hnegF_fac hF_val hφ_ri
  have hUA_cl := isClosed_biUnion_vadd_of_disjoint_interior hK_poly.isCompact hK_int hA₀c hAdisj
  have hUB_cl := isClosed_biUnion_vadd_of_disjoint_interior hK_poly.isCompact.neg
    (interior_neg_nonempty hK_int) hB₀c hBdisj
  have hUeq : (⋃ a ∈ A₀, a +ᵥ K) = (⋃ b ∈ B₀, b +ᵥ (-K)) :=
    Set.Subset.antisymm
      (facet_orth_union_subset_opposite hT' hP hF hu_norm hu_mem hnegF_supp hnegF_inner
        hK_poly hK_int hφK hφ_ri hUB_cl)
      (facet_orth_opposite_union_subset hT' hP hnegF_fac hu_norm hu_neg_mem hF_supp hF_inner
        hK_poly hK_int hφK hφ_ri hUA_cl)
  have h0A₀ : (0 : V) ∈ A₀ := by
    simpa only [A₀, Set.mem_ofPred_eq, ZeroMemClass.coe_zero] using h0T'
  exact isCentrallySymmetric_of_orth_preimage hφK
    (isCentrallySymmetric_of_matched_opposite_cover hK_poly hK_int hA₀c hB₀c
      ⟨0, h0A₀⟩ hAdisj hBdisj hUeq)

/-- **Facet central symmetry of convex translational tiles** (McMullen 1980, Theorem 2): every facet
of a convex compact body with nonempty interior that tiles a finite-dimensional real inner product
space by a countable family of translates is centrally symmetric. -/
theorem IsTranslationalTilingData.facet_isCentrallySymmetric
    {P T F : Set E} (h : IsTranslationalTilingData P T) (hF : IsFacet P F) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  have hPsym : PaperLib.Convex.IsCentrallySymmetric P := h.isCentrallySymmetric
  let c : E := Convex.symmetryCenter P
  let P₀ : Set E := (-c) +ᵥ P
  have hT₀ : IsTranslationalTilingData P₀ T := h.vadd_tile (-c)
  have hnegP₀ : -P₀ = P₀ := by
    ext x
    simp only [P₀, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    have h1 : c + (-x) ∈ P ↔ 2 • c - (c + (-x)) ∈ P :=
      ⟨fun hx ↦ Convex.two_smul_symmetryCenter_sub_mem hPsym hx, fun hx ↦ by
        convert Convex.two_smul_symmetryCenter_sub_mem hPsym hx using 1; abel⟩
    have h2 : 2 • c - (c + (-x)) = c + x := by rw [two_smul]; abel
    rwa [h2] at h1
  have hF₀ : IsFacet P₀ ((-c) +ᵥ F) := (isFacet_vadd (-c) P F).mpr hF
  exact (PaperLib.Convex.isCentrallySymmetric_vadd_iff (-c) F).mp
    (facet_isCentrallySymmetric_of_neg_eq hT₀ hT₀.isPolytope hnegP₀ hF₀)

end FacetSymmetryTheorem

end PaperLib.Geometry.Convex.Parallelohedron
