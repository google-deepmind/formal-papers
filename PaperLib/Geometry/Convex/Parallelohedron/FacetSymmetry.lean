/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.CentralSymmetry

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
  have hev := (tendsto_order.mp htend).2 (1 / (C * (2 : ℝ) ^ m)) hpos_const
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

private lemma rayPosSet_eq_biUnion_of_packing
    {K A : Set V} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    {v : V} (hv : ‖v‖ = 1) :
    rayPosSet (⋃ a ∈ A, a +ᵥ K) v =
      ⋃ a ∈ A, ((a +ᵥ K) ∩ ⋃ m : ℕ, ((-(1 / (m + 1 : ℝ)) • v) +ᵥ (a +ᵥ K))) := by
  ext x
  simp only [rayPosSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · intro hfreq
    have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (n + 1 : ℝ) ∧
        ∃ a ∈ A, x + ε • v ∈ a +ᵥ K := by
      intro n
      have hnhds : Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      obtain ⟨ε, hεU, hε0, hε1⟩ := (hfreq.and_eventually hnhds).exists
      obtain ⟨a, haA, hxa⟩ := hεU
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
    obtain ⟨⟨a₀, ha₀S⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨a n, haS n⟩ : S))
    have hinf_set : ((fun n : ℕ ↦ (⟨a n, haS n⟩ : S)) ⁻¹' {⟨a₀, ha₀S⟩}).Infinite :=
      Set.infinite_coe_iff.mp hinf
    have hxa₀ : x ∈ a₀ +ᵥ K := by
      have hcl : IsClosed (a₀ +ᵥ K) := (hKcomp.vadd a₀).isClosed
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      obtain ⟨n, hn_eq, hn_ge⟩ := (hinf_set.sdiff (Set.finite_lt_nat N)).nonempty
      have han : a n = a₀ := congrArg Subtype.val hn_eq
      have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hn_ge)
      refine ⟨x + ε n • v, han ▸ hxa n, ?_⟩
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hε_pos n).le, hv, mul_one]
      have hinv : 1 / (n + 1 : ℝ) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        nlinarith
      exact (hε_lt n).trans hinv
    obtain ⟨n₀, hn₀⟩ := hinf_set.nonempty
    have han₀ : a n₀ = a₀ := congrArg Subtype.val hn₀
    have hstep₀ : x + ε n₀ • v ∈ a₀ +ᵥ K := han₀ ▸ hxa n₀
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε n₀)
    have hinv_le : 1 / (m + 1 : ℝ) ≤ ε n₀ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)]
      have h1 : 1 < (m : ℝ) * ε n₀ := (div_lt_iff₀ (hε_pos n₀)).mp hm
      nlinarith [hε_pos n₀]
    let t : ℝ := (1 / (m + 1 : ℝ)) / ε n₀
    have ht0 : 0 ≤ t := div_nonneg (by positivity) (hε_pos n₀).le
    have ht1 : t ≤ 1 := (div_le_one (hε_pos n₀)).mpr hinv_le
    have hcomb : (1 - t) • x + t • (x + ε n₀ • v) = x + (1 / (m + 1 : ℝ)) • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (hε_pos n₀).ne']
      module
    have hmem_m : x + (1 / (m + 1 : ℝ)) • v ∈ a₀ +ᵥ K := by
      rw [← hcomb]
      exact (hKconv.vadd a₀) hxa₀ hstep₀ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    refine ⟨a₀, ha₀S.1, hxa₀, m, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_smul, neg_neg, vadd_eq_add, add_comm]
    exact hmem_m
  · rintro ⟨a, haA, hxa, m, hxm⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_smul, neg_neg, vadd_eq_add, add_comm] at hxm
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ a' ∈ A, x + ε • v ∈ a' +ᵥ K := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))] with ε ⟨hε0, hε1⟩
      let t : ℝ := ε * (m + 1 : ℝ)
      have ht0 : 0 ≤ t := mul_nonneg hε0.le (by positivity)
      have ht1 : t ≤ 1 := by
        have h1 : ε * (m + 1 : ℝ) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hε1
        exact h1.le
      have hcomb : (1 - t) • x + t • (x + (1 / (m + 1 : ℝ)) • v) = x + ε • v := by
        rw [smul_add, smul_smul]
        have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmul : t * (1 / (m + 1 : ℝ)) = ε := by dsimp [t]; field_simp [hm0]
        rw [hmul]
        module
      refine ⟨a, haA, ?_⟩
      rw [← hcomb]
      exact (hKconv.vadd a) hxa hxm (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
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
  have himg : (-·) '' (S : Set V) = (-LinearMap.id (R := ℝ) (M := V)).toAffineMap '' (S : Set V) :=
    rfl
  change convexHull ℝ ((-·) '' (S : Set V)) = -convexHull ℝ (S : Set V)
  rw [← Set.image_neg_eq_neg, himg, ← AffineMap.image_convexHull]
  rfl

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
  have hdimK : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ V := by
    have htop : affineSpan ℝ K = ⊤ := by
      have hne := hKint.mono interior_subset
      obtain ⟨p, hp⟩ := hKint
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have hvec : vectorSpan ℝ K = ⊤ := by
        rw [eq_top_iff]; intro z _
        let t : ℝ := r / (2 * (‖z‖ + 1))
        have ht : 0 < t := div_pos hr (by positivity)
        have hm : p + t • z ∈ K := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          dsimp [t]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖z‖ + 1))]
          nlinarith [norm_nonneg z]
        have hsub : t • z ∈ vectorSpan ℝ K := by
          simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hm (interior_subset hp)
        simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hsub
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty
        (hne.mono (subset_affineSpan ℝ K))).mp (by rw [direction_affineSpan]; exact hvec)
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

private lemma matched_cover_one_side_inclusions
    {K A B G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G)
    {D : ℝ} (hKD : K ⊆ Metric.closedBall (0 : V) D)
    {R : ℝ} {a x : V} (haR : a ∈ tileBall A R) (hx : x ∈ a +ᵥ intrinsicInterior ℝ G)
    (hnotZ₁ : ∀ b ∈ B, ∀ H : Set V, IsFace (-K) H →
      affineDim H + 2 ≤ Module.finrank ℝ V → x ∉ b +ᵥ H)
    (hnotZ₂ : ∀ b ∈ B, ∀ H : Set V, IsFacet (-K) H →
      vectorSpan ℝ G ≠ vectorSpan ℝ H → x ∉ (a +ᵥ G) ∩ (b +ᵥ H)) :
    let U := ⋃ a' ∈ A, a' +ᵥ K
    let G' := Convex.supportFaceSet K (-v)
    (x ∈ rayPosSet U v →
      x ∈ (⋃ a' ∈ tileBall A (R + 2 * D), a' +ᵥ G') ∩ rayPosSet U (-v)) ∧
    (x ∉ rayPosSet U v →
      x ∈ (⋃ b ∈ tileBall B (R + 2 * D), b +ᵥ (-G')) ∩ (rayPosSet U v)ᶜ) := by
  intro U G'
  have hnegK : IsPolytope (-K) := isPolytope_neg hK
  have hnegKint : (interior (-K)).Nonempty := interior_neg_nonempty hKint
  have hxG : x ∈ a +ᵥ G := Set.vadd_set_mono intrinsicInterior_subset hx
  have hxP : x ∈ a +ᵥ K := Set.vadd_set_mono hG.isFace.subset hxG
  have hx_norm_le : ∀ {s : V} {S : Set V}, S ⊆ Metric.closedBall (0 : V) D →
      x ∈ s +ᵥ S → ‖s‖ ≤ R + 2 * D := by
    intro s S hSD hxs
    obtain ⟨p, hpK, hpa⟩ := hxP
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
      _ ≤ (R + D) + D := add_le_add (add_le_add haR.2 hpD) hqD
      _ = R + 2 * D := by ring
  have hnegKD : -K ⊆ Metric.closedBall (0 : V) D := fun y hy ↦ by
    have h := hKD hy
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  refine ⟨fun hx_pos ↦ ?_, fun hx_bdy ↦ ?_⟩
  · obtain ⟨a', ha'A, _, hxa'⟩ :=
      exists_mem_vadd_supportFaceSet_neg_of_frequently hK hKint hAc hAdisj hG hv_norm hv_mem
        haR.1 hx hx_pos
    have ha'R' : ‖a'‖ ≤ R + 2 * D :=
      hx_norm_le hKD (Set.vadd_set_mono (supportFaceSet_subset K (-v)) hxa')
    refine ⟨Set.mem_iUnion₂.mpr ⟨a', ⟨ha'A, ha'R'⟩, hxa'⟩, ?_⟩
    have hxa_ri : (-a) +ᵥ x ∈ intrinsicInterior ℝ G := Set.mem_vadd_set_iff_neg_vadd_mem.mp hx
    obtain ⟨r, hr_pos, hstep⟩ :=
      exists_pos_inward_mem_interior_facet hK hKint hG hv_norm hv_mem hxa_ri
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • (-v) ∈ U := by
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
      have hnorm : ‖ε • (-v)‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hε0.le, norm_neg, hv_norm, mul_one]; exact hεr
      have hinner : ⟪ε • (-v), v⟫ < 0 := by
        rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq, hv_norm, one_pow]
        linarith
      have hmem := interior_subset (hstep (ε • (-v)) hnorm hinner)
      refine Set.mem_iUnion₂.mpr ⟨a, haR.1, ?_⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      convert hmem using 1
      simp only [vadd_eq_add]; abel
    exact hev.frequently
  · have hxU : x ∈ U := Set.mem_iUnion₂.mpr ⟨a, haR.1, hxP⟩
    rw [show U = ⋃ b ∈ B, b +ᵥ (-K) from hUeq] at hxU
    obtain ⟨b, hbB, hxb⟩ := Set.mem_iUnion₂.mp hxU
    have hbR' : ‖b‖ ≤ R + 2 * D := hx_norm_le hnegKD hxb
    have hxb_not_int : (-b) +ᵥ x ∉ interior (-K) := by
      intro hint_b
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ((-b) +ᵥ x) hint_b
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • v ∈ U := by
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
        have hm : (-b) +ᵥ x + ε • v ∈ -K := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm,
            show (-b +ᵥ x + ε • v) - (-b +ᵥ x) = ε • v by simp only [vadd_eq_add]; abel,
            norm_smul, Real.norm_of_nonneg hε0.le, hv_norm, mul_one]
          exact hεr
        rw [show U = ⋃ b' ∈ B, b' +ᵥ (-K) from hUeq]
        refine Set.mem_iUnion₂.mpr ⟨b, hbB, ?_⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem]
        convert hm using 1
      exact hx_bdy hev.frequently
    let y : V := (-b) +ᵥ x
    have hy_negK : y ∈ -K := Set.mem_vadd_set_iff_neg_vadd_mem.mp hxb
    let H : Set V := minimalFace (-K) y
    have hH_face : IsFace (-K) H := isFace_minimalFace hnegK hy_negK
    have hy_riH : y ∈ intrinsicInterior ℝ H := mem_intrinsicInterior_minimalFace hnegK hy_negK
    have hH_ne : H ≠ -K := by
      intro heq
      have hy_riK : y ∈ intrinsicInterior ℝ (-K) := heq ▸ hy_riH
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hy_riK
      have haff_top : affineSpan ℝ (-K) = ⊤ :=
        hnegK.convex.interior_nonempty_iff_affineSpan_eq_top.mp hnegKint
      have hy_int : y ∈ interior (-K) := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset hy_riK.2 fun z hz ↦ hz (haff_top ▸ AffineSubspace.mem_top ℝ V z))
      exact hxb_not_int hy_int
    obtain ⟨F₁, hF₁_fac, hHF₁⟩ :=
      exists_isFacet_superset hnegK hH_face (minimalFace_nonempty (-K) y) hH_ne
    have hdim_negK : affineDim (-K) = Module.finrank ℝ V := by
      rw [affineDim_def, ← direction_affineSpan,
        hnegK.convex.interior_nonempty_iff_affineSpan_eq_top.mp hnegKint,
        AffineSubspace.direction_top, finrank_top]
    have hdim_F₁ : affineDim F₁ + 1 = Module.finrank ℝ V := by
      have := hF₁_fac.finrank_vectorSpan
      rw [affineDim_def] at hdim_negK ⊢
      omega
    have hdim_H_le : affineDim H ≤ affineDim F₁ := affineDim_mono hHF₁
    have hxbH : x ∈ b +ᵥ H := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      exact mem_minimalFace (-K) y
    have hnot_le2 : ¬ (affineDim H + 2 ≤ Module.finrank ℝ V) := fun hle ↦
      hnotZ₁ b hbB H hH_face hle hxbH
    have hH_fac : IsFacet (-K) H := by
      rw [isFacet_iff_finrank_vectorSpan]
      refine ⟨hH_face, minimalFace_nonempty (-K) y, ?_⟩
      rw [affineDim_def] at hdim_negK hdim_F₁ hnot_le2
      rw [affineDim_def, affineDim_def] at hdim_H_le
      omega
    have hspan_eq : vectorSpan ℝ G = vectorSpan ℝ H := by
      by_contra hne
      exact hnotZ₂ b hbB H hH_fac hne ⟨hxG, hxbH⟩
    obtain ⟨w, ⟨hw_norm, hw_mem⟩, -⟩ := hnegK.existsUnique_unit_normal_of_isFacet hnegKint hH_fac
    have hv_orth : v ∈ (vectorSpan ℝ G)ᗮ := normalCone_subset_orthogonal_vectorSpan K G hv_mem
    have hw_orth : w ∈ (vectorSpan ℝ G)ᗮ := by
      rw [hspan_eq]
      exact normalCone_subset_orthogonal_vectorSpan (-K) H hw_mem
    rcases eq_or_eq_neg_of_unit_mem_orthogonal_facet hKint hG hv_norm hw_norm hv_orth hw_orth with
        rfl | rfl
    · have hH_eq : H = -G' := by
        have h1 := (hnegK.normalCone_eq_ray_and_supportFaceSet_of_isFacet hnegKint hH_fac
          hv_norm hw_mem).1
        rw [h1, supportFaceSet_neg]
      refine ⟨Set.mem_iUnion₂.mpr ⟨b, ⟨hbB, hbR'⟩, hH_eq ▸ hxbH⟩, hx_bdy⟩
    · exfalso
      obtain ⟨r, hr_pos, hstep⟩ :=
        exists_pos_inward_mem_interior_facet hnegK hnegKint hH_fac hw_norm hw_mem hy_riH
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • v ∈ U := by
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
        have hnorm : ‖ε • v‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg hε0.le, hv_norm, mul_one]; exact hεr
        have hinner : ⟪ε • v, -v⟫ < 0 := by
          rw [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, hv_norm, one_pow]
          linarith
        have hm := interior_subset (hstep (ε • v) hnorm hinner)
        rw [show U = ⋃ b' ∈ B, b' +ᵥ (-K) from hUeq]
        refine Set.mem_iUnion₂.mpr ⟨b, hbB, ?_⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem]
        convert hm using 1
        dsimp [y]; abel
      exact hx_bdy hev.frequently

private lemma matched_cover_facet_area_le [MeasurableSpace V] [BorelSpace V]
    {K A B G : Set V} (hK : IsPolytope K) (hKint : (interior K).Nonempty)
    (hAc : A.Countable) (hBc : B.Countable) (h0A : (0 : V) ∈ A)
    (hAdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)))
    (hBdisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))))
    (hUeq : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)))
    (hdim2 : 2 ≤ Module.finrank ℝ V)
    (hG : IsFacet K G) {v : V} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ normalCone K G) :
    (μHE[Module.finrank ℝ V - 1]).real G ≤
      (μHE[Module.finrank ℝ V - 1]).real (Convex.supportFaceSet K (-v)) := by
  classical
  let n : ℕ := Module.finrank ℝ V
  let U : Set V := ⋃ a ∈ A, a +ᵥ K
  let G' : Set V := Convex.supportFaceSet K (-v)
  have hnegK : IsPolytope (-K) := isPolytope_neg hK
  have hnegKint : (interior (-K)).Nonempty := interior_neg_nonempty hKint
  have hnegG : IsFacet (-K) (-G) := isFacet_neg_iff.mpr hG
  have hv_neg_norm : ‖-v‖ = 1 := by rw [norm_neg, hv_norm]
  have hv_neg_mem : -v ∈ normalCone (-K) (-G) := by
    rw [normalCone_neg]
    exact Set.neg_mem_neg.mpr hv_mem
  have hnegG'_eq : Convex.supportFaceSet (-K) (-(-v)) = -G' := by
    rw [neg_neg, supportFaceSet_neg]
  obtain ⟨D, hD_pos, hD⟩ := hK.isCompact.isBounded.exists_pos_norm_le
  have hKD : K ⊆ Metric.closedBall (0 : V) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD p hp
  have hnegKD : -K ⊆ Metric.closedBall (0 : V) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD (-p) hp
  -- Construct the countable `μHE[n - 1]`-null bad set `Z`
  let F_lowA : Set (Set V) := {H : Set V | IsFace K H ∧ affineDim H + 2 ≤ n}
  let F_lowB : Set (Set V) := {H : Set V | IsFace (-K) H ∧ affineDim H + 2 ≤ n}
  let Z₁A : Set V := ⋃ a ∈ A, ⋃ H ∈ F_lowA, a +ᵥ H
  let Z₁B : Set V := ⋃ b ∈ B, ⋃ H ∈ F_lowB, b +ᵥ H
  let Z₂ : Set V := ⋃ a ∈ A, ⋃ b ∈ B, ⋃ H₁ ∈ {H | IsFacet K H}, ⋃ H₂ ∈ {H | IsFacet (-K) H},
    if vectorSpan ℝ H₁ = vectorSpan ℝ H₂ then ∅ else (a +ᵥ H₁) ∩ (b +ᵥ H₂)
  let Z : Set V := Z₁A ∪ Z₁B ∪ Z₂
  have hZ₁A_zero : μHE[n - 1] Z₁A = 0 := by
    have hF_lowA_c : F_lowA.Countable :=
      (hK.finite_faces.subset (show F_lowA ⊆ {Q | IsFace K Q} from fun _ h ↦ h.1)).countable
    refine measure_biUnion_null_iff hAc |>.mpr fun a _ ↦
      measure_biUnion_null_iff hF_lowA_c |>.mpr fun H hH ↦ ?_
    rw [measure_vadd]
    exact euclideanHausdorffMeasure_eq_zero_of_isCompact_of_finrank_lt (hH.1.isCompact hK.isCompact)
      (by have := hH.2; rw [affineDim_def] at this; omega)
  have hZ₁B_zero : μHE[n - 1] Z₁B = 0 := by
    have hF_lowB_c : F_lowB.Countable :=
      (hnegK.finite_faces.subset (show F_lowB ⊆ {Q | IsFace (-K) Q} from fun _ h ↦ h.1)).countable
    refine measure_biUnion_null_iff hBc |>.mpr fun b _ ↦
      measure_biUnion_null_iff hF_lowB_c |>.mpr fun H hH ↦ ?_
    rw [measure_vadd]
    exact euclideanHausdorffMeasure_eq_zero_of_isCompact_of_finrank_lt
      (hH.1.isCompact hnegK.isCompact) (by have := hH.2; rw [affineDim_def] at this; omega)
  have hdim_K : Module.finrank ℝ (vectorSpan ℝ K) = n := by
    rw [← direction_affineSpan,
      hK.convex.interior_nonempty_iff_affineSpan_eq_top.mp hKint,
      AffineSubspace.direction_top, finrank_top]
  have hdim_negK : Module.finrank ℝ (vectorSpan ℝ (-K)) = n := by
    rw [← direction_affineSpan,
      hnegK.convex.interior_nonempty_iff_affineSpan_eq_top.mp hnegKint,
      AffineSubspace.direction_top, finrank_top]
  have hZ₂_zero : μHE[n - 1] Z₂ = 0 := by
    refine measure_biUnion_null_iff hAc |>.mpr fun a _ ↦
      measure_biUnion_null_iff hBc |>.mpr fun b _ ↦
      measure_biUnion_null_iff hK.finite_facets.countable |>.mpr fun H₁ hH₁ ↦
      measure_biUnion_null_iff hnegK.finite_facets.countable |>.mpr fun H₂ hH₂ ↦ ?_
    by_cases hsp : vectorSpan ℝ H₁ = vectorSpan ℝ H₂
    · simp [hsp]
    · simp only [hsp, ↓reduceIte]
      have hdim₁ : Module.finrank ℝ (vectorSpan ℝ (a +ᵥ H₁)) = n - 1 := by
        rw [vectorSpan_vadd]; have := hH₁.finrank_vectorSpan; omega
      have hdim₂ : Module.finrank ℝ (vectorSpan ℝ (b +ᵥ H₂)) = n - 1 := by
        rw [vectorSpan_vadd]; have := hH₂.finrank_vectorSpan; omega
      have hne' : vectorSpan ℝ (a +ᵥ H₁) ≠ vectorSpan ℝ (b +ᵥ H₂) := by
        rwa [vectorSpan_vadd, vectorSpan_vadd]
      exact euclideanHausdorffMeasure_inter_eq_zero_of_vectorSpan_ne
        ((hH₁.isFace.isCompact hK.isCompact).vadd a)
        ((hH₂.isFace.isCompact hnegK.isCompact).vadd b) hdim₁ hdim₂ hne'
  have hZ_zero : μHE[n - 1] Z = 0 :=
    measure_union_null (measure_union_null hZ₁A_zero hZ₁B_zero) hZ₂_zero
  have hSpos_meas : MeasurableSet (rayPosSet U v) :=
    measurableSet_rayPosSet hK.convex hK.isCompact hKint hAc hAdisj hv_norm
  have hSneg_meas : MeasurableSet (rayPosSet U (-v)) :=
    measurableSet_rayPosSet hK.convex hK.isCompact hKint hAc hAdisj hv_neg_norm
  have hG_neg_meas : μHE[n - 1] (-G) = μHE[n - 1] G := by
    have h := (LinearIsometryEquiv.neg (R := ℝ) (E := V)).isometry.euclideanHausdorffMeasure_image
      (d := n - 1) G
    simpa [Set.image_neg_eq_neg] using h
  have hG'_neg_meas : μHE[n - 1] (-G') = μHE[n - 1] G' := by
    have h := (LinearIsometryEquiv.neg (R := ℝ) (E := V)).isometry.euclideanHausdorffMeasure_image
      (d := n - 1) G'
    simpa [Set.image_neg_eq_neg] using h
  have hG'_fin : μHE[n - 1] G' ≠ ∞ :=
    (euclideanHausdorffMeasure_supportFaceSet_lt_top hK.isCompact hv_neg_norm).ne
  -- Step inequality for every `R ≥ 0`
  have hstep_ineq : ∀ R : ℝ, 0 ≤ R →
      (((tileBall A R).ncard + (tileBall B R).ncard : ℕ) : ℝ) * (μHE[n - 1]).real G ≤
        (((tileBall A (R + 2 * D)).ncard + (tileBall B (R + 2 * D)).ncard : ℕ) : ℝ) *
          (μHE[n - 1]).real G' := by
    intro R _
    let R' : ℝ := R + 2 * D
    have hfinAR : (tileBall A R).Finite :=
      finite_tileBall_of_disjoint_interior hK.isCompact hKint hAc hAdisj R
    have hfinBR : (tileBall B R).Finite :=
      finite_tileBall_of_disjoint_interior hnegK.isCompact hnegKint hBc hBdisj R
    have hfinAR' : (tileBall A R').Finite :=
      finite_tileBall_of_disjoint_interior hK.isCompact hKint hAc hAdisj R'
    have hfinBR' : (tileBall B R').Finite :=
      finite_tileBall_of_disjoint_interior hnegK.isCompact hnegKint hBc hBdisj R'
    let AG : Set V := ⋃ a ∈ tileBall A R, a +ᵥ intrinsicInterior ℝ G
    let BG : Set V := ⋃ b ∈ tileBall B R, b +ᵥ intrinsicInterior ℝ (-G)
    let AG' : Set V := ⋃ a ∈ tileBall A R', a +ᵥ G'
    let BG' : Set V := ⋃ b ∈ tileBall B R', b +ᵥ (-G')
    have hsub1 : (AG ∩ rayPosSet U v) \ Z ⊆ AG' ∩ rayPosSet U (-v) := by
      intro x ⟨⟨hxAG, hxpos⟩, hxZ⟩
      obtain ⟨a, haR, hxa⟩ := Set.mem_iUnion₂.mp hxAG
      have h1 := (matched_cover_one_side_inclusions hK hKint hAc hAdisj hUeq hG hv_norm hv_mem hKD
        haR hxa
        (fun b hbB H hH hdim hxbH ↦ hxZ (Or.inl (Or.inr
          (Set.mem_iUnion₂.mpr ⟨b, hbB, Set.mem_iUnion₂.mpr ⟨H, ⟨hH, hdim⟩, hxbH⟩⟩))))
        (fun b hbB H hH hne hmem ↦ hxZ (Or.inr
          (Set.mem_iUnion₂.mpr ⟨a, haR.1, Set.mem_iUnion₂.mpr ⟨b, hbB,
            Set.mem_iUnion₂.mpr ⟨G, hG, Set.mem_iUnion₂.mpr ⟨H, hH, by simp [hne, hmem]⟩⟩⟩⟩)))).1
      exact h1 hxpos
    have hsub2 : (AG ∩ (rayPosSet U v)ᶜ) \ Z ⊆ BG' ∩ (rayPosSet U v)ᶜ := by
      intro x ⟨⟨hxAG, hxbdy⟩, hxZ⟩
      obtain ⟨a, haR, hxa⟩ := Set.mem_iUnion₂.mp hxAG
      have h2 := (matched_cover_one_side_inclusions hK hKint hAc hAdisj hUeq hG hv_norm hv_mem hKD
        haR hxa
        (fun b hbB H hH hdim hxbH ↦ hxZ (Or.inl (Or.inr
          (Set.mem_iUnion₂.mpr ⟨b, hbB, Set.mem_iUnion₂.mpr ⟨H, ⟨hH, hdim⟩, hxbH⟩⟩))))
        (fun b hbB H hH hne hmem ↦ hxZ (Or.inr
          (Set.mem_iUnion₂.mpr ⟨a, haR.1, Set.mem_iUnion₂.mpr ⟨b, hbB,
            Set.mem_iUnion₂.mpr ⟨G, hG, Set.mem_iUnion₂.mpr ⟨H, hH, by simp [hne, hmem]⟩⟩⟩⟩)))).2
      exact h2 hxbdy
    have hUeq_symm : (⋃ b ∈ B, b +ᵥ (-K)) = (⋃ a ∈ A, a +ᵥ (-(-K))) := by
      simpa only [neg_neg] using hUeq.symm
    have hsub3 : (BG ∩ rayPosSet U (-v)) \ Z ⊆ BG' ∩ rayPosSet U v := by
      intro x ⟨⟨hxBG, hxneg⟩, hxZ⟩
      obtain ⟨b, hbR, hxb⟩ := Set.mem_iUnion₂.mp hxBG
      have h1 := (matched_cover_one_side_inclusions hnegK hnegKint hBc hBdisj hUeq_symm hnegG
        hv_neg_norm hv_neg_mem hnegKD hbR hxb
        (fun a haA H hH hdim hxaH ↦ hxZ (Or.inl (Or.inl
          (Set.mem_iUnion₂.mpr ⟨a, haA, Set.mem_iUnion₂.mpr ⟨H, ⟨by simpa using hH, hdim⟩,
            hxaH⟩⟩))))
        (fun a haA H hH hne hmem ↦ hxZ (Or.inr
          (Set.mem_iUnion₂.mpr ⟨a, haA, Set.mem_iUnion₂.mpr ⟨b, hbR.1,
            Set.mem_iUnion₂.mpr ⟨H, by simpa using hH, Set.mem_iUnion₂.mpr ⟨-G, hnegG, by
              have hne' : vectorSpan ℝ H ≠ vectorSpan ℝ (-G) := Ne.symm hne
              simp [hne', hmem.2, hmem.1]⟩⟩⟩⟩)))).1
      rw [← hUeq, neg_neg, supportFaceSet_neg] at h1
      exact h1 hxneg
    have hsub4 : (BG ∩ (rayPosSet U (-v))ᶜ) \ Z ⊆ AG' ∩ (rayPosSet U (-v))ᶜ := by
      intro x ⟨⟨hxBG, hxbdy⟩, hxZ⟩
      obtain ⟨b, hbR, hxb⟩ := Set.mem_iUnion₂.mp hxBG
      have h2 := (matched_cover_one_side_inclusions hnegK hnegKint hBc hBdisj hUeq_symm hnegG
        hv_neg_norm hv_neg_mem hnegKD hbR hxb
        (fun a haA H hH hdim hxaH ↦ hxZ (Or.inl (Or.inl
          (Set.mem_iUnion₂.mpr ⟨a, haA, Set.mem_iUnion₂.mpr ⟨H, ⟨by simpa using hH, hdim⟩,
            hxaH⟩⟩))))
        (fun a haA H hH hne hmem ↦ hxZ (Or.inr
          (Set.mem_iUnion₂.mpr ⟨a, haA, Set.mem_iUnion₂.mpr ⟨b, hbR.1,
            Set.mem_iUnion₂.mpr ⟨H, by simpa using hH, Set.mem_iUnion₂.mpr ⟨-G, hnegG, by
              have hne' : vectorSpan ℝ H ≠ vectorSpan ℝ (-G) := Ne.symm hne
              simp [hne', hmem.2, hmem.1]⟩⟩⟩⟩)))).2
      rw [← hUeq, neg_neg, supportFaceSet_neg, neg_neg] at h2
      exact h2 hxbdy
    have hμ_diff (S : Set V) : μHE[n - 1] (S \ Z) = μHE[n - 1] S :=
      measure_sdiff_null hZ_zero
    have hm1 : μHE[n - 1] (AG ∩ rayPosSet U v) ≤ μHE[n - 1] (AG' ∩ rayPosSet U (-v)) := by
      rw [← hμ_diff]; exact measure_mono hsub1
    have hm2 : μHE[n - 1] (AG ∩ (rayPosSet U v)ᶜ) ≤ μHE[n - 1] (BG' ∩ (rayPosSet U v)ᶜ) := by
      rw [← hμ_diff]; exact measure_mono hsub2
    have hm3 : μHE[n - 1] (BG ∩ rayPosSet U (-v)) ≤ μHE[n - 1] (BG' ∩ rayPosSet U v) := by
      rw [← hμ_diff]; exact measure_mono hsub3
    have hm4 : μHE[n - 1] (BG ∩ (rayPosSet U (-v))ᶜ) ≤ μHE[n - 1] (AG' ∩ (rayPosSet U (-v))ᶜ) := by
      rw [← hμ_diff]; exact measure_mono hsub4
    have hAG_split : μHE[n - 1] AG =
        μHE[n - 1] (AG ∩ rayPosSet U v) + μHE[n - 1] (AG ∩ (rayPosSet U v)ᶜ) := by
      rw [← Set.sdiff_eq, measure_inter_add_sdiff AG hSpos_meas]
    have hBG_split : μHE[n - 1] BG =
        μHE[n - 1] (BG ∩ rayPosSet U (-v)) + μHE[n - 1] (BG ∩ (rayPosSet U (-v))ᶜ) := by
      rw [← Set.sdiff_eq, measure_inter_add_sdiff BG hSneg_meas]
    have hAG'_split : μHE[n - 1] AG' =
        μHE[n - 1] (AG' ∩ rayPosSet U (-v)) + μHE[n - 1] (AG' ∩ (rayPosSet U (-v))ᶜ) := by
      rw [← Set.sdiff_eq, measure_inter_add_sdiff AG' hSneg_meas]
    have hBG'_split : μHE[n - 1] BG' =
        μHE[n - 1] (BG' ∩ rayPosSet U v) + μHE[n - 1] (BG' ∩ (rayPosSet U v)ᶜ) := by
      rw [← Set.sdiff_eq, measure_inter_add_sdiff BG' hSpos_meas]
    have hAG_val : μHE[n - 1] AG = ((tileBall A R).ncard : ℝ≥0∞) * μHE[n - 1] G := by
      have hrew : AG = ⋃ a ∈ hfinAR.toFinset, a +ᵥ intrinsicInterior ℝ G := by
        ext z; simp only [AG, Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
      rw [hrew, measure_biUnion_finset
        (fun a₁ ha₁ a₂ ha₂ hne ↦ pairwise_disjoint_vadd_intrinsicInterior_facet hK hKint hAdisj hG
          a₁ (hfinAR.mem_toFinset.mp ha₁).1 a₂ (hfinAR.mem_toFinset.mp ha₂).1 hne)
        (fun a _ ↦ (Homeomorph.addLeft a).measurableEmbedding.measurableSet_image.mpr
          (measurableSet_intrinsicInterior G))]
      have hterm (a : V) : μHE[n - 1] (a +ᵥ intrinsicInterior ℝ G) = μHE[n - 1] G := by
        rw [measure_vadd, euclideanHausdorffMeasure_intrinsicInterior_facet_eq hK hKint hG]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinAR]
    have hBG_val : μHE[n - 1] BG = ((tileBall B R).ncard : ℝ≥0∞) * μHE[n - 1] G := by
      have hrew : BG = ⋃ b ∈ hfinBR.toFinset, b +ᵥ intrinsicInterior ℝ (-G) := by
        ext z; simp only [BG, Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
      rw [hrew, measure_biUnion_finset
        (fun b₁ hb₁ b₂ hb₂ hne ↦ pairwise_disjoint_vadd_intrinsicInterior_facet hnegK hnegKint
          hBdisj hnegG b₁ (hfinBR.mem_toFinset.mp hb₁).1 b₂ (hfinBR.mem_toFinset.mp hb₂).1 hne)
        (fun b _ ↦ (Homeomorph.addLeft b).measurableEmbedding.measurableSet_image.mpr
          (measurableSet_intrinsicInterior (-G)))]
      have hterm (b : V) : μHE[n - 1] (b +ᵥ intrinsicInterior ℝ (-G)) = μHE[n - 1] G := by
        rw [measure_vadd, euclideanHausdorffMeasure_intrinsicInterior_facet_eq hnegK hnegKint hnegG,
          hG_neg_meas]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinBR]
    have hAG'_le : μHE[n - 1] AG' ≤ ((tileBall A R').ncard : ℝ≥0∞) * μHE[n - 1] G' := by
      have hrew : AG' = ⋃ a ∈ hfinAR'.toFinset, a +ᵥ G' := by
        ext z; simp only [AG', Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
      rw [hrew]
      refine (measure_biUnion_finset_le hfinAR'.toFinset _).trans_eq ?_
      simp_rw [measure_vadd]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinAR']
    have hBG'_le : μHE[n - 1] BG' ≤ ((tileBall B R').ncard : ℝ≥0∞) * μHE[n - 1] G' := by
      have hrew : BG' = ⋃ b ∈ hfinBR'.toFinset, b +ᵥ (-G') := by
        ext z; simp only [BG', Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
      rw [hrew]
      refine (measure_biUnion_finset_le hfinBR'.toFinset _).trans_eq ?_
      have hterm (b : V) : μHE[n - 1] (b +ᵥ (-G')) = μHE[n - 1] G' := by
        rw [measure_vadd, hG'_neg_meas]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinBR']
    have hsum_enn : (((tileBall A R).ncard + (tileBall B R).ncard : ℕ) : ℝ≥0∞) * μHE[n - 1] G ≤
        (((tileBall A R').ncard + (tileBall B R').ncard : ℕ) : ℝ≥0∞) * μHE[n - 1] G' := by
      calc (((tileBall A R).ncard + (tileBall B R).ncard : ℕ) : ℝ≥0∞) * μHE[n - 1] G
          = μHE[n - 1] AG + μHE[n - 1] BG := by
              rw [Nat.cast_add, add_mul, hAG_val, hBG_val]
        _ = (μHE[n - 1] (AG ∩ rayPosSet U v) + μHE[n - 1] (AG ∩ (rayPosSet U v)ᶜ)) +
              (μHE[n - 1] (BG ∩ rayPosSet U (-v)) + μHE[n - 1] (BG ∩ (rayPosSet U (-v))ᶜ)) := by
              rw [hAG_split, hBG_split]
        _ ≤ (μHE[n - 1] (AG' ∩ rayPosSet U (-v)) + μHE[n - 1] (BG' ∩ (rayPosSet U v)ᶜ)) +
              (μHE[n - 1] (BG' ∩ rayPosSet U v) + μHE[n - 1] (AG' ∩ (rayPosSet U (-v))ᶜ)) :=
              add_le_add (add_le_add hm1 hm2) (add_le_add hm3 hm4)
        _ = (μHE[n - 1] (AG' ∩ rayPosSet U (-v)) + μHE[n - 1] (AG' ∩ (rayPosSet U (-v))ᶜ)) +
              (μHE[n - 1] (BG' ∩ rayPosSet U v) + μHE[n - 1] (BG' ∩ (rayPosSet U v)ᶜ)) := by ring
        _ = μHE[n - 1] AG' + μHE[n - 1] BG' := by rw [← hAG'_split, ← hBG'_split]
        _ ≤ ((tileBall A R').ncard : ℝ≥0∞) * μHE[n - 1] G' +
              ((tileBall B R').ncard : ℝ≥0∞) * μHE[n - 1] G' := add_le_add hAG'_le hBG'_le
        _ = (((tileBall A R').ncard + (tileBall B R').ncard : ℕ) : ℝ≥0∞) * μHE[n - 1] G' := by
              rw [Nat.cast_add, add_mul]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hG'_fin) hsum_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      at hreal
  -- Apply polynomial-growth ratio lemma to `f k = #A_{k * 2D} + #B_{k * 2D}`
  let f : ℕ → ℝ := fun k ↦
    (((tileBall A ((k : ℝ) * (2 * D))).ncard + (tileBall B ((k : ℝ) * (2 * D))).ncard : ℕ) : ℝ)
  have hf1 : ∀ k : ℕ, 1 ≤ f k := fun k ↦ by
    have hfinA : (tileBall A ((k : ℝ) * (2 * D))).Finite :=
      finite_tileBall_of_disjoint_interior hK.isCompact hKint hAc hAdisj _
    have h0mem : (0 : V) ∈ tileBall A ((k : ℝ) * (2 * D)) :=
      ⟨h0A, by simp only [norm_zero]; positivity⟩
    have hpos : 1 ≤ (tileBall A ((k : ℝ) * (2 * D))).ncard :=
      Nat.succ_le_of_lt (Set.ncard_pos hfinA |>.mpr ⟨0, h0mem⟩)
    dsimp [f]
    exact_mod_cast le_trans hpos (Nat.le_add_right _ _)
  let μ : Measure V := (Module.finBasis ℝ V).addHaar
  have hKpos : 0 < (μ K).toReal :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos μ hKint).trans_le (measure_mono interior_subset)).ne'
      hK.isCompact.measure_lt_top.ne
  have hnegK_eq : μ (-K) = μ K := by
    have hsm : -K = (-1 : ℝ) • K := by ext x; simp
    rw [hsm, Measure.addHaar_smul]
    simp
  have hBpos : 0 < (μ (Metric.ball (0 : V) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C : ℝ := 2 * ((2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal) / (μ K).toReal
  have hfpoly : ∀ k : ℕ, f k ≤ C * ((k : ℝ) + 1) ^ n := by
    intro k
    let R : ℝ := (k : ℝ) * (2 * D)
    have hA_enn := ncard_tileBall_mul_addHaar_le μ hK.convex hK.isCompact hKint hAc hAdisj hKD R
    have hB_enn := ncard_tileBall_mul_addHaar_le μ hnegK.convex hnegK.isCompact hnegKint hBc hBdisj
      hnegKD R
    rw [hnegK_eq] at hB_enn
    have hRD_nn : 0 ≤ R + D := by dsimp [R]; positivity
    have hRD_le : R + D ≤ ((k : ℝ) + 1) * (2 * D) := by dsimp [R]; linarith
    have hball_eq : μ (Metric.closedBall (0 : V) (R + D)) =
        ENNReal.ofReal ((R + D) ^ n) * μ (Metric.ball (0 : V) 1) :=
      Measure.addHaar_closedBall μ 0 hRD_nn
    rw [hball_eq] at hA_enn hB_enn
    have htop_ne : ENNReal.ofReal ((R + D) ^ n) * μ (Metric.ball (0 : V) 1) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have hA_real : ((tileBall A R).ncard : ℝ) * (μ K).toReal ≤
        (R + D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal := by
      have hr := ENNReal.toReal_mono htop_ne hA_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hRD_nn n)] at hr
    have hB_real : ((tileBall B R).ncard : ℝ) * (μ K).toReal ≤
        (R + D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal := by
      have hr := ENNReal.toReal_mono htop_ne hB_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hRD_nn n)] at hr
    have hpow_le : (R + D) ^ n ≤ ((k : ℝ) + 1) ^ n * (2 * D) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hRD_nn hRD_le n
    have hsum_real : f k * (μ K).toReal ≤
        2 * (((k : ℝ) + 1) ^ n * (2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal) := by
      have hfk : f k = ((tileBall A R).ncard : ℝ) + ((tileBall B R).ncard : ℝ) := by
        dsimp [f, R]; push_cast; rfl
      rw [hfk, add_mul]
      have hmul := mul_le_mul_of_nonneg_right hpow_le hBpos.le
      linarith
    have hgoal : f k ≤ C * ((k : ℝ) + 1) ^ n := by
      rw [show C * ((k : ℝ) + 1) ^ n =
          (2 * (((k : ℝ) + 1) ^ n * (2 * D) ^ n * (μ (Metric.ball (0 : V) 1)).toReal)) /
            (μ K).toReal by dsimp [C]; ring]
      exact (le_div_iff₀ hKpos).mpr hsum_real
    exact hgoal
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hG'0 : (μHE[n - 1]).real G' = 0
  · obtain ⟨k, hk⟩ := exists_ratio_le_of_poly_growth hf1 hfpoly zero_lt_one
    have hk_step := hstep_ineq ((k : ℝ) * (2 * D)) (by positivity)
    have hrew : (k : ℝ) * (2 * D) + 2 * D = ((k + 1 : ℕ) : ℝ) * (2 * D) := by push_cast; ring
    rw [hrew] at hk_step
    have hfk_pos : 0 < f k := lt_of_lt_of_le zero_lt_one (hf1 k)
    have hle0 : f k * (μHE[n - 1]).real G ≤ 0 := by
      rw [hG'0, mul_zero] at hk_step
      exact hk_step
    have hG0 : (μHE[n - 1]).real G ≤ 0 := nonpos_of_mul_nonpos_right hle0 hfk_pos
    linarith
  · have hG'_pos : 0 < (μHE[n - 1]).real G' :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hG'0)
    let ε : ℝ := δ / (μHE[n - 1]).real G'
    have hε_pos : 0 < ε := div_pos hδ hG'_pos
    obtain ⟨k, hk⟩ := exists_ratio_le_of_poly_growth hf1 hfpoly hε_pos
    have hk_step := hstep_ineq ((k : ℝ) * (2 * D)) (by positivity)
    have hrew : (k : ℝ) * (2 * D) + 2 * D = ((k + 1 : ℕ) : ℝ) * (2 * D) := by push_cast; ring
    rw [hrew] at hk_step
    have hfk_pos : 0 < f k := lt_of_lt_of_le zero_lt_one (hf1 k)
    have hchain : f k * (μHE[n - 1]).real G ≤ f k * ((1 + ε) * (μHE[n - 1]).real G') := by
      calc f k * (μHE[n - 1]).real G ≤ f (k + 1) * (μHE[n - 1]).real G' := hk_step
        _ ≤ ((1 + ε) * f k) * (μHE[n - 1]).real G' := mul_le_mul_of_nonneg_right hk hG'_pos.le
        _ = f k * ((1 + ε) * (μHE[n - 1]).real G') := by ring
    have hdiv := le_of_mul_le_mul_left hchain hfk_pos
    have hsimp : (1 + ε) * (μHE[n - 1]).real G' = (μHE[n - 1]).real G' + δ := by
      dsimp [ε]; field_simp [hG'_pos.ne']
    linarith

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
      rw [affineDim_def]
      exact (Submodule.finrank_le _).trans hdim1
    exact PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one hK.convex hK.isCompact
      (hKint.mono interior_subset) haff
  have hdim2 : 2 ≤ Module.finrank ℝ V := by omega
  obtain ⟨a₀, ha₀⟩ := hAne
  let A : Set V := (-a₀) +ᵥ A₀
  let B : Set V := (-a₀) +ᵥ B₀
  have h0A : (0 : V) ∈ A := ⟨a₀, ha₀, neg_add_cancel a₀⟩
  have hAc' : A.Countable := hAc.image ((-a₀) +ᵥ ·)
  have hBc' : B.Countable := hBc.image ((-a₀) +ᵥ ·)
  have hAdisj' : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)) := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
    have hne' : a₁ ≠ a₂ := fun heq ↦ hne (heq ▸ rfl)
    rw [vadd_assoc, vadd_assoc, interior_vadd_set (-a₀), interior_vadd_set (-a₀), Set.disjoint_left]
    rintro _ ⟨y, hy₁, rfl⟩ ⟨z, hz₂, heq⟩
    have hyz : z = y := by simpa [vadd_eq_add] using heq
    exact Set.disjoint_left.mp (hAdisj a₁ ha₁ a₂ ha₂ hne') hy₁ (hyz ▸ hz₂)
  have hBdisj' : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))) := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne
    have hne' : b₁ ≠ b₂ := fun heq ↦ hne (heq ▸ rfl)
    rw [vadd_assoc, vadd_assoc, interior_vadd_set (-a₀), interior_vadd_set (-a₀), Set.disjoint_left]
    rintro _ ⟨y, hy₁, rfl⟩ ⟨z, hz₂, heq⟩
    have hyz : z = y := by simpa [vadd_eq_add] using heq
    exact Set.disjoint_left.mp (hBdisj b₁ hb₁ b₂ hb₂ hne') hy₁ (hyz ▸ hz₂)
  have hUeq' : (⋃ a ∈ A, a +ᵥ K) = (⋃ b ∈ B, b +ᵥ (-K)) := by
    have hsh (S T : Set V) : (⋃ t ∈ (-a₀) +ᵥ T, t +ᵥ S) = (-a₀) +ᵥ (⋃ t ∈ T, t +ᵥ S) := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, y, hy, hxy⟩
        exact ⟨t + y, ⟨t, ht, y, hy, rfl⟩, by rw [← hxy]; abel⟩
      · rintro ⟨_, ⟨t, ht, y, hy, rfl⟩, hxy⟩
        exact ⟨-a₀ + t, ⟨t, ht, rfl⟩, y, hy, by rw [← hxy]; abel⟩
    rw [hsh, hsh, hUeq]
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  refine PaperLib.Convex.isCentrallySymmetric_of_forall_isFacet_area_opposite_eq hK hKint
    fun G hG v hv_norm hv_mem ↦ ?_
  have hle₁ := matched_cover_facet_area_le hK hKint hAc' hBc' h0A hAdisj' hBdisj' hUeq' hdim2
    hG hv_norm hv_mem
  have hG_pos : 0 < (μHE[Module.finrank ℝ V - 1]).real G :=
    ENNReal.toReal_pos
      (PaperLib.Convex.euclideanHausdorffMeasure_facet_pos hK hKint hG).ne'
      (PaperLib.Convex.euclideanHausdorffMeasure_facet_lt_top hK hKint hG).ne
  have hG'_pos : 0 < μHE[Module.finrank ℝ V - 1] (Convex.supportFaceSet K (-v)) :=
    (ENNReal.toReal_pos_iff.mp (hG_pos.trans_le hle₁)).1
  have hv_neg_norm : ‖-v‖ = 1 := by rw [norm_neg, hv_norm]
  have hG'_fac : IsFacet K (Convex.supportFaceSet K (-v)) :=
    PaperLib.Convex.isFacet_supportFaceSet_of_euclideanHausdorffMeasure_pos (by omega) hK hKint
      hv_neg_norm hG'_pos
  have hle₂ := matched_cover_facet_area_le hK hKint hAc' hBc' h0A hAdisj' hBdisj' hUeq' hdim2
    hG'_fac hv_neg_norm (by rw [mem_normalCone_iff])
  rw [neg_neg, ← (hK.normalCone_eq_ray_and_supportFaceSet_of_isFacet hKint hG hv_norm hv_mem).1]
    at hle₂
  exact le_antisymm hle₂ hle₁

end MatchedOppositeCover

/-! ### 4. Central Symmetry of Every Facet of a Convex Translational Tile -/

section FacetSymmetryTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma facet_isCentrallySymmetric_of_neg_eq
    {P T F : Set E} (h : IsTranslationalTilingData P T) (hP : IsPolytope P)
    (hnegP : -P = P) (hF : IsFacet P F) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  classical
  by_cases hdim2 : Module.finrank ℝ E ≤ 2
  · have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [← direction_affineSpan,
        h.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.nonempty_interior,
        AffineSubspace.direction_top, finrank_top]
    have hFdim : affineDim F ≤ 1 := by
      have := hF.finrank_vectorSpan
      rw [affineDim_def]
      omega
    exact PaperLib.Convex.isCentrallySymmetric_of_affineDim_le_one
      (hF.isFace.convex h.convex) (hF.isFace.isCompact h.isCompact) hF.nonempty hFdim
  obtain ⟨T', h0T', hT'⟩ := h.exists_zero_mem_shifts
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet h.nonempty_interior hF
  have hF_supp : F = Convex.supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet h.nonempty_interior hF hu_norm hu_mem).1
  obtain ⟨y₀, hy₀F⟩ := hF.nonempty
  let hF_val : ℝ := ⟪y₀, u⟫
  have hF_inner : ∀ x ∈ F, ⟪x, u⟫ = hF_val := fun x hxF ↦
    le_antisymm ((hu_mem hy₀F).2 x (hF.isFace.subset hxF))
      ((hu_mem hxF).2 y₀ (hF.isFace.subset hy₀F))
  have hnegF_supp : -F = Convex.supportFaceSet P (-u) := by
    have h1 := Convex.supportFaceSet_neg P u
    rw [hnegP, ← hF_supp] at h1
    rw [h1, neg_neg]
  have hnegF_fac : IsFacet P (-F) := by
    have h1 := isFacet_neg_iff (K := P) (G := F).mpr hF
    rwa [hnegP] at h1
  have hu_neg_norm : ‖-u‖ = 1 := by rw [norm_neg, hu_norm]
  have hu_neg_mem : -u ∈ normalCone P (-F) := by
    rw [mem_normalCone_iff, ← hnegF_supp]
  have hnegF_inner : ∀ x ∈ -F, ⟪x, u⟫ = -hF_val := fun x hx ↦ by
    have h := hF_inner (-x) hx
    rw [inner_neg_left] at h
    linarith
  let V := (ℝ ∙ u)ᗮ
  let φ : V → E := fun w ↦ hF_val • u + (w : E)
  let ψ : V →ᵃⁱ[ℝ] E :=
    (AffineIsometryEquiv.constVAdd ℝ E (hF_val • u)).toAffineIsometry.comp
      V.subtypeₗᵢ.toAffineIsometry
  have hψ_eq : ⇑ψ = φ := funext fun w ↦ by simp [ψ, φ, vadd_eq_add]
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦
    Subtype.ext (add_left_cancel heq)
  let K : Set V := φ ⁻¹' F
  have hφK : φ '' K = F := by
    ext x
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ?_⟩
    have hx_orth : x - hF_val • u ∈ V := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner x hx]
      ring
    exact ⟨⟨x - hF_val • u, hx_orth⟩, by simpa [K, φ] using hx, by simp [φ]⟩
  have hK_poly : IsPolytope K := by
    obtain ⟨S, hSF⟩ := hP.of_isFace hF.isFace
    have hSsub : (S : Set E) ⊆ F := hSF ▸ subset_convexHull ℝ (S : Set E)
    have hSorth (s : S) : s.1 - hF_val • u ∈ V := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hF_inner s.1 (hSsub s.2)]
      ring
    let S₀ : Finset V := Finset.univ.image (fun s : S ↦ (⟨s.1 - hF_val • u, hSorth s⟩ : V))
    refine ⟨S₀, ?_⟩
    have himg_S₀ : ψ.toAffineMap '' (S₀ : Set V) = (S : Set E) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        have hval : ψ.toAffineMap ⟨s.1 - hF_val • u, hSorth s⟩ = s.1 := by
          change φ ⟨s.1 - hF_val • u, hSorth s⟩ = s.1
          simp [φ]
        rw [hval]
        exact s.2
      · intro hxS
        refine ⟨⟨x - hF_val • u, hSorth ⟨x, hxS⟩⟩, ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, rfl⟩)
        · change φ ⟨x - hF_val • u, hSorth ⟨x, hxS⟩⟩ = x
          simp [φ]
    have himg_hull : φ '' convexHull ℝ (S₀ : Set V) = F := by
      rw [← hψ_eq]
      change ψ.toAffineMap '' convexHull ℝ (S₀ : Set V) = F
      rw [AffineMap.image_convexHull, himg_S₀, hSF]
    ext w
    rw [← hφ_inj.mem_set_image, himg_hull, ← hφK, hφ_inj.mem_set_image]
  have hK_int : (interior K).Nonempty := by
    have hdim_F : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ E - 1 := by
      have hfac := hF.finrank_vectorSpan
      have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
        rw [← direction_affineSpan,
          h.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.nonempty_interior,
          AffineSubspace.direction_top, finrank_top]
      omega
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
    have hfin_V : Module.finrank ℝ V = Module.finrank ℝ E - 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
      rw [finrank_span_singleton hu_ne] at h1
      dsimp only [V]
      omega
    have hmap_span : (vectorSpan ℝ K).map V.subtype = vectorSpan ℝ F := by
      have himgψ : ψ.toAffineMap '' K = F := by rwa [← hψ_eq] at hφK
      rw [← direction_affineSpan, ← direction_affineSpan, ← himgψ, ← AffineSubspace.map_span,
        AffineSubspace.map_direction]
      rfl
    have hfin_K : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ V := by
      rw [← Submodule.finrank_map_subtype_eq V (vectorSpan ℝ K), hmap_span, hdim_F, hfin_V]
    have hKne : K.Nonempty := by
      obtain ⟨w, hw, _⟩ := hφK.symm ▸ hy₀F
      exact ⟨w, hw⟩
    have haff_top : affineSpan ℝ K = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty
        (hKne.mono (subset_affineSpan ℝ K))).mp
          (by rw [direction_affineSpan]; exact Submodule.eq_top_of_finrank_eq hfin_K)
    exact hK_poly.convex.interior_nonempty_iff_affineSpan_eq_top.mpr haff_top
  have hφ_ri : φ '' interior K = intrinsicInterior ℝ F := by
    have haff_top : affineSpan ℝ K = ⊤ :=
      hK_poly.convex.interior_nonempty_iff_affineSpan_eq_top.mp hK_int
    have hri_K : intrinsicInterior ℝ K = interior K := by
      ext w
      rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
      simp [haff_top]
    have himgψ : ψ '' K = F := by rwa [hψ_eq]
    rw [← himgψ, AffineIsometry.intrinsicInterior_image, hri_K, hψ_eq]
  have hφ_vadd (a : V) (S : Set V) : φ '' (a +ᵥ S) = (a : E) +ᵥ (φ '' S) := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨φ w, ⟨w, hw, rfl⟩, ?_⟩
      simp only [φ, Submodule.coe_add]; abel
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨a + w, ⟨w, hw, rfl⟩, ?_⟩
      simp only [φ, Submodule.coe_add]; abel
  have hφ_neg (b : V) (S : Set V) :
      φ '' (b +ᵥ (-S)) = ((b : E) + (2 * hF_val) • u) +ᵥ (-(φ '' S)) := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_neg, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨-φ (-w), ⟨-w, hw, (neg_neg _).symm⟩, ?_⟩
      simp only [φ, Submodule.coe_add, Submodule.coe_neg]
      rw [two_mul, add_smul]
      abel
    · rintro ⟨z, ⟨w, hw, hneg⟩, rfl⟩
      have hz : z = -φ w := neg_eq_iff_eq_neg.mp hneg.symm
      refine ⟨b + (-w), ⟨-w, by simpa using hw, rfl⟩, ?_⟩
      rw [hz]
      simp only [φ, Submodule.coe_add, Submodule.coe_neg]
      rw [two_mul, add_smul]
      abel
  let A₀ : Set V := {a : V | (a : E) ∈ T'}
  let B₀ : Set V := {b : V | (b : E) + (2 * hF_val) • u ∈ T'}
  have h0A₀ : (0 : V) ∈ A₀ := by simpa [A₀] using h0T'
  have hA₀c : A₀.Countable := hT'.countable.preimage Subtype.val_injective
  have hB₀c : B₀.Countable :=
    hT'.countable.preimage (fun b₁ b₂ heq ↦ Subtype.ext (add_right_cancel heq))
  have hAdisj : ∀ a₁ ∈ A₀, ∀ a₂ ∈ A₀, a₁ ≠ a₂ →
      Disjoint (interior (a₁ +ᵥ K)) (interior (a₂ +ᵥ K)) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [interior_vadd_set, interior_vadd_set, Set.disjoint_left]
    intro w hw₁ hw₂
    have h1 : φ w ∈ (a₁ : E) +ᵥ intrinsicInterior ℝ F := by
      rw [← hφ_ri, ← hφ_vadd]; exact ⟨w, hw₁, rfl⟩
    have h2 : φ w ∈ (a₂ : E) +ᵥ intrinsicInterior ℝ F := by
      rw [← hφ_ri, ← hφ_vadd]; exact ⟨w, hw₂, rfl⟩
    exact Set.disjoint_left.mp
      (pairwise_disjoint_vadd_intrinsicInterior_facet hP hT'.nonempty_interior hT'.disjoint_interior
        hF (a₁ : E) ha₁ (a₂ : E) ha₂ (Subtype.coe_ne_coe.mpr hne)) h1 h2
  have hri_negF : intrinsicInterior ℝ (-F) = -(intrinsicInterior ℝ F) := by
    have h := (LinearIsometryEquiv.neg (R := ℝ) (E := E)).toLinearIsometry.toAffineIsometry
      |>.intrinsicInterior_image (s := F)
    simpa [Set.image_neg_eq_neg] using h
  have hBdisj : ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, b₁ ≠ b₂ →
      Disjoint (interior (b₁ +ᵥ (-K))) (interior (b₂ +ᵥ (-K))) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [interior_vadd_set, interior_vadd_set, Set.disjoint_left]
    intro w hw₁ hw₂
    have hint_neg : interior (-K) = -(interior K) := by
      have h := (Homeomorph.neg V).image_interior K
      simpa [Set.image_neg_eq_neg] using h.symm
    rw [hint_neg] at hw₁ hw₂
    have h1 : φ w ∈ ((b₁ : E) + (2 * hF_val) • u) +ᵥ intrinsicInterior ℝ (-F) := by
      rw [hri_negF, ← hφ_ri, ← hφ_neg]; exact ⟨w, hw₁, rfl⟩
    have h2 : φ w ∈ ((b₂ : E) + (2 * hF_val) • u) +ᵥ intrinsicInterior ℝ (-F) := by
      rw [hri_negF, ← hφ_ri, ← hφ_neg]; exact ⟨w, hw₂, rfl⟩
    have hneE : (b₁ : E) + (2 * hF_val) • u ≠ (b₂ : E) + (2 * hF_val) • u := fun heq ↦
      hne (Subtype.ext (add_right_cancel heq))
    exact Set.disjoint_left.mp
      (pairwise_disjoint_vadd_intrinsicInterior_facet hP hT'.nonempty_interior hT'.disjoint_interior
        hnegF_fac _ hb₁ _ hb₂ hneE) h1 h2
  have hUeq : (⋃ a ∈ A₀, a +ᵥ K) = (⋃ b ∈ B₀, b +ᵥ (-K)) := by
    have hUA_cl : IsClosed (⋃ a ∈ A₀, a +ᵥ K) :=
      isClosed_biUnion_vadd_of_disjoint_interior hK_poly.isCompact hK_int hA₀c hAdisj
    have hUB_cl : IsClosed (⋃ b ∈ B₀, b +ᵥ (-K)) :=
      isClosed_biUnion_vadd_of_disjoint_interior hK_poly.isCompact.neg
        (interior_neg_nonempty hK_int) hB₀c hBdisj
    have hcl_K : closure (interior K) = K := by
      rw [hK_poly.convex.closure_interior_eq_closure_of_nonempty_interior hK_int,
        hK_poly.isCompact.isClosed.closure_eq]
    have hcl_negK : closure (interior (-K)) = -K := by
      rw [hK_poly.convex.neg.closure_interior_eq_closure_of_nonempty_interior
          (interior_neg_nonempty hK_int),
        hK_poly.isCompact.neg.isClosed.closure_eq]
    refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion₂_subset fun a haA ↦ ?_
      have hsub_int : a +ᵥ interior K ⊆ ⋃ b ∈ B₀, b +ᵥ (-K) := by
        intro w hw
        have hφw : φ w ∈ (a : E) +ᵥ intrinsicInterior ℝ F := by
          rw [← hφ_ri, ← hφ_vadd]; exact ⟨w, hw, rfl⟩
        obtain ⟨s, hsT', _, hxs⟩ :=
          exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri hT' hP hF hu_norm hu_mem haA hφw
        rw [← hnegF_supp] at hxs
        have hφw_u : ⟪φ w, u⟫ = hF_val := by
          have hw_orth : ⟪(w : E), u⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
          simp [φ, inner_add_left, real_inner_smul_left, hu_norm, hw_orth]
        have hs_u : ⟪s, u⟫ = 2 * hF_val := by
          have h1 := hnegF_inner ((-s) +ᵥ φ w) (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxs)
          rw [vadd_eq_add, inner_add_left, inner_neg_left, hφw_u] at h1
          linarith
        have hb_orth : s - (2 * hF_val) • u ∈ V := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hs_u]
          ring
        let b : V := ⟨s - (2 * hF_val) • u, hb_orth⟩
        have hb_eq : (b : E) + (2 * hF_val) • u = s := sub_add_cancel s _
        have hbB : b ∈ B₀ := by simpa [B₀, hb_eq] using hsT'
        refine Set.mem_iUnion₂.mpr ⟨b, hbB, ?_⟩
        rw [← hφ_inj.mem_set_image, hφ_neg, hφK, hb_eq]
        exact hxs
      have hcl_vadd : closure (a +ᵥ interior K) = a +ᵥ K := by
        have h1 : a +ᵥ interior K = (Homeomorph.addLeft a) '' interior K := rfl
        have h2 : a +ᵥ K = (Homeomorph.addLeft a) '' K := rfl
        rw [h1, h2, ← (Homeomorph.addLeft a).image_closure, hcl_K]
      rw [← hcl_vadd]
      exact closure_minimal hsub_int hUB_cl
    · refine Set.iUnion₂_subset fun b hbB ↦ ?_
      have hsub_int : b +ᵥ interior (-K) ⊆ ⋃ a ∈ A₀, a +ᵥ K := by
        intro w hw
        have hint_neg : interior (-K) = -(interior K) := by
          have h := (Homeomorph.neg V).image_interior K
          simpa [Set.image_neg_eq_neg] using h.symm
        have hφw : φ w ∈ ((b : E) + (2 * hF_val) • u) +ᵥ intrinsicInterior ℝ (-F) := by
          rw [hri_negF, ← hφ_ri, ← hφ_neg, ← hint_neg]; exact ⟨w, hw, rfl⟩
        obtain ⟨s, hsT', _, hxs⟩ :=
          exists_mem_vadd_supportFaceSet_neg_of_mem_vadd_ri hT' hP hnegF_fac hu_neg_norm hu_neg_mem
            hbB hφw
        rw [neg_neg, ← hF_supp] at hxs
        have hφw_u : ⟪φ w, u⟫ = hF_val := by
          have hw_orth : ⟪(w : E), u⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
          simp [φ, inner_add_left, real_inner_smul_left, hu_norm, hw_orth]
        have hs_u : ⟪s, u⟫ = 0 := by
          have h1 := hF_inner ((-s) +ᵥ φ w) (Set.mem_vadd_set_iff_neg_vadd_mem.mp hxs)
          rw [vadd_eq_add, inner_add_left, inner_neg_left, hφw_u] at h1
          linarith
        have ha_orth : s ∈ V := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hs_u
        let a : V := ⟨s, ha_orth⟩
        have haA : a ∈ A₀ := hsT'
        refine Set.mem_iUnion₂.mpr ⟨a, haA, ?_⟩
        rw [← hφ_inj.mem_set_image, hφ_vadd, hφK]
        exact hxs
      have hcl_vadd : closure (b +ᵥ interior (-K)) = b +ᵥ (-K) := by
        have h1 : b +ᵥ interior (-K) = (Homeomorph.addLeft b) '' interior (-K) := rfl
        have h2 : b +ᵥ (-K) = (Homeomorph.addLeft b) '' (-K) := rfl
        rw [h1, h2, ← (Homeomorph.addLeft b).image_closure, hcl_negK]
      rw [← hcl_vadd]
      exact closure_minimal hsub_int hUA_cl
  have hK_sym : PaperLib.Convex.IsCentrallySymmetric K :=
    isCentrallySymmetric_of_matched_opposite_cover hK_poly hK_int hA₀c hB₀c ⟨0, h0A₀⟩
      hAdisj hBdisj hUeq
  obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hK_sym
  refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨φ c, fun x hx ↦ ?_⟩
  obtain ⟨w, hwK, rfl⟩ := hφK.symm ▸ hx
  have hcw : 2 • c - w ∈ K := hc w hwK
  have heq : 2 • φ c - φ w = φ (2 • c - w) := by
    simp only [φ, two_smul, Submodule.coe_add, Submodule.coe_sub]
    abel
  rw [heq]
  exact hφK ▸ ⟨2 • c - w, hcw, rfl⟩

/-- **Facet central symmetry of convex translational tiles** (McMullen 1980, Theorem 2): every facet
of a convex compact body with nonempty interior that tiles a finite-dimensional real inner product
space by a countable family of translates is centrally symmetric. -/
theorem IsTranslationalTilingData.facet_isCentrallySymmetric
    {P T F : Set E} (h : IsTranslationalTilingData P T) (hF : IsFacet P F) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  have hP : IsPolytope P := h.isPolytope
  have hPsym : PaperLib.Convex.IsCentrallySymmetric P := h.isCentrallySymmetric
  let c : E := Convex.symmetryCenter P
  let P₀ : Set E := (-c) +ᵥ P
  have hT₀ : IsTranslationalTilingData P₀ T := h.vadd_tile (-c)
  have hP₀ : IsPolytope P₀ := hT₀.isPolytope
  have hnegP₀ : -P₀ = P₀ := by
    ext x
    simp only [P₀, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    have h1 : c + (-x) ∈ P ↔ 2 • c - (c + (-x)) ∈ P := by
      constructor
      · intro hx; exact Convex.two_smul_symmetryCenter_sub_mem hPsym hx
      · intro hx
        have := Convex.two_smul_symmetryCenter_sub_mem hPsym hx
        convert this using 1; abel
    have h2 : 2 • c - (c + (-x)) = c + x := by rw [two_smul]; abel
    rwa [h2] at h1
  have hF₀ : IsFacet P₀ ((-c) +ᵥ F) := (isFacet_vadd (-c) P F).mpr hF
  have hsym₀ : PaperLib.Convex.IsCentrallySymmetric ((-c) +ᵥ F) :=
    facet_isCentrallySymmetric_of_neg_eq hT₀ hP₀ hnegP₀ hF₀
  exact (PaperLib.Convex.isCentrallySymmetric_vadd_iff (-c) F).mp hsym₀

end FacetSymmetryTheorem

end PaperLib.Geometry.Convex.Parallelohedron
