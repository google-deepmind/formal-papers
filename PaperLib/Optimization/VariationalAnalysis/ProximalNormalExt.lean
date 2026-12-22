/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Epigraph.Recession
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Basic
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generalized Lineality, Polar Cone Calculus, Proximal Normals, and Tangent–Normal Polarity

Variational geometry foundations in real normed and inner product spaces:
1. **Generalized lineality**: `Convex.linealitySpace`, `S + L(S) = S`, maximality, `L(K) = K ∩ -K`
   for convex cones, and basepoint invariance of tangent, Fréchet, limiting, proximal, and
   Clarke cones along `Convex.linealitySpace`.
2. **Polar cone calculus**: closure and convex-hull invariance of `Metric.polarCone`, Hilbert-space
   bipolarity for closed convex cones and general cones, and `(span A)ᗮ` lineality of polars.
3. **Proximal normal cones**: `innerProximalNormalCone` (factored onto
   `PaperLib.Optimization.proximalNormalCone`), convexity, local ball equivalence, nearest-point
   realization, inclusion in `innerFrechetNormalCone`, convex equality, and translation/lineality
   invariance.
4. **Cone normals and finite-dimensional polarity**: orthogonality and scaling along cones,
   `innerFrechetNormalCone S z = Metric.polarCone (posTangentConeAt S z)`, distance-gradient normal
   extraction via Lebourg's MVT on `Metric.infDist · S`, tangent–normal polarity
   `Metric.polarCone (innerLimitingNormalCone S z) = clarkeTangentCone S z`, and convexity of
   `clarkeTangentCone S z` for closed `S`.
5. **Nontrivial witnesses**: `parallelLinesSet`, `Set.Iic (0 : ℝ)`, and `cuspCurveSet` separating
   proximal from Fréchet normals.

## Main declarations

- `VariationalAnalysis.add_linealitySpace_eq`,
  `VariationalAnalysis.add_subset_iff_le_linealitySpace`,
  `VariationalAnalysis.coe_linealitySpace_of_cone`,
  `VariationalAnalysis.posTangentConeAt_add_mem_linealitySpace`,
  `VariationalAnalysis.frechetNormalCone_add_mem_linealitySpace`,
  `VariationalAnalysis.limitingNormalCone_add_mem_linealitySpace`,
  `VariationalAnalysis.innerFrechetNormalCone_add_mem_linealitySpace`,
  `VariationalAnalysis.innerLimitingNormalCone_add_mem_linealitySpace`,
  `VariationalAnalysis.clarkeTangentCone_add_mem_linealitySpace`.
- `VariationalAnalysis.polarCone_closure`, `VariationalAnalysis.polarCone_convexHull`,
  `VariationalAnalysis.polarCone_polarCone_of_isClosed_convex_cone`,
  `VariationalAnalysis.polarCone_polarCone_eq_closure_convexHull_of_cone`,
  `VariationalAnalysis.linealitySpace_polarCone_eq_orthogonal_span`.
- `VariationalAnalysis.innerProximalNormalCone`,
  `VariationalAnalysis.convex_innerProximalNormalCone`,
  `VariationalAnalysis.exists_pos_isMinOn_norm_of_mem_innerProximalNormalCone`,
  `VariationalAnalysis.innerProximalNormalCone_subset_innerFrechetNormalCone`,
  `VariationalAnalysis.innerProximalNormalCone_eq_innerFrechetNormalCone_of_convex`.
- `VariationalAnalysis.innerFrechetNormalCone_eq_polarCone_posTangentConeAt`,
  `VariationalAnalysis.innerFrechetNormalCone_posTangentConeAt_zero`,
  `VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_infDist_add_smul_ge`,
  `VariationalAnalysis.polarCone_innerLimitingNormalCone_eq_clarkeTangentCone`,
  `VariationalAnalysis.convex_clarkeTangentCone`.
- `VariationalAnalysis.parallelLinesSet`, `VariationalAnalysis.cuspCurveSet`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma isLocallyLipschitzWithAt_infDist {E : Type*} [NormedAddCommGroup E] (S : Set E)
    (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

/-! ### Part 1: Generalized Lineality Space and Translation Invariance -/

section LinealityAlgebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Set-addition invariance: `S + (Convex.linealitySpace S : Set E) = S`. -/
theorem add_linealitySpace_eq (S : Set E) : S + (Convex.linealitySpace S : Set E) = S :=
  Subset.antisymm (by rintro _ ⟨x, hx, l, hl, rfl⟩
                      simpa using (Convex.mem_linealitySpace_iff_forall.mp hl) x hx 1)
    fun x hx ↦ ⟨x, hx, 0, (Convex.linealitySpace S).zero_mem, add_zero x⟩

/-- `Convex.linealitySpace S` is the largest linear subspace `L` satisfying `S + L ⊆ S`. -/
theorem add_subset_iff_le_linealitySpace (S : Set E) (L : Submodule ℝ E) :
    S + (L : Set E) ⊆ S ↔ L ≤ Convex.linealitySpace S :=
  ⟨fun hL _ hv ↦ Convex.mem_linealitySpace_iff_forall.mpr fun x hx t ↦
      hL ⟨x, hx, t • _, L.smul_mem t hv, rfl⟩,
   fun hL ↦ (Set.add_subset_add_left hL).trans (add_linealitySpace_eq S).subset⟩

/-- Membership in `S` is invariant under shifts by `l ∈ Convex.linealitySpace S`. -/
theorem mem_add_iff_of_mem_linealitySpace {S : Set E} {l : E}
    (hl : l ∈ Convex.linealitySpace S) (z : E) : z + l ∈ S ↔ z ∈ S :=
  ⟨fun h ↦ by simpa [add_assoc] using (Convex.mem_linealitySpace_iff_forall.mp hl) (z + l) h (-1),
   fun h ↦ by simpa using (Convex.mem_linealitySpace_iff_forall.mp hl) z h 1⟩

/-- Translating `S` by any `l ∈ Convex.linealitySpace S` fixes `S`. -/
theorem translate_eq_self_of_mem_linealitySpace {S : Set E} {l : E}
    (hl : l ∈ Convex.linealitySpace S) : (· + l) '' S = S := by
  ext z; refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (mem_add_iff_of_mem_linealitySpace hl x).mpr hx,
    fun hz ↦ ⟨z - l, ?_, sub_add_cancel z l⟩⟩
  simpa [sub_eq_add_neg] using (Convex.mem_linealitySpace_iff_forall.mp hl) z hz (-1)

/-- For a nonempty convex cone `K` (`∀ c ≥ 0, ∀ x ∈ K, c • x ∈ K`), `L(K) = K ∩ -K`. -/
theorem coe_linealitySpace_of_cone {K : Set E} (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) :
    (Convex.linealitySpace K : Set E) = K ∩ -K := by
  obtain ⟨x₀, hx₀⟩ := hne; have h0 : (0 : E) ∈ K := by simpa using hcone 0 le_rfl x₀ hx₀
  ext v; simp only [SetLike.mem_coe, Convex.mem_linealitySpace_iff_forall, mem_inter_iff,
    Set.mem_neg]
  refine ⟨fun hv ↦ ⟨by simpa using hv 0 h0 1, by simpa using hv 0 h0 (-1)⟩, ?_⟩
  rintro ⟨hv, hnv⟩ x hx t
  have htv : t • v ∈ K := by
    rcases le_or_gt 0 t with ht | ht
    · exact hcone t ht v hv
    · simpa [smul_neg, neg_smul] using hcone (-t) (by linarith) (-v) hnv
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (t • v) ∈ K :=
    hconv hx htv (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _ hmid

end LinealityAlgebra

section LinealityInvariance
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifting the base point by `l ∈ Convex.linealitySpace S` preserves `posTangentConeAt S`. -/
theorem posTangentConeAt_add_mem_linealitySpace {S : Set E} {z l : E}
    (hl : l ∈ Convex.linealitySpace S) : posTangentConeAt S (z + l) = posTangentConeAt S z := by
  conv_lhs => rw [← translate_eq_self_of_mem_linealitySpace hl]
  exact posTangentConeAt_translate S z l

/-- Shifting the base point by `l ∈ Convex.linealitySpace S` preserves `frechetNormalCone S`. -/
theorem frechetNormalCone_add_mem_linealitySpace {S : Set E} {z l : E}
    (hl : l ∈ Convex.linealitySpace S) : frechetNormalCone S (z + l) = frechetNormalCone S z := by
  ext ξ; simp only [mem_frechetNormalCone_iff_exists_pos, mem_add_iff_of_mem_linealitySpace hl]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦ ⟨fun h y hy hn ↦ ?_, fun h y hy hn ↦ ?_⟩
  · simpa [add_sub_add_right_eq_sub] using h (y + l)
      ((mem_add_iff_of_mem_linealitySpace hl y).mpr hy)
      (by simpa [add_sub_add_right_eq_sub] using hn)
  · have heq : (y - l) - z = y - (z + l) := by abel
    have hmem : y - l ∈ S := by
      simpa [sub_eq_add_neg] using (Convex.mem_linealitySpace_iff_forall.mp hl) y hy (-1)
    simpa [heq] using h (y - l) hmem (by rwa [heq])

/-- Shifting the base point by `l ∈ Convex.linealitySpace S` preserves `limitingNormalCone S`. -/
theorem limitingNormalCone_add_mem_linealitySpace {S : Set E} {z l : E}
    (hl : l ∈ Convex.linealitySpace S) : limitingNormalCone S (z + l) = limitingNormalCone S z := by
  have aux {a b : E} (hab : b ∈ Convex.linealitySpace S) :
      limitingNormalCone S (a + b) ⊆ limitingNormalCone S a := fun ξ ⟨u, η, hmem, hu, hη⟩ ↦
    ⟨fun n ↦ u n - b, η, fun n ↦ by
      have hm := hmem n
      rwa [← frechetNormalCone_add_mem_linealitySpace ((Convex.linealitySpace S).neg_mem hab),
        ← sub_eq_add_neg] at hm, by simpa using hu.sub_const b, hη⟩
  exact Subset.antisymm (aux hl)
    (by simpa [add_assoc] using aux ((Convex.linealitySpace S).neg_mem hl) (a := z + l))

end LinealityInvariance

section LinealityInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `innerFrechetNormalCone S`. -/
theorem innerFrechetNormalCone_add_mem_linealitySpace {S : Set H} {z l : H}
    (hl : l ∈ Convex.linealitySpace S) :
    innerFrechetNormalCone S (z + l) = innerFrechetNormalCone S z := by
  ext v; simp [mem_innerFrechetNormalCone_iff, frechetNormalCone_add_mem_linealitySpace hl]

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `innerLimitingNormalCone S`. -/
theorem innerLimitingNormalCone_add_mem_linealitySpace {S : Set H} {z l : H}
    (hl : l ∈ Convex.linealitySpace S) :
    innerLimitingNormalCone S (z + l) = innerLimitingNormalCone S z := by
  ext v; simp [mem_innerLimitingNormalCone_iff, limitingNormalCone_add_mem_linealitySpace hl]

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `clarkeTangentCone S`. -/
theorem clarkeTangentCone_add_mem_linealitySpace {S : Set H} {z l : H}
    (hl : l ∈ Convex.linealitySpace S) : clarkeTangentCone S (z + l) = clarkeTangentCone S z := by
  have aux {a b : H} (hab : b ∈ Convex.linealitySpace S) :
      clarkeTangentCone S a ⊆ clarkeTangentCone S (a + b) := fun v hv ↦ by
    refine ⟨(mem_add_iff_of_mem_linealitySpace hab a).mpr hv.1, fun ε hε ↦ ?_⟩
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp (hv.2 ε hε)
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hP; rw [Filter.eventually_prod_iff]
    refine ⟨(· ∈ Metric.ball (a + b) r ∩ S), inter_mem (nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (a + b) hr)) self_mem_nhdsWithin, Q, hQ, fun {x} hx {t} ht ↦ ?_⟩
    have hsub : x - b - a = x - (a + b) := by abel
    have hx_sub : x - b ∈ Metric.ball a r ∩ S := ⟨by
      simpa [Metric.mem_ball, dist_eq_norm, hsub] using hx.1,
      by simpa [sub_eq_add_neg] using (Convex.mem_linealitySpace_iff_forall.mp hab) x hx.2 (-1)⟩
    obtain ⟨w, hw_norm, hw_mem⟩ := hPQ (hr_sub hx_sub) ht
    exact ⟨w, hw_norm, by rwa [show x + t • w = ((x - b) + t • w) + b by abel,
      mem_add_iff_of_mem_linealitySpace hab]⟩
  exact Subset.antisymm
    (by simpa [add_assoc] using aux ((Convex.linealitySpace S).neg_mem hl) (a := z + l)) (aux hl)

end LinealityInner

/-! ### Part 2: Polar Cone Calculus and Bipolar Duality -/

section PolarConeCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Taking the polar cone ignores closure. -/
@[simp] theorem polarCone_closure (K : Set H) :
    Metric.polarCone (closure K) = Metric.polarCone K := by
  refine Subset.antisymm (Metric.polarCone_antitone subset_closure) fun v hv ↦ ?_
  rw [Metric.mem_polarCone_iff] at hv ⊢
  have hcl : IsClosed {y : H | ⟪v, y⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  exact fun _ hw ↦ hcl.closure_subset_iff.mpr (fun y hy ↦ hv y hy) hw

/-- Taking the polar cone ignores the convex hull. -/
@[simp] theorem polarCone_convexHull (K : Set H) :
    Metric.polarCone (convexHull ℝ K) = Metric.polarCone K := by
  refine Subset.antisymm (Metric.polarCone_antitone (subset_convexHull ℝ K)) fun v hv ↦ ?_
  rw [Metric.mem_polarCone_iff] at hv ⊢
  have hconv : Convex ℝ {y : H | ⟪v, y⟫_ℝ ≤ 0} := fun _ hx _ hy _ _ ha hb _ ↦ by
    change ⟪v, _ • _ + _ • _⟫_ℝ ≤ 0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  exact fun _ hw ↦ convexHull_min (fun _ hy ↦ hv _ hy) hconv hw

/-- Taking the polar cone ignores closed convex hulls. -/
theorem polarCone_closure_convexHull (K : Set H) :
    Metric.polarCone (closure (convexHull ℝ K)) = Metric.polarCone K := by
  rw [polarCone_closure, polarCone_convexHull]

/-- Every set is contained in its bipolar cone. -/
theorem subset_polarCone_polarCone (K : Set H) : K ⊆ Metric.polarCone (Metric.polarCone K) := by
  intro x hx; rw [Metric.mem_polarCone_iff]
  exact fun v hv ↦ (real_inner_comm v x).symm ▸ (Metric.mem_polarCone_iff.mp hv x hx)

/-- **Bipolar theorem** for nonempty closed convex cones in a Hilbert space `H`. -/
theorem polarCone_polarCone_of_isClosed_convex_cone [CompleteSpace H] {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) :
    Metric.polarCone (Metric.polarCone K) = K := by
  obtain ⟨x₀, hx₀⟩ := hne
  let C : ProperCone ℝ H :=
    { toSubmodule :=
        { carrier := K
          zero_mem' := by simpa using hcone 0 le_rfl x₀ hx₀
          add_mem' := fun {a b} ha hb ↦ by
            have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ K :=
              hconv ha hb (by norm_num) (by norm_num) (by norm_num)
            simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _ hmid
          smul_mem' := fun c _ hx ↦ hcone c.val c.val_nonneg _ hx }
      isClosed' := hclosed }
  have hpol (P : ProperCone ℝ H) : Metric.polarCone (P : Set H) = (P.polar : Set H) := by
    ext v; rw [Metric.mem_polarCone_iff, SetLike.mem_coe, ProperCone.mem_polar_iff]
    exact forall₂_congr fun x _ ↦ real_inner_comm v x ▸ Iff.rfl
  change Metric.polarCone (Metric.polarCone (C : Set H)) = (C : Set H)
  rw [hpol C, hpol C.polar, ProperCone.polar_polar]

/-- Bipolar of any nonempty cone in a Hilbert space equals its closed convex hull. -/
theorem polarCone_polarCone_eq_closure_convexHull_of_cone [CompleteSpace H] {K : Set H}
    (hne : K.Nonempty) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) :
    Metric.polarCone (Metric.polarCone K) = closure (convexHull ℝ K) := by
  have hcl : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ closure (convexHull ℝ K),
      c • x ∈ closure (convexHull ℝ K) := fun c hc x hx ↦ by
    have hch : ∀ y ∈ convexHull ℝ K, c • y ∈ convexHull ℝ K := fun y hy ↦ by
      let L : H →ₗ[ℝ] H := LinearMap.lsmul ℝ H c
      exact convexHull_mono (by rintro _ ⟨z, hz, rfl⟩; exact hcone c hc z hz)
        ((L.image_convexHull K) ▸ mem_image_of_mem L hy)
    exact (isClosed_closure.preimage (continuous_const_smul c)).closure_subset_iff.mpr
      (fun y hy ↦ subset_closure (hch y hy)) hx
  rw [← polarCone_closure_convexHull K]
  exact polarCone_polarCone_of_isClosed_convex_cone
    (hne.mono ((subset_convexHull ℝ K).trans subset_closure))
    isClosed_closure (convex_convexHull ℝ K).closure hcl

/-- The generalized lineality space of `Metric.polarCone A` is `(Submodule.span ℝ A)ᗮ`. -/
theorem linealitySpace_polarCone_eq_orthogonal_span (A : Set H) :
    Convex.linealitySpace (Metric.polarCone A) = (Submodule.span ℝ A)ᗮ := by
  ext v; rw [Convex.mem_linealitySpace_iff_forall, Submodule.mem_orthogonal']
  refine ⟨fun hv u hu ↦ ?_, fun hv x hx t ↦ ?_⟩
  · refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun r _ _ h ↦ by rw [real_inner_smul_right, h, mul_zero]) hu
    have h1 := Metric.mem_polarCone_iff.mp (hv 0 (Metric.zero_mem_polarCone A) 1) a ha
    have h2 := Metric.mem_polarCone_iff.mp (hv 0 (Metric.zero_mem_polarCone A) (-1)) a ha
    simp only [zero_add, one_smul, neg_smul, inner_neg_left] at h1 h2
    linarith [real_inner_comm a v]
  · rw [Metric.mem_polarCone_iff]; intro a ha
    rw [inner_add_left, real_inner_smul_left,
      show ⟪v, a⟫_ℝ = 0 from real_inner_comm a v ▸ hv a (Submodule.subset_span ha),
      mul_zero, add_zero]; exact Metric.mem_polarCone_iff.mp hx a ha

end PolarConeCalculus

/-! ### Part 3: Proximal Normal Cone -/

section ProximalNormalCone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The proximal normal cone `\widehat{N}_S^p(z)` to `S : Set H` at `z : H`, factored onto
`PaperLib.Optimization.proximalNormalCone`. -/
@[expose]
def innerProximalNormalCone (S : Set H) (z : H) : Set H :=
  PaperLib.Optimization.proximalNormalCone S z

/-- Definitional unfolding of `VariationalAnalysis.innerProximalNormalCone`. -/
theorem innerProximalNormalCone_def (S : Set H) (z : H) :
    innerProximalNormalCone S z =
      {v | z ∈ S ∧ ∃ γ > (0 : ℝ), ∀ y ∈ S, ⟪v, y - z⟫_ℝ ≤ γ * ‖y - z‖ ^ 2} := by
  ext v
  exact PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_norm_sq

/-- Membership characterization for `VariationalAnalysis.innerProximalNormalCone`. -/
@[grind =] theorem mem_innerProximalNormalCone_iff {S : Set H} {z v : H} :
    v ∈ innerProximalNormalCone S z ↔
      z ∈ S ∧ ∃ γ > (0 : ℝ), ∀ y ∈ S, ⟪v, y - z⟫_ℝ ≤ γ * ‖y - z‖ ^ 2 :=
  PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_norm_sq

/-- Outside `S`, `innerProximalNormalCone S z` is empty. -/
theorem innerProximalNormalCone_of_notMem {S : Set H} {z : H} (hz : z ∉ S) :
    innerProximalNormalCone S z = ∅ :=
  PaperLib.Optimization.proximalNormalCone_of_notMem hz

/-- Zero belongs to `innerProximalNormalCone S z` iff `z ∈ S`. -/
@[grind =] theorem zero_mem_innerProximalNormalCone_iff {S : Set H} {z : H} :
    (0 : H) ∈ innerProximalNormalCone S z ↔ z ∈ S :=
  PaperLib.Optimization.zero_mem_proximalNormalCone_iff

/-- `innerProximalNormalCone S z` is closed under addition. -/
theorem add_mem_innerProximalNormalCone {S : Set H} {z v₁ v₂ : H}
    (h₁ : v₁ ∈ innerProximalNormalCone S z) (h₂ : v₂ ∈ innerProximalNormalCone S z) :
    v₁ + v₂ ∈ innerProximalNormalCone S z :=
  PaperLib.Optimization.add_mem_proximalNormalCone h₁ h₂

/-- `innerProximalNormalCone S z` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_innerProximalNormalCone {S : Set H} {z v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ innerProximalNormalCone S z) : c • v ∈ innerProximalNormalCone S z :=
  PaperLib.Optimization.smul_mem_proximalNormalCone hc hv

/-- `innerProximalNormalCone S z` is convex. -/
theorem convex_innerProximalNormalCone (S : Set H) (z : H) :
    Convex ℝ (innerProximalNormalCone S z) :=
  PaperLib.Optimization.convex_proximalNormalCone S z

/-- Local ball equivalence for `innerProximalNormalCone`. -/
theorem mem_innerProximalNormalCone_iff_exists_pos {S : Set H} {z v : H} :
    v ∈ innerProximalNormalCone S z ↔
      z ∈ S ∧ ∃ δ > (0 : ℝ), ∃ γ > (0 : ℝ),
        ∀ y ∈ S, ‖y - z‖ < δ → ⟪v, y - z⟫_ℝ ≤ γ * ‖y - z‖ ^ 2 :=
  PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_ball

/-- Nearest-point proximal normal inclusion. -/
theorem sub_mem_innerProximalNormalCone_of_isMinOn_norm {S : Set H} {x z : H}
    (hz : z ∈ S) (hmin : ∀ y ∈ S, ‖x - z‖ ≤ ‖x - y‖) : x - z ∈ innerProximalNormalCone S z :=
  PaperLib.Optimization.sub_mem_proximalNormalCone_of_mem_metricProjSet
    (Metric.mem_metricProjSet_iff.mpr ⟨hz, fun y hy ↦ by
      simpa only [dist_eq_norm] using hmin y hy⟩)

/-- Any proximal normal is realized by a nearest-point projection along `z + t • v`. -/
theorem exists_pos_isMinOn_norm_of_mem_innerProximalNormalCone {S : Set H} {z v : H}
    (hv : v ∈ innerProximalNormalCone S z) :
    ∃ t > (0 : ℝ), ∀ y ∈ S, ‖(z + t • v) - z‖ ≤ ‖(z + t • v) - y‖ := by
  obtain ⟨t, ht, hproj⟩ :=
    PaperLib.Optimization.mem_proximalNormalCone_iff_exists_pos_metricProjSet.mp hv
  exact ⟨t, ht, fun y hy ↦ by
    simpa only [dist_eq_norm] using (Metric.mem_metricProjSet_iff.mp hproj).2 y hy⟩

/-- Every proximal normal belongs to the primal Fréchet normal cone. -/
theorem innerProximalNormalCone_subset_innerFrechetNormalCone (S : Set H) (z : H) :
    innerProximalNormalCone S z ⊆ innerFrechetNormalCone S z :=
  PaperLib.Optimization.proximalNormalCone_subset_innerFrechetNormalCone S z

/-- For convex `S`, `innerProximalNormalCone S z = innerFrechetNormalCone S z`. -/
theorem innerProximalNormalCone_eq_innerFrechetNormalCone_of_convex {S : Set H} (hS : Convex ℝ S)
    (z : H) : innerProximalNormalCone S z = innerFrechetNormalCone S z := by
  refine Subset.antisymm (innerProximalNormalCone_subset_innerFrechetNormalCone S z) fun v hv ↦ ?_
  rw [mem_innerFrechetNormalCone_iff] at hv
  exact ⟨hv.1, 0, le_rfl, fun y hy ↦ by
    simpa using (mem_frechetNormalCone_iff_of_convex hS hv.1).mp hv y hy⟩

/-- Translation invariance of `innerProximalNormalCone`. -/
theorem innerProximalNormalCone_translate (S : Set H) (z a : H) :
    innerProximalNormalCone ((· + a) '' S) (z + a) = innerProximalNormalCone S z := by
  ext v
  exact PaperLib.Optimization.proximalNormalCone_translate S z a v

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `innerProximalNormalCone S`. -/
theorem innerProximalNormalCone_add_mem_linealitySpace {S : Set H} {z l : H}
    (hl : l ∈ Convex.linealitySpace S) :
    innerProximalNormalCone S (z + l) = innerProximalNormalCone S z := by
  conv_lhs => rw [← translate_eq_self_of_mem_linealitySpace hl]
  exact innerProximalNormalCone_translate S z l

end ProximalNormalCone

/-! ### Part 4: Cone Normals and Finite-Dimensional Polarity Bridges -/

section ConeNormals
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation invariance of `frechetNormalCone`. -/
theorem frechetNormalCone_translate (S : Set E) (z a : E) :
    frechetNormalCone ((· + a) '' S) (z + a) = frechetNormalCone S z := by
  ext ξ; simp only [mem_frechetNormalCone_iff_exists_pos, mem_image]
  refine and_congr ⟨fun ⟨x, hx, hxa⟩ ↦ add_right_cancel hxa ▸ hx, fun hz ↦ ⟨z, hz, rfl⟩⟩ ?_
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    ⟨fun h y hy hn ↦ ?_, fun h y hy hn ↦ ?_⟩
  · simpa [add_sub_add_right_eq_sub] using h (y + a) ⟨y, hy, rfl⟩
      (by simpa [add_sub_add_right_eq_sub] using hn)
  · rcases hy with ⟨y₀, hy₀, rfl⟩
    simpa [add_sub_add_right_eq_sub] using h y₀ hy₀ (by simpa [add_sub_add_right_eq_sub] using hn)

/-- Any Fréchet normal to a cone `K` at `q ∈ K` vanishes at `q`. -/
theorem apply_eq_zero_of_mem_frechetNormalCone_cone {K : Set E}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) {q : E} (hq : q ∈ K)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ frechetNormalCone K q) : ξ q = 0 := by
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → s * ξ q ≤ 0 := fun s hs ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.mp hξ).2
      (ε / (‖q‖ + 1)) (div_pos hε (by positivity))
    let t : ℝ := min (1 / 2) (δ / (2 * (‖q‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hts_pos : 0 < 1 + t * s := by
      rcases hs with rfl | rfl <;> linarith [min_le_left (1 / 2) (δ / (2 * (‖q‖ + 1)))]
    have hsub : (1 + t * s) • q - q = (t * s) • q := by rw [add_smul, one_smul]; abel
    have habs : |t * s| = t := by rcases hs with rfl | rfl <;> simp [abs_of_pos ht_pos]
    have hnorm : ‖(1 + t * s) • q - q‖ < δ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, habs]
      have h1 : t * ‖q‖ ≤ (δ / (2 * (‖q‖ + 1))) * (‖q‖ + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      exact (h1.trans_eq (by field_simp)).trans_lt (half_lt_self hδ)
    have h1 := hball ((1 + t * s) • q) (hcone (1 + t * s) hts_pos q hq) hnorm
    rw [hsub, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, habs] at h1
    have hmul : (ε / (‖q‖ + 1)) * (t * ‖q‖) ≤ (ε / (‖q‖ + 1)) * (t * (‖q‖ + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) (by positivity)
    have hrhs : (ε / (‖q‖ + 1)) * (t * (‖q‖ + 1)) = t * ε := by field_simp
    exact (mul_le_mul_iff_right₀ ht_pos).mp (by linarith)
  linarith [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)]

/-- Positive scaling invariance of `frechetNormalCone` along a cone `K`. -/
theorem frechetNormalCone_cone_smul {K : Set E}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) {c : ℝ} (hc : 0 < c) (q : E) :
    frechetNormalCone K (c • q) = frechetNormalCone K q := by
  have aux {a : ℝ} (ha : 0 < a) (p : E) :
      frechetNormalCone K p ⊆ frechetNormalCone K (a • p) := fun ξ hξ ↦ by
    rw [mem_frechetNormalCone_iff_exists_pos] at hξ ⊢
    refine ⟨hcone a ha p hξ.1, fun ε hε ↦ ?_⟩; obtain ⟨δ, hδ, hball⟩ := hξ.2 ε hε
    refine ⟨a * δ, mul_pos ha hδ, fun y hy hnorm ↦ ?_⟩
    have heq : a⁻¹ • y - p = a⁻¹ • (y - a • p) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    have hnorm' : ‖a⁻¹ • y - p‖ < δ := by
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      exact (mul_lt_mul_of_pos_left hnorm (inv_pos.mpr ha)).trans_eq (by field_simp)
    have h1 := hball (a⁻¹ • y) (hcone a⁻¹ (inv_pos.mpr ha) y hy) hnorm'
    rw [heq, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at h1
    calc ξ (y - a • p) = a * (a⁻¹ * ξ (y - a • p)) := by field_simp [ha.ne']
      _ ≤ a * (ε * (a⁻¹ * ‖y - a • p‖)) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = ε * ‖y - a • p‖ := by field_simp [ha.ne']
  exact Subset.antisymm
    (by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using aux (inv_pos.mpr hc) (c • q)) (aux hc q)

end ConeNormals

section PolarityGeneral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Translation invariance of `innerFrechetNormalCone`. -/
theorem innerFrechetNormalCone_translate (S : Set H) (z a : H) :
    innerFrechetNormalCone ((· + a) '' S) (z + a) = innerFrechetNormalCone S z := by
  ext v; rw [mem_innerFrechetNormalCone_iff, mem_innerFrechetNormalCone_iff,
    frechetNormalCone_translate]

/-- Any primal Fréchet normal to a cone `K` at `q ∈ K` is orthogonal to `q`. -/
theorem inner_eq_zero_of_mem_innerFrechetNormalCone_cone {K : Set H}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) {q v : H} (hq : q ∈ K)
    (hv : v ∈ innerFrechetNormalCone K q) : ⟪v, q⟫_ℝ = 0 :=
  apply_eq_zero_of_mem_frechetNormalCone_cone hcone hq hv

/-- Positive scaling invariance of `innerFrechetNormalCone` along a cone `K`. -/
theorem innerFrechetNormalCone_cone_smul {K : Set H}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) {c : ℝ} (hc : 0 < c) (q : H) :
    innerFrechetNormalCone K (c • q) = innerFrechetNormalCone K q := by
  ext v; simp [mem_innerFrechetNormalCone_iff, frechetNormalCone_cone_smul hcone hc q]

/-- For a cone `K`, `innerFrechetNormalCone K q ⊆ innerLimitingNormalCone K 0`. -/
theorem innerFrechetNormalCone_cone_subset_innerLimitingNormalCone_zero {K : Set H}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) (q : H) :
    innerFrechetNormalCone K q ⊆ innerLimitingNormalCone K 0 := fun v hv ↦
  ⟨fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • q, fun _ ↦ innerSL ℝ v,
    fun n ↦ (frechetNormalCone_cone_smul hcone (inv_nat_pos n) q).symm ▸ hv,
    by simpa [zero_smul] using tendsto_inv_nat.smul_const q, tendsto_const_nhds⟩

/-- For a cone `K`, `innerLimitingNormalCone K q ⊆ innerLimitingNormalCone K 0`. -/
theorem innerLimitingNormalCone_cone_subset_zero {K : Set H}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) (q : H) :
    innerLimitingNormalCone K q ⊆ innerLimitingNormalCone K 0 := by
  rintro v ⟨u, η, hmem, _, hη⟩
  let α : ℕ → ℝ := fun n ↦ (1 : ℝ) / (((n : ℝ) + 1) * (‖u n‖ + 1))
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by dsimp [α]; positivity
  refine ⟨fun n ↦ α n • u n, η,
    fun n ↦ (frechetNormalCone_cone_smul hcone (hα_pos n) (u n)).symm ▸ hmem n, ?_, hη⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_inv_nat
  rw [norm_smul, Real.norm_of_nonneg (hα_pos n).le]
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖u n‖ ≤ ‖u n‖ + 1) (hα_pos n).le).trans_eq
    (by dsimp [α]; field_simp)

/-- For any cone `K` containing `0`, `innerFrechetNormalCone K 0 = Metric.polarCone K`. -/
theorem innerFrechetNormalCone_cone_zero {K : Set H} (h0 : (0 : H) ∈ K)
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) :
    innerFrechetNormalCone K 0 = Metric.polarCone K := by
  ext v; rw [mem_innerFrechetNormalCone_iff_exists_pos, Metric.mem_polarCone_iff]
  refine ⟨fun ⟨_, h⟩ y hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
    fun hv ↦ ⟨h0, fun _ _ ↦ ⟨1, zero_lt_one, fun y hy _ ↦
      by simpa using (hv y hy).trans (by positivity)⟩⟩⟩
  rw [zero_add]; obtain ⟨δ, hδ, hball⟩ := h (ε / (‖y‖ + 1)) (div_pos hε (by positivity))
  let t : ℝ := δ / (2 * (‖y‖ + 1)); have ht_pos : 0 < t := div_pos hδ (by positivity)
  have hty : t * (‖y‖ + 1) = δ / 2 := by dsimp [t]; field_simp
  have hnorm : ‖t • y - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact ((mul_le_mul_of_nonneg_left (by linarith) ht_pos.le).trans_eq hty).trans_lt
      (half_lt_self hδ)
  have h1 := hball (t • y) (hcone t ht_pos y hy) hnorm
  rw [sub_zero, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
  have hmul : (ε / (‖y‖ + 1)) * (t * ‖y‖) ≤ (ε / (‖y‖ + 1)) * (t * (‖y‖ + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) (by positivity)
  have hrhs : (ε / (‖y‖ + 1)) * (t * (‖y‖ + 1)) = t * ε := by field_simp
  exact (mul_le_mul_iff_right₀ ht_pos).mp (h1.trans (hmul.trans_eq hrhs))

/-- `innerFrechetNormalCone S z ⊆ Metric.polarCone (posTangentConeAt S z)`. -/
theorem innerFrechetNormalCone_subset_polarCone_posTangentConeAt (S : Set H) (z : H) :
    innerFrechetNormalCone S z ⊆ Metric.polarCone (posTangentConeAt S z) := fun _ hv ↦ by
  rw [Metric.mem_polarCone_iff]
  exact fun _ hw ↦ apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hv hw

/-- `clarkeTangentCone S z ⊆ Metric.polarCone (innerLimitingNormalCone S z)`. -/
theorem clarkeTangentCone_subset_polarCone_innerLimitingNormalCone (S : Set H) (z : H) :
    clarkeTangentCone S z ⊆ Metric.polarCone (innerLimitingNormalCone S z) := fun w hw ↦ by
  rw [Metric.mem_polarCone_iff]; intro v hv; rw [real_inner_comm]
  rcases hv with ⟨u, η, hmem, hu, hη⟩
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (w' : H), k ≤ n ∧ ‖w' - w‖ < (1 : ℝ) / (k + 1) ∧
      η n w' ≤ (1 : ℝ) / (k + 1) * ‖w'‖ := fun k ↦ by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
      Filter.eventually_prod_iff.mp (hw.2 ((1 : ℝ) / (k + 1)) (inv_nat_pos k))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hP
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds z hδ))
    let n : ℕ := max k N
    obtain ⟨δη, hδη, hηball⟩ := (mem_frechetNormalCone_iff_exists_pos.mp (hmem n)).2
      ((1 : ℝ) / (k + 1)) (inv_nat_pos k)
    obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhdsWithin_iff.mp hQ
    let t : ℝ := min (r / 2) (δη / (2 * (‖w‖ + 2)))
    have ht_pos : 0 < t := lt_min (half_pos hr) (div_pos hδη (by positivity))
    obtain ⟨w', hw'_norm, hw'_mem⟩ := hPQ (hball ⟨hN n (le_max_right _ _), (hmem n).1⟩)
      (hrQ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
               exact (min_le_left _ _).trans_lt (half_lt_self hr), ht_pos⟩)
    have hw'_le : ‖w'‖ ≤ ‖w‖ + 1 := by
      have hk1 : (1 : ℝ) / (k + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (w' - w) w
        _ ≤ 1 + ‖w‖ := by linarith
        _ = ‖w‖ + 1 := add_comm 1 ‖w‖
    have hstep : ‖(u n + t • w') - u n‖ < δη := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖w'‖ ≤ (δη / (2 * (‖w‖ + 2))) * (‖w‖ + 2) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
        _ = δη / 2 := by field_simp
        _ < δη := half_lt_self hδη
    have hineq := hηball (u n + t • w') hw'_mem hstep
    rw [add_sub_cancel_left, (η n).map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hineq
    exact ⟨n, w', le_max_left _ _, hw'_norm, by nlinarith [ht_pos]⟩
  choose nSeq wSeq hn_ge hw_norm hη_bound using hex
  have hw_tend : Tendsto wSeq atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_norm k).le) tendsto_inv_nat
  have heval : Tendsto (fun k ↦ η (nSeq k) (wSeq k)) atTop (𝓝 ((innerSL ℝ v) w)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ v, w)).comp
      ((hη.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ hk.trans (hn_ge k)⟩)).prodMk_nhds
        hw_tend)
  exact le_of_tendsto_of_tendsto' heval
    (by simpa [zero_mul] using tendsto_inv_nat.mul hw_tend.norm) hη_bound

end PolarityGeneral

section PolarityFiniteDim
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In finite dimension, for `z ∈ S`,
`innerFrechetNormalCone S z = Metric.polarCone (posTangentConeAt S z)`. -/
theorem innerFrechetNormalCone_eq_polarCone_posTangentConeAt {S : Set H} {z : H} (hz : z ∈ S) :
    innerFrechetNormalCone S z = Metric.polarCone (posTangentConeAt S z) := by
  refine Subset.antisymm (innerFrechetNormalCone_subset_polarCone_posTangentConeAt S z) ?_
  intro v hv; rw [Metric.mem_polarCone_iff] at hv; rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hz, fun ε hε ↦ ?_⟩; by_contra! hfail
  choose y hyS hy_norm hy_inner using fun k : ℕ ↦ hfail ((1 : ℝ) / (k + 1)) (inv_nat_pos k)
  have hy_ne : ∀ k, y k ≠ z := fun k hk ↦ by
    have := hy_inner k; rw [hk, sub_self, norm_zero, mul_zero, inner_zero_right] at this
    exact lt_irrefl 0 this
  let h : ℕ → ℝ := fun k ↦ ‖y k - z‖; let w : ℕ → H := fun k ↦ (h k)⁻¹ • (y k - z)
  have hw_sphere : ∀ k, w k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_ne k)))]
  obtain ⟨w₀, _, φ, hφ, hw_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sphere
  have hw₀_tan : w₀ ∈ posTangentConeAt S z := by
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun k ↦ h (φ k), fun k ↦ w (φ k),
      fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k))),
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hy_norm (φ k)).le)
        (tendsto_inv_nat.comp hφ.tendsto_atTop), hw_lim, fun k ↦ ?_⟩
    have hnorm_ne : ‖y (φ k) - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
    simpa [w, h, smul_smul, mul_inv_cancel₀ hnorm_ne] using hyS (φ k)
  have hle_lim : ε ≤ ⟪v, w₀⟫_ℝ := by
    refine ge_of_tendsto ((continuous_const.inner continuous_id).tendsto w₀ |>.comp hw_lim)
      (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : 0 < h (φ k) := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
    change ε ≤ ⟪v, w (φ k)⟫_ℝ; dsimp [w]; rw [real_inner_smul_right]
    exact (by field_simp [hk_pos.ne'] : ε = (h (φ k))⁻¹ * (ε * h (φ k))).trans_le
      (mul_le_mul_of_nonneg_left (hy_inner (φ k)).le (inv_nonneg.mpr hk_pos.le))
  linarith [hv w₀ hw₀_tan]

/-- In finite dimension, for `z ∈ S`,
`innerFrechetNormalCone (posTangentConeAt S z) 0 = innerFrechetNormalCone S z`. -/
theorem innerFrechetNormalCone_posTangentConeAt_zero {S : Set H} {z : H} (hz : z ∈ S) :
    innerFrechetNormalCone (posTangentConeAt S z) 0 = innerFrechetNormalCone S z := by
  rw [innerFrechetNormalCone_cone_zero (zero_mem_posTangentConeAt_of_mem hz)
      (fun _ hc _ hv ↦ smul_mem_posTangentConeAt hv hc.le),
    innerFrechetNormalCone_eq_polarCone_posTangentConeAt hz]

omit [FiniteDimensional ℝ H] in
private lemma eq_of_hasFDerivAt_dom_mem_innerFrechetSubdiff {f g : H → ℝ} {x w η : H}
    (hle : ∀ y, f y ≤ g y) (heq : f x = g x) (hg : HasFDerivAt g (innerSL ℝ w) x)
    (hη : η ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) x) : η = w := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hη
  have hdiff : ∀ ε > (0 : ℝ), ‖η - w‖ ≤ 2 * ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hη ε hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hε)
    by_cases h0 : η - w = 0
    · rw [h0, norm_zero]; positivity
    · let t : ℝ := min (δ₁ / 2) (δ₂ / 2) / (‖η - w‖ + 1)
      have ht_pos : 0 < t := div_pos (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by positivity)
      let y : H := x + t • (η - w); have hy_sub : y - x = t • (η - w) := add_sub_cancel_left x _
      have hy_dist : dist y x < min δ₁ δ₂ := by
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖η - w‖ < (min (δ₁ / 2) (δ₂ / 2) / (‖η - w‖ + 1)) * (‖η - w‖ + 1) := by
              gcongr; linarith
          _ = min (δ₁ / 2) (δ₂ / 2) := div_mul_cancel₀ _ (by positivity)
          _ < min δ₁ δ₂ := lt_min (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
              (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
      have h1 := hball₁ (hy_dist.trans_le (min_le_left _ _))
      have h2 := hball₂ (hy_dist.trans_le (min_le_right _ _)); rw [Real.norm_eq_abs, abs_le] at h2
      have hfg : g y ≤ g x + ⟪w, y - x⟫_ℝ + ε * ‖y - x‖ := by
        have hw_eq : innerSL ℝ w (y - x) = ⟪w, y - x⟫_ℝ := rfl; linarith [h2.2]
      have hinner : ⟪η - w, y - x⟫_ℝ ≤ 2 * ε * ‖y - x‖ := by
        have hη_eq : innerSL ℝ η (y - x) = ⟪η, y - x⟫_ℝ := rfl
        rw [inner_sub_left]; linarith [h1, hfg, hle y, heq, hη_eq]
      rw [hy_sub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hinner
      have h3 : t * ‖η - w‖ ^ 2 ≤ t * (2 * ε * ‖η - w‖) := by linarith
      rw [mul_le_mul_iff_right₀ ht_pos, sq] at h3
      exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h0)).mp (by linarith)
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    simpa using (hdiff (ε / 2) (half_pos hε)).trans_eq (by ring)) (norm_nonneg _)

omit [FiniteDimensional ℝ H] in
private lemma hasFDerivAt_norm_sub_of_ne {x p : H} (hne : x ≠ p) :
    HasFDerivAt (fun y : H ↦ ‖y - p‖) (innerSL ℝ (‖x - p‖⁻¹ • (x - p))) x := by
  have hsq : HasFDerivAt (fun y : H ↦ ‖y - p‖ ^ 2) ((2 : ℕ) • innerSL ℝ (x - p)) x := by
    have hcomp :=
      ((hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const p)
    rw [ContinuousLinearMap.comp_id] at hcomp; exact hcomp
  have hsqrt := (Real.hasDerivAt_sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))).comp_hasFDerivAt x hsq
  change HasFDerivAt (fun y : H ↦ Real.sqrt (‖y - p‖ ^ 2)) _ x at hsqrt
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt; convert hsqrt using 1; ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  have hn : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne); field_simp

/-- **Distance-gradient normal extraction** (via Lebourg's MVT on `Metric.infDist · S`). -/
theorem exists_mem_innerFrechetNormalCone_of_infDist_add_smul_ge {S : Set H} (hS : IsClosed S)
    {x : H} (hx : x ∈ S) {v : H} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hle : ε * s ≤ Metric.infDist (x + s • v) S) :
    ∃ p ∈ S, ∃ η ∈ innerFrechetNormalCone S p,
      ‖p - x‖ ≤ 2 * s * (‖v‖ + 1) ∧ ‖η‖ ≤ 2 ∧ ε / 2 ≤ ⟪η, v⟫_ℝ := by
  let f : H → ℝ := fun y ↦ Metric.infDist y S
  have hfx : f x = 0 := Metric.infDist_zero_of_mem hx
  have hne : x ≠ x + s • v := fun h ↦ by
    have h0 : f (x + s • v) = 0 := by rw [← h, hfx]
    linarith [mul_pos hε hs]
  obtain ⟨y, hy_seg, g, hg, heq⟩ := exists_mem_openSegment_inner_clarkeGradSubdiff_eq hne
    fun z _ ↦ (isLocallyLipschitzWithAt_infDist S z).isLocallyLipschitzAt
  have hy_sub_norm : ‖y - x‖ < s * ‖v‖ := by
    rcases hy_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hsub : (a • x + b • (x + s • v)) - x = (b * s) • v := by
      have : x = (a + b) • x := by rw [hab, one_smul]
      conv_lhs => rhs; rw [this]
      rw [add_smul, smul_add, smul_smul]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hb.le hs.le)]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hne (by simp [hv0])
    nlinarith [mul_pos hs hv_pos]
  have hgv : ε ≤ ⟪g, v⟫_ℝ := by
    change f (x + s • v) - f x = ⟪g, x + s • v - x⟫_ℝ at heq
    rw [hfx, sub_zero, add_sub_cancel_left, real_inner_smul_right] at heq; nlinarith
  rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
      (isLocallyLipschitzWithAt_infDist S y).isLocallyLipschitzAt] at hg
  have hex_lim : ∃ ζ ∈ innerLimitingSubdiff (fun z ↦ (f z : EReal)) y, ε ≤ ⟪ζ, v⟫_ℝ := by
    by_contra! hlt
    have hconv : Convex ℝ {ζ : H | ⟪ζ, v⟫_ℝ < ε} := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
      change ⟪a • z₁ + b • z₂, v⟫_ℝ < ε
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp_all
      · have h1 : a * ⟪z₁, v⟫_ℝ < a * ε := mul_lt_mul_of_pos_left hz₁ ha_pos
        have h2 : b * ⟪z₂, v⟫_ℝ ≤ b * ε := mul_le_mul_of_nonneg_left hz₂.le hb
        have hsum : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
        linarith
    exact absurd (convexHull_min (fun z hz ↦ hlt z hz) hconv hg) (not_lt_of_ge hgv)
  obtain ⟨ζ, hζ, _⟩ := hex_lim
  have hζ_norm : ‖ζ‖ ≤ 1 :=
    (isLocallyLipschitzWithAt_infDist S y).norm_le_of_mem_clarkeGradSubdiff (by
      rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
        (isLocallyLipschitzWithAt_infDist S y).isLocallyLipschitzAt]
      exact subset_convexHull ℝ _ hζ)
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hζ
  rcases hζ with ⟨_, _, u, η, hmem, hu, _, hη⟩
  let τ : ℝ := min (ε / (2 * (‖v‖ + 1))) 1
  have hτ_pos : 0 < τ := lt_min (div_pos hε (by positivity)) zero_lt_one
  obtain ⟨n, hu_n, hη_n⟩ := ((hu.eventually (Metric.ball_mem_nhds y hs)).and
    (hη.eventually (Metric.ball_mem_nhds (innerSL ℝ ζ) hτ_pos))).exists
  let un : H := u n; let ηn : H := (InnerProductSpace.toDual ℝ H).symm (η n)
  have hηn_eq : innerSL ℝ ηn = η n := (InnerProductSpace.toDual ℝ H).apply_symm_apply (η n)
  have hηn_sub : ηn ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) un := by
    rw [mem_innerFrechetSubdiff_iff, hηn_eq]; exact hmem n
  have hηn_dist : ‖ηn - ζ‖ < τ := by
    have hnorm_eq : ‖ηn - ζ‖ = ‖η n - innerSL ℝ ζ‖ := by
      rw [← hηn_eq, ← map_sub, innerSL_apply_norm]
    simpa [Metric.mem_ball, dist_eq_norm, hnorm_eq] using hη_n
  have hηn_norm : ‖ηn‖ ≤ 2 := by
    calc ‖ηn‖ ≤ ‖ηn - ζ‖ + ‖ζ‖ := by simpa [sub_add_cancel] using norm_add_le (ηn - ζ) ζ
      _ ≤ 1 + 1 := add_le_add (hηn_dist.le.trans (min_le_right _ _)) hζ_norm
      _ = 2 := by norm_num
  have hηn_v : ε / 2 ≤ ⟪ηn, v⟫_ℝ := by
    have hcs : |⟪ηn - ζ, v⟫_ℝ| ≤ ‖ηn - ζ‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have h1 : ‖ηn - ζ‖ * ‖v‖ ≤ (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
      mul_le_mul (hηn_dist.le.trans (min_le_left _ _)) (by linarith) (norm_nonneg _) (by positivity)
    have h2 : (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) = ε / 2 := by field_simp
    rw [inner_sub_left] at hcs; linarith [(abs_le.mp hcs).1]
  have hun_x : ‖un - x‖ ≤ s * (‖v‖ + 1) := by
    have hu_y : ‖un - y‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hu_n
    calc ‖un - x‖ ≤ ‖un - y‖ + ‖y - x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (un - y) (y - x)
      _ ≤ s + s * ‖v‖ := add_le_add hu_y.le hy_sub_norm.le
      _ = s * (‖v‖ + 1) := by ring
  by_cases hun_mem : un ∈ S
  · refine ⟨un, hun_mem, ηn, ?_, by nlinarith [hun_x, hs, norm_nonneg v], hηn_norm, hηn_v⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos]; refine ⟨hun_mem, fun δ hδ ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.eventually_nhds_iff.mp (mem_frechetSubdiff_coe_iff.mp (hmem n) δ hδ)
    refine ⟨r, hr, fun w hwS hw_norm ↦ ?_⟩
    have h1 := hball (by simpa [dist_eq_norm] using hw_norm); rw [← hηn_eq] at h1
    change Metric.infDist un S + ⟪ηn, w - un⟫_ℝ - δ * ‖w - un‖ ≤ Metric.infDist w S at h1
    rw [Metric.infDist_zero_of_mem hwS, Metric.infDist_zero_of_mem hun_mem] at h1; linarith
  · obtain ⟨p, hpS, hp_dist, hp_norm⟩ := exists_mem_innerFrechetNormalCone_of_isClosed hS ⟨x, hx⟩ un
    have hηn_eq_grad : ηn = ‖un - p‖⁻¹ • (un - p) :=
      eq_of_hasFDerivAt_dom_mem_innerFrechetSubdiff
        (fun w ↦ by simpa [f, dist_eq_norm] using Metric.infDist_le_dist_of_mem hpS)
        hp_dist.symm (hasFDerivAt_norm_sub_of_ne fun h ↦ hun_mem (h ▸ hpS)) hηn_sub
    have hη_mem : ηn ∈ innerFrechetNormalCone S p :=
      hηn_eq_grad ▸ smul_mem_innerFrechetNormalCone (inv_nonneg.mpr (norm_nonneg _)) hp_norm
    have hp_un : ‖p - un‖ ≤ ‖un - x‖ := by
      rw [norm_sub_rev, hp_dist]; simpa [f, dist_eq_norm] using Metric.infDist_le_dist_of_mem hx
    have hp_x : ‖p - x‖ ≤ 2 * s * (‖v‖ + 1) := by
      calc ‖p - x‖ ≤ ‖p - un‖ + ‖un - x‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (p - un) (un - x)
        _ ≤ 2 * ‖un - x‖ := by linarith
        _ ≤ 2 * s * (‖v‖ + 1) := by nlinarith
    exact ⟨p, hpS, ηn, hη_mem, hp_x, hηn_norm, hηn_v⟩

/-- **Rockafellar–Wets tangent–normal polarity**: for closed `S` and `z ∈ S`,
`Metric.polarCone (innerLimitingNormalCone S z) = clarkeTangentCone S z`. -/
theorem polarCone_innerLimitingNormalCone_eq_clarkeTangentCone {S : Set H} (hS : IsClosed S)
    {z : H} (hz : z ∈ S) :
    Metric.polarCone (innerLimitingNormalCone S z) = clarkeTangentCone S z := by
  refine Subset.antisymm ?_ (clarkeTangentCone_subset_polarCone_innerLimitingNormalCone S z)
  intro w hw; rw [Metric.mem_polarCone_iff] at hw; by_contra hw_not
  have hnot_forall : ¬ ∀ ε > (0 : ℝ), ∀ᶠ p : H × ℝ in 𝓝[S] z ×ˢ 𝓝[>] (0 : ℝ),
      ∃ w' : H, ‖w' - w‖ < ε ∧ p.1 + p.2 • w' ∈ S := fun h ↦ hw_not ⟨hz, h⟩
  push Not at hnot_forall; obtain ⟨ε, hε, hfail⟩ := hnot_forall
  have hseq : ∀ k : ℕ, ∃ (x : H) (s : ℝ), x ∈ S ∧ ‖x - z‖ < (1 : ℝ) / (k + 1) ∧
      0 < s ∧ s < (1 : ℝ) / (k + 1) ∧ (ε / 2) * s ≤ Metric.infDist (x + s • w) S := fun k ↦ by
    have hmem_filt : (Metric.ball z ((1 : ℝ) / (k + 1)) ∩ S) ×ˢ
        Set.Ioo (0 : ℝ) ((1 : ℝ) / (k + 1)) ∈ 𝓝[S] z ×ˢ 𝓝[>] (0 : ℝ) :=
      Filter.prod_mem_prod (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z (inv_nat_pos k)))
        self_mem_nhdsWithin) (Ioo_mem_nhdsGT (inv_nat_pos k))
    have hfreq : ∃ᶠ p : H × ℝ in 𝓝[S] z ×ˢ 𝓝[>] (0 : ℝ),
        ∀ w' : H, ‖w' - w‖ < ε → p.1 + p.2 • w' ∉ S := hfail
    obtain ⟨⟨x, s⟩, hno, ⟨hx_ball, hxS⟩, hs_pos, hs_lt⟩ := (hfreq.and_eventually hmem_filt).exists
    refine ⟨x, s, hxS, by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball, hs_pos, hs_lt, ?_⟩
    by_contra! hlt
    obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff ⟨z, hz⟩).mp
      (hlt.trans (mul_lt_mul_of_pos_right (half_lt_self hε) hs_pos))
    refine hno (s⁻¹ • (y - x)) ?_ (by simpa [smul_smul, mul_inv_cancel₀ hs_pos.ne'] using hyS)
    have heq : s⁻¹ • (y - x) - w = s⁻¹ • (y - (x + s • w)) := by
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    calc s⁻¹ * ‖y - (x + s • w)‖ = s⁻¹ * dist (x + s • w) y := by rw [dist_eq_norm, norm_sub_rev]
      _ < s⁻¹ * (ε * s) := mul_lt_mul_of_pos_left hy_dist (inv_pos.mpr hs_pos)
      _ = ε := by field_simp [hs_pos.ne']
  choose x s hxS hx_norm hs_pos hs_lt hinf using hseq
  choose p hpS η hη_mem hp_x hη_norm hη_w using fun k ↦ by
    simpa [show (ε / 2) / 2 = ε / 4 by ring] using
      exists_mem_innerFrechetNormalCone_of_infDist_add_smul_ge hS (hxS k) (hs_pos k) (half_pos hε)
        (hinf k)
  obtain ⟨η₀, _, φ, hφ, hη_lim⟩ := (isCompact_closedBall (0 : H) 2).tendsto_subseq
    fun k ↦ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hη_norm k)
  have hp_tend : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 z) := by
    have hlim0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) +
        (1 : ℝ) / ((k : ℝ) + 1) * (2 * (‖w‖ + 1))) atTop (𝓝 0) := by
      simpa using tendsto_inv_nat.add (tendsto_inv_nat.mul_const (2 * (‖w‖ + 1)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hlim0.comp hφ.tendsto_atTop)
    calc ‖p (φ k) - z‖ ≤ ‖p (φ k) - x (φ k)‖ + ‖x (φ k) - z‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (p (φ k) - x (φ k)) (x (φ k) - z)
      _ ≤ 2 * (1 / ((φ k : ℝ) + 1)) * (‖w‖ + 1) + 1 / ((φ k : ℝ) + 1) :=
          add_le_add ((hp_x (φ k)).trans (by gcongr; exact (hs_lt (φ k)).le)) (hx_norm (φ k)).le
      _ = 1 / ((φ k : ℝ) + 1) + 1 / ((φ k : ℝ) + 1) * (2 * (‖w‖ + 1)) := by ring
  have hη₀_mem : η₀ ∈ innerLimitingNormalCone S z := mem_innerLimitingNormalCone_iff_exists_seq.mpr
    ⟨fun k ↦ p (φ k), fun k ↦ η (φ k), fun k ↦ hpS (φ k), hp_tend, hη_lim, fun k ↦ hη_mem (φ k)⟩
  have hinner_ge : ε / 4 ≤ ⟪η₀, w⟫_ℝ :=
    ge_of_tendsto ((continuous_id.inner continuous_const).tendsto η₀ |>.comp hη_lim)
      (Eventually.of_forall fun k ↦ hη_w (φ k))
  have hw0 := hw η₀ hη₀_mem; rw [real_inner_comm] at hw0; linarith

/-- In finite dimension, for closed `S`, `clarkeTangentCone S z` is convex. -/
theorem convex_clarkeTangentCone {S : Set H} (hS : IsClosed S) (z : H) :
    Convex ℝ (clarkeTangentCone S z) := by
  by_cases hz : z ∈ S
  · rw [← polarCone_innerLimitingNormalCone_eq_clarkeTangentCone hS hz]
    exact Metric.convex_polarCone _
  · have hnot : clarkeTangentCone S z = ∅ := eq_empty_of_forall_notMem fun _ h ↦ hz h.1
    rw [hnot]; exact convex_empty

end PolarityFiniteDim

/-! ### Part 5: Nontrivial Witnesses -/

section Witnesses

/-- Nonconvex parallel vertical lines `{u | u 0 = 0 ∨ u 0 = 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def parallelLinesSet : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 = 0 ∨ u 0 = 1}

/-- Definitional unfolding of `VariationalAnalysis.parallelLinesSet`. -/
theorem parallelLinesSet_def :
    parallelLinesSet = {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∨ u 0 = 1} := rfl

/-- Membership characterization for `VariationalAnalysis.parallelLinesSet`. -/
@[simp, grind =] theorem mem_parallelLinesSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ parallelLinesSet ↔ u 0 = 0 ∨ u 0 = 1 := Iff.rfl

/-- Positive lineality witness: `(0, 1) ∈ Convex.linealitySpace parallelLinesSet`. -/
theorem single_one_mem_linealitySpace_parallelLinesSet :
    EuclideanSpace.single 1 (1 : ℝ) ∈ Convex.linealitySpace parallelLinesSet := by
  rw [Convex.mem_linealitySpace_iff_forall]; rintro x (hx | hx) t <;> simp [hx]

/-- Negative lineality witness: `(1, 0) ∉ Convex.linealitySpace parallelLinesSet`. -/
theorem single_zero_notMem_linealitySpace_parallelLinesSet :
    EuclideanSpace.single 0 (1 : ℝ) ∉ Convex.linealitySpace parallelLinesSet := fun h ↦ by
  have hm := (Convex.mem_linealitySpace_iff_forall.mp h) 0 (Or.inl rfl) 2
  simp at hm

/-- Active basepoint-invariance witness for `posTangentConeAt` along the generalized lineality
space of `parallelLinesSet`. -/
example :
    posTangentConeAt parallelLinesSet (0 + EuclideanSpace.single 1 (1 : ℝ)) =
      posTangentConeAt parallelLinesSet 0 :=
  posTangentConeAt_add_mem_linealitySpace single_one_mem_linealitySpace_parallelLinesSet

/-- Positive witness for `innerProximalNormalCone` on `Set.Iic (0 : ℝ)`. -/
theorem one_mem_innerProximalNormalCone_Iic_zero :
    (1 : ℝ) ∈ innerProximalNormalCone (Set.Iic (0 : ℝ)) 0 :=
  ⟨le_rfl, 0, le_rfl, fun y hy ↦ by
    simp only [sub_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [Set.mem_Iic.mp hy]⟩

/-- Negative witness for `innerProximalNormalCone` on `Set.Iic (0 : ℝ)`. -/
theorem neg_one_notMem_innerProximalNormalCone_Iic_zero :
    (-1 : ℝ) ∉ innerProximalNormalCone (Set.Iic (0 : ℝ)) 0 := by
  rw [mem_innerProximalNormalCone_iff]
  rintro ⟨_, γ, hγ, hb⟩
  have h1 := hb (-(1 / (2 * γ))) (by rw [Set.mem_Iic, neg_nonpos]; positivity)
  simp only [sub_zero, RCLike.inner_apply, conj_trivial, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * γ))] at h1
  have h2 : γ * (1 / (2 * γ)) ^ 2 = 1 / (4 * γ) := by field_simp [hγ.ne']; ring
  have h3 : (0 : ℝ) < 1 / (4 * γ) := by positivity
  linarith [show 1 / (2 * γ) = 2 * (1 / (4 * γ)) by ring]

/-- Polynomial cusp curve `{(t^2, -t^3) | t ≥ 0}` separating proximal and Fréchet normals. -/
@[expose]
def cuspCurveSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | 0 ≤ u 0 ∧ u 1 ≤ 0 ∧ u 1 ^ 2 = u 0 ^ 3}

/-- Definitional unfolding of `VariationalAnalysis.cuspCurveSet`. -/
theorem cuspCurveSet_def :
    cuspCurveSet = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0 ∧ u 1 ≤ 0 ∧ u 1 ^ 2 = u 0 ^ 3} := rfl

/-- Membership characterization for `VariationalAnalysis.cuspCurveSet`. -/
@[grind =] theorem mem_cuspCurveSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ cuspCurveSet ↔ 0 ≤ u 0 ∧ u 1 ≤ 0 ∧ u 1 ^ 2 = u 0 ^ 3 := Iff.rfl

/-- Active Fréchet normal at the cusp origin: `-e₁ ∈ innerFrechetNormalCone cuspCurveSet 0`. -/
theorem neg_single_one_mem_innerFrechetNormalCone_cuspCurveSet :
    -EuclideanSpace.single 1 (1 : ℝ) ∈ innerFrechetNormalCone cuspCurveSet 0 := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨⟨le_rfl, le_rfl, by norm_num⟩, fun ε hε ↦ ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy hnorm ↦ ?_⟩⟩
  rcases hy with ⟨hy0, _, hy_eq⟩
  have hy0_le : y 0 ≤ ‖y‖ := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) y 0)
  have hsq : (-y 1) ^ 2 ≤ (ε * ‖y‖) ^ 2 := by
    calc (-y 1) ^ 2 = y 0 ^ 3 := by rw [neg_sq, hy_eq]
      _ ≤ ‖y‖ * ‖y‖ ^ 2 := (pow_le_pow_left₀ hy0 hy0_le 3).trans_eq (by ring)
      _ ≤ (ε * ‖y‖) ^ 2 :=
          (mul_le_mul_of_nonneg_right (by simpa using hnorm.le) (sq_nonneg _)).trans_eq (by ring)
  simpa [sub_zero, inner_neg_left, EuclideanSpace.inner_single_left] using
    le_of_sq_le_sq hsq (mul_nonneg hε.le (norm_nonneg _))

/-- Strict separation witness: `-e₁ ∉ innerProximalNormalCone cuspCurveSet 0`. -/
theorem neg_single_one_notMem_innerProximalNormalCone_cuspCurveSet :
    -EuclideanSpace.single 1 (1 : ℝ) ∉ innerProximalNormalCone cuspCurveSet 0 := by
  rw [mem_innerProximalNormalCone_iff]
  rintro ⟨_, γ, hγ, hb⟩
  let t : ℝ := 1 / (2 * (γ + 1)); have ht_pos : 0 < t := by positivity
  let y : EuclideanSpace ℝ (Fin 2) :=
    (t ^ 2) • EuclideanSpace.single 0 1 + (-t ^ 3) • EuclideanSpace.single 1 1
  have hy0 : y 0 = t ^ 2 := by simp [y]
  have hy1 : y 1 = -t ^ 3 := by simp [y]
  have h1 := hb y ⟨hy0 ▸ sq_nonneg t, hy1 ▸ neg_nonpos.mpr (pow_nonneg ht_pos.le 3),
    by rw [hy0, hy1]; ring⟩
  have hinner : ⟪-EuclideanSpace.single 1 (1 : ℝ), y - 0⟫_ℝ = t ^ 3 := by
    simp [y, sub_zero, inner_neg_left, EuclideanSpace.inner_single_left]
  rw [hinner, sub_zero, show ‖y‖ ^ 2 = t ^ 4 + t ^ 6 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, y]; ring] at h1
  have hdiv : 1 ≤ γ * (t + t ^ 3) := by nlinarith [pow_pos ht_pos 3]
  have ht_le : t ≤ 1 / 2 := by dsimp [t]; rw [div_le_div_iff₀] <;> linarith
  have hpow : t ^ 3 ≤ t / 4 := by nlinarith [sq_nonneg t]
  have hlt : γ * (t + t ^ 3) < 1 := by
    calc γ * (t + t ^ 3) ≤ γ * (5 / 4 * t) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
      _ = 5 / 8 * (γ / (γ + 1)) := by dsimp [t]; field_simp; ring
      _ < 5 / 8 * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by norm_num)
      _ < 1 := by norm_num
  linarith

end Witnesses

end VariationalAnalysis
