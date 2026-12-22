module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Minkowski–Carathéodory, Steinitz's Interior Theorem, and Kirchberger's Theorem

In finite-dimensional spaces, topological closure can be eliminated from the Krein–Milman theorem
and sharp combinatorial bounds govern interior containment and hyperplane separation. This module
formalizes:

1. **Finite-dimensional Minkowski–Carathéodory theorem**: every compact convex set $K$ in a
   finite-dimensional real normed space $E$ equals the convex hull of its extreme points without
   taking topological closure (`IsCompact.convexHull_extremePoints`), every point of $K$ is a
   convex combination of at most $\dim_{\mathbb{R}} E + 1$ extreme points
   (`IsCompact.exists_finset_subset_extremePoints_mem_convexHull`), and two compact convex sets in
   $E$ coincide if and only if they have the same extreme points
   (`IsCompact.eq_iff_extremePoints_eq`).
2. **Steinitz's interior theorem and cross-polytope sharpness**: in a nontrivial
   finite-dimensional real normed space $E$ of dimension $d = \dim_{\mathbb{R}} E \ge 1$, every
   point $x \in \mathrm{int}(\mathrm{conv}(S))$ lies in $\mathrm{int}(\mathrm{conv}(T))$ for a
   finite subset $T \subseteq S$ with $|T| \le 2 d$ (`Convex.steinitz_interior`); the standard
   cross-polytope vertex set `Convex.crossPolytopeVertices` in $\mathbb{R}^d$ has cardinality
   $2 d$ (`Convex.card_crossPolytopeVertices`), contains $0$ in the interior of its convex hull for
   $d \ge 1$ (`Convex.zero_mem_interior_convexHull_crossPolytopeVertices`), and loses $0$ from the
   interior of the convex hull upon removing any vertex
   (`Convex.zero_notMem_interior_convexHull_of_ssubset_crossPolytopeVertices`).
3. **Kirchberger's separation theorem**: over any ordered field $\mathbb{F}$, two subsets
   $A, B \subseteq E$ of a $d$-dimensional $\mathbb{F}$-vector space have disjoint convex hulls if
   and only if every pair of finite subsets $A_0 \subseteq A$, $B_0 \subseteq B$ with
   $|A_0| + |B_0| \le d + 2$ has disjoint convex hulls (`Convex.kirchberger_disjoint_convexHull`);
   for compact subsets $A, B$ of a $d$-dimensional real normed space, strict separation by a
   continuous linear functional holds if and only if it holds on every subset $T \subseteq A \cup B$
   with $|T| \le d + 2$ (`Convex.kirchberger_strict_separation`); and the bound $d + 2$ is sharp in
   $\mathbb{R}^d$ for every $d \ge 1$ (`Convex.exists_kirchberger_sharpness`).

## Main declarations

- `IsCompact.convexHull_extremePoints`,
  `IsCompact.exists_finset_subset_extremePoints_mem_convexHull`,
  `IsCompact.eq_iff_extremePoints_eq`
- `Convex.steinitz_interior`, `Convex.crossPolytopeVertices`, `Convex.crossPolytopeVertices_def`,
  `Convex.mem_crossPolytopeVertices`, `Convex.card_crossPolytopeVertices`,
  `Convex.zero_mem_interior_convexHull_crossPolytopeVertices`,
  `Convex.zero_notMem_interior_convexHull_of_ssubset_crossPolytopeVertices`
- `Convex.kirchberger_disjoint_convexHull`, `Convex.kirchberger_strict_separation`,
  `Convex.exists_kirchberger_sharpness`

## References

* Elena Ghazi, Jawad Nasser, Flavio Calmon, Ibrahim Issa, *Sort, Partition, Randomize: Optimal
  Binary Hypothesis Testing under Local Differential Privacy*, arXiv:2606.07443 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Topology

/-! ### 1. Finite-Dimensional Minkowski–Carathéodory Theorem -/

section MinkowskiCaratheodoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_mem_intrinsicInterior_iff {C : Set E} {c : E} (hc : c ∈ affineSpan ℝ C)
    (v : (affineSpan ℝ C).direction) :
    c + (v : E) ∈ intrinsicInterior ℝ C ↔
      v ∈ interior {w : (affineSpan ℝ C).direction | c + (w : E) ∈ C} := by
  let cA : affineSpan ℝ C := ⟨c, hc⟩
  let : Nonempty (affineSpan ℝ C) := ⟨cA⟩
  let e := Homeomorph.vaddConst cA
  have he (w : (affineSpan ℝ C).direction) : (e w : E) = c + (w : E) := by
    simp [e, Homeomorph.vaddConst, cA, add_comm]
  rw [intrinsicInterior, ← image_interior_preimage_comp e e.isHomeomorph]
  simp only [Function.comp_def, he]
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ Subtype.ext (add_left_cancel hwv) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

variable [FiniteDimensional ℝ E]

private lemma exists_exposed_finrank_lt_of_mem_intrinsicFrontier {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {p : E} (hp : p ∈ intrinsicFrontier ℝ K) :
    ∃ F : Set E, IsExposed ℝ K F ∧ p ∈ F ∧
      Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ K) := by
  have hpK : p ∈ K := intrinsicFrontier_subset hK_comp.isClosed hp
  have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hpK
  have hp_not_int : p ∉ intrinsicInterior ℝ K :=
    (hK_comp.isClosed.sdiff_intrinsicInterior (𝕜 := ℝ) ▸ hp).2
  let K₀ : Set (affineSpan ℝ K).direction := {w | p + (w : E) ∈ K}
  have hK₀_conv : Convex ℝ K₀ := TauCeti.convex_setOf_add_mem hK_conv
  have h0_not_int : (0 : (affineSpan ℝ K).direction) ∉ interior K₀ := by
    rw [← add_mem_intrinsicInterior_iff hp_span 0]
    simpa using hp_not_int
  obtain ⟨c, hc⟩ := Set.Nonempty.intrinsicInterior hK_conv ⟨p, hpK⟩
  let vc : (affineSpan ℝ K).direction := ⟨c - p, by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hc) hpK⟩
  have hvc_int : vc ∈ interior K₀ := by
    rw [← add_mem_intrinsicInterior_iff hp_span vc]
    simpa [vc] using hc
  obtain ⟨l₀, hl₀⟩ := geometric_hahn_banach_open_point hK₀_conv.interior isOpen_interior h0_not_int
  obtain ⟨l, hl_ext, -⟩ := exists_extension_norm_eq (affineSpan ℝ K).direction l₀
  let F := l.toExposed K
  have hF_exp : IsExposed ℝ K F := ContinuousLinearMap.toExposed.isExposed
  have hpF : p ∈ F := by
    refine ⟨hpK, fun y hy ↦ ?_⟩
    let vy : (affineSpan ℝ K).direction := ⟨y - p, by
      rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hy hpK⟩
    have hvy_cl : vy ∈ closure (interior K₀) := by
      rw [hK₀_conv.closure_interior_eq_closure_of_nonempty_interior ⟨vc, hvc_int⟩]
      exact subset_closure (by simp [K₀, vy, hy])
    have hl₀_le : l₀ vy ≤ 0 := by
      refine closure_minimal (fun w hw ↦ ?_) (isClosed_le l₀.continuous continuous_const) hvy_cl
      exact (by simpa using hl₀ w hw : l₀ w < 0).le
    linarith [map_sub l y p, hl_ext vy]
  refine ⟨F, hF_exp, hpF,
    TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior (hF_exp.convex hK_conv)
      ⟨p, hpF⟩ hF_exp.subset (Set.disjoint_left.mpr fun z hzF hzK ↦ ?_)⟩
  have hFK : F = K := hF_exp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hzF) hzK
  have hcF : c ∈ F := hFK ▸ intrinsicInterior_subset hc
  have hl₀_vc : l₀ vc < 0 := by simpa using hl₀ vc hvc_int
  linarith [hcF.2 p hpK, map_sub l c p, hl_ext vc]

end MinkowskiCaratheodoryHelpers

namespace IsCompact

section MinkowskiCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-Dimensional Minkowski–Carathéodory Theorem (Convex Hull Identity)**: in a
finite-dimensional real normed vector space $E$, every compact convex set $K \subseteq E$ equals
the convex hull of its set of extreme points $\mathrm{ext}(K)$, without taking topological
closure. -/
theorem convexHull_extremePoints {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    _root_.convexHull ℝ (K.extremePoints ℝ) = K := by
  refine Subset.antisymm (convexHull_min extremePoints_subset hK_conv) ?_
  induction hk : Module.finrank ℝ (vectorSpan ℝ K) using Nat.strong_induction_on
    generalizing K with
  | _ k ih =>
  intro x hx
  by_cases hsub : K.Subsingleton
  · obtain rfl : K = {x} := hsub.eq_singleton_of_mem hx
    simp
  obtain ⟨y, hy, hyx⟩ := (not_subsingleton_iff.mp hsub).exists_ne x
  obtain ⟨t₁, ht₁, hp_fr⟩ := hK_comp.exists_lineMap_mem_intrinsicFrontier hx hy hyx
  let p := AffineMap.lineMap x y t₁
  have hpK : p ∈ K := intrinsicFrontier_subset hK_comp.isClosed hp_fr
  have hpx : p ≠ x := by
    intro h_eq
    have h_add : t₁ • (y - x) + x = x := by
      simpa [p, AffineMap.lineMap_apply_module'] using h_eq
    rcases smul_eq_zero.mp (add_eq_right.mp h_add) with ht0 | hsub0
    · linarith
    · exact hyx (sub_eq_zero.mp hsub0)
  obtain ⟨t₂, ht₂, hq_fr⟩ := hK_comp.exists_lineMap_mem_intrinsicFrontier hpK hx hpx.symm
  let q := AffineMap.lineMap p x t₂
  have hx_seg : x ∈ segment ℝ p q := by
    rw [segment_eq_image_lineMap]
    refine ⟨t₂⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ ht₂⟩, ?_⟩
    simp [q, AffineMap.lineMap_apply_module', smul_smul, inv_mul_cancel₀ (by linarith : t₂ ≠ 0)]
  obtain ⟨F₁, hF₁_exp, hpF₁, hF₁_lt⟩ :=
    exists_exposed_finrank_lt_of_mem_intrinsicFrontier hK_comp hK_conv hp_fr
  obtain ⟨F₂, hF₂_exp, hqF₂, hF₂_lt⟩ :=
    exists_exposed_finrank_lt_of_mem_intrinsicFrontier hK_comp hK_conv hq_fr
  have hp_conv : p ∈ _root_.convexHull ℝ (K.extremePoints ℝ) :=
    convexHull_mono hF₁_exp.isExtreme.extremePoints_subset_extremePoints
      (ih _ (hk ▸ hF₁_lt) (hF₁_exp.isCompact hK_comp) (hF₁_exp.convex hK_conv) rfl hpF₁)
  have hq_conv : q ∈ _root_.convexHull ℝ (K.extremePoints ℝ) :=
    convexHull_mono hF₂_exp.isExtreme.extremePoints_subset_extremePoints
      (ih _ (hk ▸ hF₂_lt) (hF₂_exp.isCompact hK_comp) (hF₂_exp.convex hK_conv) rfl hqF₂)
  exact (convex_convexHull ℝ _).segment_subset hp_conv hq_conv hx_seg

/-- **Finite-Dimensional Minkowski–Carathéodory Theorem (Quantitative Bound)**: in a
finite-dimensional real normed vector space $E$ of dimension $d = \dim_{\mathbb{R}} E$, every
point $x$ of a compact convex set $K \subseteq E$ lies in $\mathrm{conv}(T)$ for some finite subset
$T \subseteq \mathrm{ext}(K)$ satisfying $|T| \le d + 1$. -/
theorem exists_finset_subset_extremePoints_mem_convexHull {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {x : E} (hx : x ∈ K) :
    ∃ T : Finset E, (T : Set E) ⊆ K.extremePoints ℝ ∧
      T.card ≤ Module.finrank ℝ E + 1 ∧ x ∈ _root_.convexHull ℝ (T : Set E) := by
  rw [← hK_comp.convexHull_extremePoints hK_conv, convexHull_eq_union] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨T, hT_sub, hT_aff, hxT⟩ := hx
  refine ⟨T, hT_sub, ?_, hxT⟩
  have hcard : Fintype.card T ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → E))) + 1 :=
    hT_aff.card_le_finrank_succ
  rw [Fintype.card_coe] at hcard
  exact hcard.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

/-- **Extreme-Point Uniqueness for Compact Convex Sets**: two compact convex subsets $K, L$ of a
finite-dimensional real normed vector space $E$ are equal if and only if they have the same set of
extreme points $\mathrm{ext}(K) = \mathrm{ext}(L)$. -/
theorem eq_iff_extremePoints_eq {K L : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) :
    K = L ↔ K.extremePoints ℝ = L.extremePoints ℝ := by
  refine ⟨fun h ↦ h ▸ rfl, fun hext ↦ ?_⟩
  rw [← hK_comp.convexHull_extremePoints hK_conv, ← hL_comp.convexHull_extremePoints hL_conv, hext]

end MinkowskiCaratheodory

end IsCompact

/-! ### 2. Steinitz's Interior Convex-Hull Theorem and Cross-Polytope Sharpness -/

section SteinitzHelpers

section PosWeights

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma exists_pos_weights_of_mem_span {T : Finset V} (hT_ne : T.Nonempty)
    {w : V → ℝ} (hw_pos : ∀ u ∈ T, 0 < w u) (hw_sum0 : ∑ u ∈ T, w u • u = 0)
    {x : V} (hx : x ∈ Submodule.span ℝ (T : Set V)) :
    ∃ c : V → ℝ, (∀ u ∈ T, 0 < c u) ∧ ∑ u ∈ T, c u • u = x := by
  classical
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_finset.mp hx
  let M : ℝ := 1 + T.sup' hT_ne (fun u ↦ |c₀ u| / w u)
  refine ⟨fun u ↦ c₀ u + M * w u, fun u hu ↦ ?_, ?_⟩
  · have hwu : 0 < w u := hw_pos u hu
    have hlt : |c₀ u| / w u < M :=
      lt_of_le_of_lt (Finset.le_sup' (fun v ↦ |c₀ v| / w v) hu) (by linarith)
    linarith [(div_lt_iff₀ hwu).mp hlt, neg_abs_le (c₀ u)]
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hw_sum0, hc₀]

end PosWeights

section FiniteDimensionalHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma exists_finset_subset_interior_convexHull {S : Set V} {x : V}
    (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ X : Finset V, (X : Set V) ⊆ S ∧ x ∈ interior (convexHull ℝ (X : Set V)) := by
  classical
  obtain ⟨b, hxb, hb_sub⟩ :=
    exists_mem_interior_convexHull_affineBasis (isOpen_interior.mem_nhds hx)
  have hbi_mem : ∀ i, ∃ X_i : Finset V, (X_i : Set V) ⊆ S ∧ b i ∈ convexHull ℝ (X_i : Set V) := by
    intro i
    have hbi : b i ∈ convexHull ℝ S :=
      interior_subset (hb_sub (subset_convexHull ℝ _ (mem_range_self i)))
    rw [convexHull_eq_union_convexHull_finite_subsets] at hbi
    simpa using hbi
  choose X_i hXi_sub hbi_Xi using hbi_mem
  let X : Finset V := Finset.univ.biUnion X_i
  have hX_sub : (X : Set V) ⊆ S := fun u hu ↦ by
    obtain ⟨i, -, hu_i⟩ := Finset.mem_biUnion.mp hu
    exact hXi_sub i hu_i
  have hrange_sub : Set.range b ⊆ convexHull ℝ (X : Set V) := by
    rintro _ ⟨i, rfl⟩
    exact convexHull_mono (fun u hu ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩) (hbi_Xi i)
  exact ⟨X, hX_sub, interior_mono (convexHull_min hrange_sub (convex_convexHull ℝ _)) hxb⟩

private lemma zero_mem_interior_convexHull_of_span_eq_top {T : Finset V} (hT_ne : T.Nonempty)
    (hspan : Submodule.span ℝ (T : Set V) = ⊤)
    {w : V → ℝ} (hw_pos : ∀ u ∈ T, 0 < w u) (hw_sum0 : ∑ u ∈ T, w u • u = 0) :
    (0 : V) ∈ interior (convexHull ℝ (T : Set V)) := by
  have h0_conv : (0 : V) ∈ convexHull ℝ (T : Set V) := by
    have hcm : T.centerMass w id = 0 := by simp [Finset.centerMass, hw_sum0]
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull T (fun u hu ↦ (hw_pos u hu).le)
      (Finset.sum_pos hw_pos hT_ne) (fun _ hu ↦ hu)
  have haff : affineSpan ℝ (T : Set V) = ⊤ := by
    rw [← affineSpan_convexHull]
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨0, subset_affineSpan ℝ _ h0_conv, trivial⟩
    rw [direction_affineSpan, AffineSubspace.direction_top,
      vectorSpan_eq_span_vsub_set_right ℝ h0_conv]
    exact top_unique (hspan ▸ Submodule.span_le.mpr fun u hu ↦
      Submodule.subset_span ⟨u, subset_convexHull ℝ (T : Set V) hu, by simp⟩)
  obtain ⟨p, hp⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr haff
  obtain ⟨c, hc_pos, hcp⟩ := exists_pos_weights_of_mem_span hT_ne hw_pos hw_sum0
    (hspan.symm ▸ Submodule.mem_top : -p ∈ Submodule.span ℝ (T : Set V))
  have hS : 0 < ∑ u ∈ T, c u := Finset.sum_pos hc_pos hT_ne
  set S := ∑ u ∈ T, c u
  have hq_mem : (-S⁻¹) • p ∈ convexHull ℝ (T : Set V) := by
    have hcm : T.centerMass c id = (-S⁻¹) • p := by simp [Finset.centerMass, S, hcp, neg_smul]
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull T (fun u hu ↦ (hc_pos u hu).le) hS (fun _ hu ↦ hu)
  have h0_combo : (S⁻¹ / (1 + S⁻¹)) • p + (1 / (1 + S⁻¹)) • ((-S⁻¹) • p) = (0 : V) := by
    rw [smul_smul, ← add_smul, show S⁻¹ / (1 + S⁻¹) + 1 / (1 + S⁻¹) * -S⁻¹ = 0 by ring, zero_smul]
  rw [← h0_combo]
  exact (convex_convexHull ℝ (T : Set V)).combo_interior_self_mem_interior hp hq_mem
    (by positivity) (by positivity) (by field_simp; ring)

end FiniteDimensionalHelpers

private lemma exists_steinitz_base_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {Y : Finset V}
    (h0_int : (0 : V) ∈ interior (convexHull ℝ (Y : Set V))) :
    ∃ T₁ : Finset V, T₁.Nonempty ∧ (T₁ : Set V) ⊆ (Y : Set V) ∧
      1 ≤ Module.finrank ℝ (Submodule.span ℝ (T₁ : Set V)) ∧
      T₁.card ≤ 2 * Module.finrank ℝ (Submodule.span ℝ (T₁ : Set V)) ∧
      ∃ w₁ : V → ℝ, (∀ u ∈ T₁, 0 < w₁ u) ∧ ∑ u ∈ T₁, w₁ u • u = 0 := by
  classical
  obtain ⟨y₀, hy₀Y, hy₀_ne⟩ : ∃ y₀ ∈ Y, y₀ ≠ 0 := by
    by_contra! hsub
    have h0_sing : (0 : V) ∈ interior ({0} : Set V) :=
      interior_mono (convexHull_min (fun x hx ↦ hsub x hx) (convex_singleton 0)) h0_int
    rwa [interior_singleton] at h0_sing
  let P : Set V := convexHull ℝ (Y : Set V)
  have hP_comp : IsCompact P := Y.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (Y : Set V)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let r : ℝ := ε / (2 * ‖y₀‖)
  have hr_pos : 0 < r := div_pos hε_pos (mul_pos two_pos (norm_pos_iff.mpr hy₀_ne))
  have hry₀_mem : -(r • y₀) ∈ P := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    dsimp [r]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hy₀_ne)]
    linarith
  let f : ℝ → V := fun t ↦ -(t • y₀)
  have hf_emb : Topology.IsClosedEmbedding f := by
    have hf_eq : f = fun t : ℝ ↦ t • (-y₀) := by ext t; simp [f]
    exact hf_eq ▸ isClosedEmbedding_smul_left (neg_ne_zero.mpr hy₀_ne)
  obtain ⟨t₀, ⟨ht₀P, ht₀_nn⟩, ht₀_max⟩ :=
    ((hf_emb.isCompact_preimage hP_comp).inter_right isClosed_Ici).exists_isGreatest
      ⟨r, hry₀_mem, hr_pos.le⟩
  have ht₀_pos : 0 < t₀ := hr_pos.trans_le (ht₀_max ⟨hry₀_mem, hr_pos.le⟩)
  let z : V := -(t₀ • y₀)
  have hzP : z ∈ P := ht₀P
  have hz_not_int : z ∉ interior P := fun hz_int ↦ by
    have hnhds : f ⁻¹' interior P ∈ 𝓝 t₀ :=
      (isOpen_interior.preimage hf_emb.continuous).mem_nhds hz_int
    obtain ⟨u, ht₀u, hsub⟩ := exists_Ico_subset_of_mem_nhds hnhds ⟨t₀ + 1, by linarith⟩
    have hmem : f ((t₀ + u) / 2) ∈ P := interior_subset (hsub ⟨by linarith, by linarith⟩)
    linarith [ht₀_max ⟨hmem, mem_Ici.mpr (by linarith [mem_Ici.mp ht₀_nn])⟩]
  obtain ⟨l, hl_lt⟩ := geometric_hahn_banach_open_point hP_conv.interior isOpen_interior hz_not_int
  have hl_z_pos : 0 < l z := by simpa using hl_lt 0 h0_int
  have hl_le : ∀ w ∈ P, l w ≤ l z := fun w hw ↦ by
    have hw_cl : w ∈ closure (interior P) := by
      rw [hP_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
      exact subset_closure hw
    exact closure_minimal (fun u hu ↦ (hl_lt u hu).le)
      (isClosed_le l.continuous continuous_const) hw_cl
  let F : Set V := l.toExposed P
  have hF_exp : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨ι, hι_fin, p, α, hp_sub, hp_aff, hα_pos, hα_sum1, hα_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull
      (hF_exp.isExtreme.convexHull_inter_subset Subset.rfl ⟨hzP, hzP, hl_le⟩)
  obtain ⟨i₀⟩ : Nonempty ι := by by_contra hne; simp [not_nonempty_iff.mp hne] at hα_sum1
  have hp_lin : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hlc : ∑ j, c j * l (p j) = 0 := by
      simpa [map_sum, map_smul, smul_eq_mul] using congrArg l hc
    have hlp_eq : ∀ j, l (p j) = l z := fun j ↦
      have hpF : p j ∈ F := (hp_sub (mem_range_self j)).2
      le_antisymm (hl_le (p j) hpF.1) (hpF.2 z hzP)
    simp_rw [hlp_eq, ← Finset.sum_mul] at hlc
    exact hp_aff.eq_zero_of_sum_eq_zero ((mul_eq_zero.mp hlc).resolve_right hl_z_pos.ne') hc i
      (Finset.mem_univ i)
  let S₁ : Finset V := Finset.univ.image p
  have hy₀_not_S₁ : y₀ ∉ S₁ := fun hy₀_mem ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy₀_mem
    have hpF : p i ∈ F := (hp_sub (mem_range_self i)).2
    have hlp_eq : l (p i) = l z := le_antisymm (hl_le (p i) hpF.1) (hpF.2 z hzP)
    have hly₀ : l z = -(t₀ * l (p i)) := by simp [z, map_neg, map_smul, smul_eq_mul]
    nlinarith
  let T₁ : Finset V := insert y₀ S₁
  have hT₁_sub : (T₁ : Set V) ⊆ (Y : Set V) := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hy₀Y
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS
      exact (hp_sub (mem_range_self i)).1
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hS₁_card : S₁.card = Fintype.card ι := Finset.card_image_of_injective _ hp_lin.injective
  have hW₁_dim : Fintype.card ι ≤ Module.finrank ℝ (Submodule.span ℝ (T₁ : Set V)) := by
    calc Fintype.card ι = Module.finrank ℝ (Submodule.span ℝ (Set.range p)) :=
          (finrank_span_eq_card hp_lin).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (T₁ : Set V)) :=
          Submodule.finrank_mono <| Submodule.span_mono <| by
            rintro _ ⟨i, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (Finset.mem_univ i))
  let w₁ : V → ℝ := fun u ↦ if u = y₀ then t₀ else if h : ∃ i, p i = u then α h.choose else 0
  have hw₁_pos : ∀ u ∈ T₁, 0 < w₁ u := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huS
    · simp [w₁, ht₀_pos]
    · have hne : u ≠ y₀ := fun h ↦ hy₀_not_S₁ (h ▸ huS)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS
      have hex : ∃ j, p j = p i := ⟨i, rfl⟩
      simp only [w₁, hne, ↓reduceIte, hex, ↓reduceDIte]
      exact hα_pos hex.choose
  have hw₁_sum0 : ∑ u ∈ T₁, w₁ u • u = 0 := by
    rw [Finset.sum_insert hy₀_not_S₁, show w₁ y₀ = t₀ by simp [w₁]]
    have hw₁_S₁ : ∑ u ∈ S₁, w₁ u • u = ∑ i, α i • p i := by
      rw [Finset.sum_image (fun i _ j _ hij ↦ hp_lin.injective hij)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : p i ≠ y₀ := fun h ↦ hy₀_not_S₁ (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
      have hex : ∃ j, p j = p i := ⟨i, rfl⟩
      simp [w₁, hne, hex, hp_lin.injective hex.choose_spec]
    rw [hw₁_S₁, hα_eq]
    simp [z]
  exact ⟨T₁, ⟨y₀, Finset.mem_insert_self _ _⟩, hT₁_sub, hm_pos.trans hW₁_dim,
    by rw [Finset.card_insert_of_notMem hy₀_not_S₁, hS₁_card]; omega, w₁, hw₁_pos, hw₁_sum0⟩

private lemma steinitz_euclidean_pos_span (d : ℕ) (hd1 : 1 ≤ d)
    (Y : Finset (EuclideanSpace ℝ (Fin d)))
    (h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.Nonempty ∧
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Y : Set (EuclideanSpace ℝ (Fin d))) ∧
      T.card ≤ 2 * d ∧
      Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = ⊤ ∧
      ∃ w : EuclideanSpace ℝ (Fin d) → ℝ, (∀ u ∈ T, 0 < w u) ∧ ∑ u ∈ T, w u • u = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  classical
  have hd_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨T₁, hT₁_ne, hT₁_sub, hW₁_pos, hT₁_card, w₁, hw₁_pos, hw₁_sum0⟩ :=
    exists_steinitz_base_step h0_int
  set W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (T₁ : Set (EuclideanSpace ℝ (Fin d)))
  by_cases hW₁_top : W₁ = ⊤
  · have hW₁_eq_d : Module.finrank ℝ W₁ = d := by rw [hW₁_top, finrank_top, hd_fin]
    exact ⟨T₁, hT₁_ne, hT₁_sub, by omega, hW₁_top, w₁, hw₁_pos, hw₁_sum0⟩
  · let q := Module.finrank ℝ (EuclideanSpace ℝ (Fin d) ⧸ W₁)
    have hdim_add : q + Module.finrank ℝ W₁ = d :=
      (Submodule.finrank_quotient_add_finrank W₁).trans hd_fin
    have hW₁_lt : Module.finrank ℝ W₁ < d :=
      (Submodule.finrank_lt hW₁_top).trans_eq hd_fin
    have hq_pos : 1 ≤ q := by omega
    have hq_lt : q < d := by omega
    let e : (EuclideanSpace ℝ (Fin d) ⧸ W₁) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin q) :=
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d) ⧸ W₁)).equivFun.trans
        (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearEquiv
    let π_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) := e.toLinearMap.comp W₁.mkQ
    let π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q) := π_lin.toContinuousLinearMap
    have hπ_open : IsOpenMap π :=
      π.isOpenMap_of_finiteDimensional (e.surjective.comp W₁.mkQ_surjective)
    let Y' : Finset (EuclideanSpace ℝ (Fin q)) := Y.image π
    have h0_int' : (0 : EuclideanSpace ℝ (Fin q)) ∈
        interior (convexHull ℝ (Y' : Set (EuclideanSpace ℝ (Fin q)))) := by
      have hconv_img : convexHull ℝ (Y' : Set _) = π '' P := by
        rw [Finset.coe_image]; exact (π_lin.image_convexHull (Y : Set _)).symm
      rw [hconv_img]
      exact (hπ_open.image_interior_subset P) ⟨0, h0_int, map_zero π⟩
    obtain ⟨T₂', -, hT₂'_sub, hT₂'_card, hT₂'_span, w₂', hw₂'_pos, hw₂'_sum0⟩ :=
      ih q hq_lt hq_pos Y' h0_int'
    have hlift : ∀ u' ∈ T₂', ∃ u ∈ Y, π u = u' := fun u' hu' ↦ Finset.mem_image.mp (hT₂'_sub hu')
    let liftFun : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) := fun u' ↦
      if h : u' ∈ T₂' then (hlift u' h).choose else 0
    have hlift_mem : ∀ u' (h : u' ∈ T₂'), liftFun u' ∈ Y := fun u' h ↦ by
      simp only [liftFun, h, ↓reduceDIte]; exact (hlift u' h).choose_spec.1
    have hlift_eq : ∀ u' (h : u' ∈ T₂'), π (liftFun u') = u' := fun u' h ↦ by
      simp only [liftFun, h, ↓reduceDIte]; exact (hlift u' h).choose_spec.2
    let T₂ : Finset (EuclideanSpace ℝ (Fin d)) := T₂'.image liftFun
    have hlift_inj : Set.InjOn liftFun (T₂' : Set (EuclideanSpace ℝ (Fin q))) :=
      fun a ha b hb h ↦ by rw [← hlift_eq a ha, ← hlift_eq b hb, h]
    have hT₂_card : T₂.card = T₂'.card := Finset.card_image_of_injOn hlift_inj
    have hT₂_sub : (T₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (Y : Set (EuclideanSpace ℝ (Fin d))) := fun u hu ↦ by
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      exact hlift_mem u' hu'
    let μ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ if u ∈ T₂ then w₂' (π u) else 0
    have hμ_pos : ∀ u ∈ T₂, 0 < μ u := fun u hu ↦ by
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      simp only [μ, hu, ↓reduceIte, hlift_eq u' hu']
      exact hw₂'_pos u' hu'
    have h_sum_T₂_mem_W₁ : ∑ u ∈ T₂, μ u • u ∈ W₁ := by
      have hπ_zero : π (∑ u ∈ T₂, μ u • u) = 0 := by
        rw [map_sum, Finset.sum_image hlift_inj]
        refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans hw₂'_sum0
        have hmem : liftFun x ∈ T₂ := Finset.mem_image_of_mem liftFun hx
        simp [μ, hmem, map_smul, hlift_eq x hx]
      have hmkQ : W₁.mkQ (∑ u ∈ T₂, μ u • u) = 0 :=
        e.injective ((show e (W₁.mkQ (∑ u ∈ T₂, μ u • u)) = 0 from hπ_zero).trans (map_zero e).symm)
      exact (Submodule.Quotient.mk_eq_zero W₁).mp hmkQ
    obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_weights_of_mem_span hT₁_ne
      hw₁_pos hw₁_sum0 (neg_mem h_sum_T₂_mem_W₁)
    let c' : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ if u ∈ T₁ then c u else 0
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ μ u + c' u
    let T : Finset (EuclideanSpace ℝ (Fin d)) := T₁ ∪ T₂
    have hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Y : Set _) :=
      Finset.coe_union T₁ T₂ ▸ Set.union_subset hT₁_sub hT₂_sub
    have hT_card : T.card ≤ 2 * d := by
      calc T.card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
        _ = T₁.card + T₂'.card := by rw [hT₂_card]
        _ ≤ 2 * Module.finrank ℝ W₁ + 2 * q := add_le_add hT₁_card hT₂'_card
        _ = 2 * d := by omega
    have hw_pos : ∀ u ∈ T, 0 < w u := fun u hu ↦ by
      have hμ_nn : 0 ≤ μ u := by
        by_cases h2 : u ∈ T₂
        · exact (hμ_pos u h2).le
        · simp [μ, h2]
      have hc'_nn : 0 ≤ c' u := by
        by_cases h1 : u ∈ T₁
        · simp only [c', h1, ↓reduceIte]; exact (hc_pos u h1).le
        · simp [c', h1]
      rcases Finset.mem_union.mp hu with h1 | h2
      · have hpos1 : 0 < c' u := by simp only [c', h1, ↓reduceIte]; exact hc_pos u h1
        linarith
      · linarith [hμ_pos u h2]
    have hw_sum0 : ∑ u ∈ T, w u • u = 0 := by
      have h1 : ∑ u ∈ T, μ u • u = ∑ u ∈ T₂, μ u • u :=
        (Finset.sum_subset Finset.subset_union_right fun u _ hu2 ↦ by simp [μ, hu2]).symm
      have h2 : ∑ u ∈ T, c' u • u = ∑ u ∈ T₁, c u • u :=
        (Finset.sum_subset Finset.subset_union_left fun u _ hu1 ↦ by simp [c', hu1]).symm.trans
          (Finset.sum_congr rfl fun u hu1 ↦ by simp [c', hu1])
      calc ∑ u ∈ T, w u • u
          = ∑ u ∈ T, μ u • u + ∑ u ∈ T, c' u • u := by simp [w, add_smul, Finset.sum_add_distrib]
        _ = ∑ u ∈ T₂, μ u • u + ∑ u ∈ T₁, c u • u := by rw [h1, h2]
        _ = 0 := by rw [hc_eq, add_neg_cancel]
    have hT_span : Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_π : π v ∈ Submodule.span ℝ (T₂' : Set (EuclideanSpace ℝ (Fin q))) := by
        rw [hT₂'_span]; trivial
      have hT₂'_img : (T₂' : Set (EuclideanSpace ℝ (Fin q))) = π_lin '' (T₂ : Set _) := by
        ext u'
        simp only [Finset.mem_coe, Set.mem_image]
        refine ⟨fun hu' ↦ ⟨liftFun u', Finset.mem_image_of_mem _ hu', hlift_eq u' hu'⟩, ?_⟩
        rintro ⟨u, hu, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        change π (liftFun x) ∈ T₂'
        rwa [hlift_eq x hx]
      rw [hT₂'_img, ← Submodule.map_span] at hv_π
      obtain ⟨v₂, hv₂_span, hv₂_eq⟩ := Submodule.mem_map.mp hv_π
      have hv_diff_W₁ : v - v₂ ∈ W₁ := by
        have h0 : π_lin (v - v₂) = 0 := by rw [map_sub, hv₂_eq]; exact sub_self (π v)
        exact (Submodule.Quotient.mk_eq_zero W₁).mp (e.injective (by simpa [π_lin] using h0))
      have hv_mem : v - v₂ + v₂ ∈ Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d))) :=
        add_mem
          (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hv_diff_W₁)
          (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hv₂_span)
      rwa [sub_add_cancel] at hv_mem
    exact ⟨T, hT₁_ne.mono Finset.subset_union_left, hT_sub, hT_card, hT_span, w, hw_pos, hw_sum0⟩

end SteinitzHelpers

namespace Convex

section SteinitzInterior

private lemma map_mem_interior_convexHull {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (ψ : F₁ ≃ᴬ[ℝ] F₂) {A : Set F₁} {p : F₁} (hp : p ∈ interior (convexHull ℝ A)) :
    ψ p ∈ interior (convexHull ℝ (ψ '' A)) := by
  have himg : convexHull ℝ (ψ '' A) = ψ '' convexHull ℝ A :=
    (ψ.toAffineEquiv.toAffineMap.image_convexHull A).symm
  rw [himg]
  have h_homeo := ψ.toHomeomorph.image_interior (convexHull ℝ A)
  change ψ p ∈ interior (ψ.toHomeomorph '' convexHull ℝ A)
  rw [← h_homeo]
  exact ⟨p, hp, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Steinitz's Interior Convex-Hull Theorem**: let $E$ be a nontrivial finite-dimensional real
normed vector space of dimension $d = \dim_{\mathbb{R}} E \ge 1$. For every subset $S \subseteq E$
and every point $x \in \mathrm{int}(\mathrm{conv}(S))$, there exists a finite subset $T \subseteq S$
satisfying $|T| \le 2 d$ and $x \in \mathrm{int}(\mathrm{conv}(T))$. -/
theorem steinitz_interior {S : Set E} {x : E} (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ 2 * Module.finrank ℝ E ∧
      x ∈ interior (convexHull ℝ (T : Set E)) := by
  classical
  obtain ⟨X, hX_sub, hxX⟩ := exists_finset_subset_interior_convexHull hx
  let d := Module.finrank ℝ E
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt Module.finrank_pos
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let φ : E ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousAffineEquiv.constVAdd ℝ E (-x)).trans e.toContinuousAffineEquiv
  have hφx : φ x = 0 := by change e (-x +ᵥ x) = 0; simp
  let Y : Finset (EuclideanSpace ℝ (Fin d)) := X.image φ
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa [Y, hφx] using map_mem_interior_convexHull φ hxX
  obtain ⟨T', hT'_ne, hT'_sub, hT'_card, hT'_span, w', hw'_pos, hw'_sum0⟩ :=
    steinitz_euclidean_pos_span d hd1 Y h0_int
  have h0_T' : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (T' : Set (EuclideanSpace ℝ (Fin d)))) :=
    zero_mem_interior_convexHull_of_span_eq_top hT'_ne hT'_span hw'_pos hw'_sum0
  let T : Finset E := T'.image φ.symm
  have hT_sub : (T : Set E) ⊆ S := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp (hT'_sub hu') with ⟨v, hvX, rfl⟩; simpa using hX_sub hvX
  have hx_int : x ∈ interior (convexHull ℝ (T : Set E)) := by
    have hsymm0 : φ.symm 0 = x := by rw [← hφx, φ.symm_apply_apply]
    simpa [T, hsymm0] using map_mem_interior_convexHull φ.symm h0_T'
  exact ⟨T, hT_sub, Finset.card_image_le.trans hT'_card, hx_int⟩

end SteinitzInterior

section CrossPolytope

private noncomputable def crossPolytopeEmbedding (d : ℕ) :
    (Fin d ⊕ Fin d) ↪ EuclideanSpace ℝ (Fin d) where
  toFun := Sum.elim (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))
    (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ))
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (by simpa [eq_comm] using congrArg (fun v : _ ↦ v i) h)
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
      obtain rfl | hij := eq_or_ne i j
      · simp at hi; linarith
      · simp [hij] at hi
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
      obtain rfl | hij := eq_or_ne i j
      · simp at hi; linarith
      · simp [hij] at hi
    · exact congrArg Sum.inr (by simpa [eq_comm] using congrArg (fun v : _ ↦ v i) (neg_inj.mp h))

@[simp]
private lemma crossPolytopeEmbedding_inl (d : ℕ) (i : Fin d) :
    crossPolytopeEmbedding d (Sum.inl i) = EuclideanSpace.single i (1 : ℝ) :=
  rfl

@[simp]
private lemma crossPolytopeEmbedding_inr (d : ℕ) (i : Fin d) :
    crossPolytopeEmbedding d (Sum.inr i) = -EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- The standard cross-polytope vertex set
$S_d = \{e_1, \dots, e_d, -e_1, \dots, -e_d\} \subseteq \mathbb{R}^d$, constructed as the image of
`Fin d ⊕ Fin d` under the canonical embedding sending `Sum.inl i` to $e_i$ and `Sum.inr i` to
$-e_i$. -/
noncomputable def crossPolytopeVertices (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ : Finset (Fin d ⊕ Fin d)).map (crossPolytopeEmbedding d)

/-- Characterization of the underlying set of `Convex.crossPolytopeVertices` as the union of the
ranges of the positive and negative standard basis vectors. -/
theorem crossPolytopeVertices_def (d : ℕ) :
    (crossPolytopeVertices d : Set (EuclideanSpace ℝ (Fin d))) =
      Set.range (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) ∪
        Set.range (fun i : Fin d ↦ -EuclideanSpace.single i (1 : ℝ)) := by
  ext x
  simp [crossPolytopeVertices, Sum.exists]

/-- Membership criterion for `Convex.crossPolytopeVertices`: `x` is a vertex of the standard
cross-polytope in $\mathbb{R}^d$ if and only if $x = \pm e_i$ for some coordinate index `i`. -/
@[simp, grind =]
theorem mem_crossPolytopeVertices {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ crossPolytopeVertices d ↔
      (∃ i : Fin d, EuclideanSpace.single i (1 : ℝ) = x) ∨
        (∃ i : Fin d, -EuclideanSpace.single i (1 : ℝ) = x) := by
  simp [crossPolytopeVertices, Sum.exists]

/-- The standard cross-polytope vertex set in $\mathbb{R}^d$ has cardinality $2 d$. -/
@[simp, grind =]
theorem card_crossPolytopeVertices (d : ℕ) :
    (crossPolytopeVertices d).card = 2 * d := by
  simp [crossPolytopeVertices, two_mul]

/-- For every integer $d \ge 1$, the origin $0 \in \mathbb{R}^d$ lies in the interior of the convex
hull of the cross-polytope vertex set `Convex.crossPolytopeVertices`. -/
theorem zero_mem_interior_convexHull_crossPolytopeVertices {d : ℕ} (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (crossPolytopeVertices d : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, |x i| < (d : ℝ)⁻¹}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| < (d : ℝ)⁻¹} := by
      ext x; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
  have h0_U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := fun _ ↦ by simp [inv_pos.mpr hd_pos]
  refine interior_maximal (fun x hx ↦ ?_) hU_open h0_U
  let v : Fin d ⊕ Fin d → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℝ))
      (fun i ↦ -EuclideanSpace.single i (1 : ℝ))
  let w : Fin d ⊕ Fin d → ℝ :=
    Sum.elim (fun i ↦ (2 * (d : ℝ))⁻¹ + x i / 2)
      (fun i ↦ (2 * (d : ℝ))⁻¹ - x i / 2)
  have hw_nn : ∀ s ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)), 0 ≤ w s := by
    rintro (i | i) _ <;> simp only [w, Sum.elim_inl, Sum.elim_inr]
    · linarith [(abs_lt.mp (hx i)).1, show (2 * (d : ℝ))⁻¹ = (d : ℝ)⁻¹ / 2 by ring]
    · linarith [(abs_lt.mp (hx i)).2, show (2 * (d : ℝ))⁻¹ = (d : ℝ)⁻¹ / 2 by ring]
  have hw_sum1 : ∑ s : Fin d ⊕ Fin d, w s = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    have hcongr : ∑ i : Fin d, (((2 * (d : ℝ))⁻¹ + x i / 2) + ((2 * (d : ℝ))⁻¹ - x i / 2)) =
        ∑ _i : Fin d, (d : ℝ)⁻¹ := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  have hv_mem : ∀ s ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)),
      v s ∈ (crossPolytopeVertices d : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro (i | i) _ <;> simp [v]
  have hcm : Finset.univ.centerMass w v = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum1]
    ext k
    rw [Fintype.sum_sum_type]
    simp [w, v, PiLp.add_apply, Finset.sum_apply, Pi.single_apply]
    ring
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ hw_nn (by rw [hw_sum1]; exact zero_lt_one)
    hv_mem

/-- **Cross-Polytope Sharpness for Steinitz's Theorem**: for every proper subset
$T \subsetneq S_d$ of `Convex.crossPolytopeVertices`, the origin $0 \in \mathbb{R}^d$ does not lie
in $\mathrm{int}(\mathrm{conv}(T))$. -/
theorem zero_notMem_interior_convexHull_of_ssubset_crossPolytopeVertices {d : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T ⊂ crossPolytopeVertices d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉
      interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨v₀, hv₀_mem, hv₀_not⟩ := Finset.exists_of_ssubset hT
  intro h0_int
  have hl_open := mem_interior_iff_mem_nhds.mp h0_int
  have hsep (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (hlv₀ : l v₀ = 1) (hlT : ∀ u ∈ (T : Set (EuclideanSpace ℝ (Fin d))), l u ≤ 0) : False := by
    have hconv_le : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ {x | l x ≤ 0} :=
      convexHull_min hlT ((convex_Iic 0).linear_preimage l.toLinearMap)
    have hg_cont : Continuous (fun t : ℝ ↦ t • v₀) := continuous_id.smul continuous_const
    have hev : ∀ᶠ t : ℝ in 𝓝 0, t • v₀ ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) :=
      (hg_cont.tendsto' 0 0 (zero_smul _ _)).eventually hl_open
    obtain ⟨t, ht_mem, ht_pos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hlt : l (t • v₀) ≤ 0 := hconv_le ht_mem
    rw [map_smul, hlv₀, smul_eq_mul, mul_one] at hlt
    linarith [mem_Ioi.mp ht_pos]
  rcases mem_crossPolytopeVertices.mp hv₀_mem with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine hsep (EuclideanSpace.proj k) (by simp) fun u hu ↦ ?_
    rcases mem_crossPolytopeVertices.mp (hT.subset hu) with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [show i ≠ k from fun h ↦ hv₀_not (h ▸ hu)]
    · by_cases hik : i = k <;> simp [hik]
  · refine hsep (-EuclideanSpace.proj k) (by simp) fun u hu ↦ ?_
    rcases mem_crossPolytopeVertices.mp (hT.subset hu) with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hik : i = k <;> simp [hik]
    · simp [show i ≠ k from fun h ↦ hv₀_not (h ▸ hu)]

end CrossPolytope

/-! ### 3. Kirchberger's Separation Theorem -/

section KirchbergerAlgebraic

variable {𝔽 E : Type*} [Field 𝔽] [LinearOrder 𝔽] [IsStrictOrderedRing 𝔽]
  [AddCommGroup E] [Module 𝔽 E] [FiniteDimensional 𝔽 E]

/-- **Kirchberger's Theorem (Algebraic Convex-Hull Form)**: let $\mathbb{F}$ be an ordered field
and let $E$ be a finite-dimensional $\mathbb{F}$-vector space of dimension
$d = \dim_{\mathbb{F}} E$. Two subsets $A, B \subseteq E$ satisfy
$\mathrm{conv}_{\mathbb{F}}(A) \cap \mathrm{conv}_{\mathbb{F}}(B) = \emptyset$ if and only if
$\mathrm{conv}_{\mathbb{F}}(A_0) \cap \mathrm{conv}_{\mathbb{F}}(B_0) = \emptyset$ for all finite
subsets $A_0 \subseteq A$ and $B_0 \subseteq B$ satisfying $|A_0| + |B_0| \le d + 2$. -/
theorem kirchberger_disjoint_convexHull {A B : Set E} :
    Disjoint (convexHull 𝔽 A) (convexHull 𝔽 B) ↔
      ∀ (A₀ B₀ : Finset E), (A₀ : Set E) ⊆ A → (B₀ : Set E) ⊆ B →
        A₀.card + B₀.card ≤ Module.finrank 𝔽 E + 2 →
        Disjoint (convexHull 𝔽 (A₀ : Set E)) (convexHull 𝔽 (B₀ : Set E)) := by
  refine ⟨fun h A₀ B₀ hA₀ hB₀ _ ↦ h.mono (convexHull_mono hA₀) (convexHull_mono hB₀), ?_⟩
  contrapose!
  intro h_not_disj
  classical
  obtain ⟨p, hpA, hpB⟩ := Set.not_disjoint_iff.mp h_not_disj
  let fA : E →ᵃ[𝔽] E × 𝔽 := AffineMap.prod (AffineMap.id 𝔽 E) (AffineMap.const 𝔽 E 1)
  let fB : E →ᵃ[𝔽] E × 𝔽 := AffineMap.prod (-AffineMap.id 𝔽 E) (AffineMap.const 𝔽 E (-1))
  let LA : Set (E × 𝔽) := fA '' A
  let LB : Set (E × 𝔽) := fB '' B
  have hp_LA : (p, (1 : 𝔽)) ∈ convexHull 𝔽 LA :=
    fA.image_convexHull A ▸ mem_image_of_mem fA hpA
  have hp_LB : (-p, (-1 : 𝔽)) ∈ convexHull 𝔽 LB :=
    fB.image_convexHull B ▸ mem_image_of_mem fB hpB
  have h2_ne : (2 : 𝔽) ≠ 0 := two_ne_zero
  have h0_conv : ((0 : E), (0 : 𝔽)) ∈ convexHull 𝔽 (LA ∪ LB) := by
    have htwo_halves : (2⁻¹ : 𝔽) + 2⁻¹ = 1 := mul_left_cancel₀ h2_ne <| by
      rw [mul_add, mul_inv_cancel₀ h2_ne, mul_one, one_add_one_eq_two]
    have hmid : (2⁻¹ : 𝔽) • (p, (1 : 𝔽)) + (2⁻¹ : 𝔽) • (-p, (-1 : 𝔽)) = (0, 0) := by ext <;> simp
    have hinv_nn : (0 : 𝔽) ≤ 2⁻¹ := inv_nonneg.mpr zero_lt_two.le
    exact hmid ▸ (convex_convexHull 𝔽 (LA ∪ LB)) (convexHull_mono Set.subset_union_left hp_LA)
      (convexHull_mono Set.subset_union_right hp_LB) hinv_nn hinv_nn htwo_halves
  obtain ⟨ι, hι_fin, z, w, hz_sub, hz_aff, hw_pos, hw_sum1, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_conv
  have hcard_ι : Fintype.card ι ≤ Module.finrank 𝔽 E + 2 := by
    calc Fintype.card ι ≤ Module.finrank 𝔽 (vectorSpan 𝔽 (Set.range z)) + 1 :=
          hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank 𝔽 (E × 𝔽) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = Module.finrank 𝔽 E + 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have h1_ne_neg1 : (1 : 𝔽) ≠ -1 := ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans zero_lt_one)
  have hz_cases : ∀ i, ((z i).2 = 1 ∧ (z i).1 ∈ A) ∨ ((z i).2 = -1 ∧ -(z i).1 ∈ B) := fun i ↦ by
    rcases hz_sub (mem_range_self i) with ⟨a, ha, hza⟩ | ⟨b, hb, hzb⟩
    · exact Or.inl ⟨(congrArg Prod.snd hza).symm, congrArg Prod.fst hza ▸ ha⟩
    · have h1 : -b = (z i).1 := congrArg Prod.fst hzb
      exact Or.inr ⟨(congrArg Prod.snd hzb).symm, by rw [← h1, neg_neg]; exact hb⟩
  let IA : Finset ι := Finset.univ.filter (fun i ↦ (z i).2 = 1)
  let IB : Finset ι := Finset.univ.filter (fun i ↦ (z i).2 = -1)
  have hdisj_I : Disjoint IA IB :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1_ne_neg1 (h1.symm.trans h2)
  have hunion_I : IA ∪ IB = Finset.univ := by
    ext i
    simp only [IA, IB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hz_cases i).imp And.left And.left
  let A₀ : Finset E := IA.image (fun i ↦ (z i).1)
  let B₀ : Finset E := IB.image (fun i ↦ -(z i).1)
  have hA₀_sub : (A₀ : Set E) ⊆ A := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rcases hz_cases i with ⟨-, hA⟩ | ⟨h_neg, -⟩
    · exact hA
    · exact False.elim (h1_ne_neg1 ((Finset.mem_filter.mp hi).2.symm.trans h_neg))
  have hB₀_sub : (B₀ : Set E) ⊆ B := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rcases hz_cases i with ⟨h_pos, -⟩ | ⟨-, hB⟩
    · exact False.elim (h1_ne_neg1 (h_pos.symm.trans (Finset.mem_filter.mp hi).2))
    · exact hB
  have hcard_AB : A₀.card + B₀.card ≤ Module.finrank 𝔽 E + 2 := by
    calc A₀.card + B₀.card ≤ IA.card + IB.card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = (IA ∪ IB).card := (Finset.card_union_of_disjoint hdisj_I).symm
      _ = Fintype.card ι := by rw [hunion_I, Finset.card_univ]
      _ ≤ Module.finrank 𝔽 E + 2 := hcard_ι
  have hw_snd : ∑ i ∈ IA, w i - ∑ i ∈ IB, w i = 0 := by
    have h0 : ∑ i, w i * (z i).2 = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hw_eq
    rw [← hunion_I, Finset.sum_union hdisj_I] at h0
    have hIA : ∑ i ∈ IA, w i * (z i).2 = ∑ i ∈ IA, w i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_one]
    have hIB : ∑ i ∈ IB, w i * (z i).2 = -∑ i ∈ IB, w i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_neg_one]
    rwa [hIA, hIB, ← sub_eq_add_neg] at h0
  have hw_sum_split : ∑ i ∈ IA, w i + ∑ i ∈ IB, w i = 1 := by
    rwa [← Finset.sum_union hdisj_I, hunion_I]
  have hw_IA : ∑ i ∈ IA, w i = 2⁻¹ := by
    apply mul_left_cancel₀ h2_ne
    calc 2 * ∑ i ∈ IA, w i = (∑ i ∈ IA, w i + ∑ i ∈ IB, w i) + (∑ i ∈ IA, w i - ∑ i ∈ IB, w i) := by
          ring
      _ = 1 + 0 := by rw [hw_sum_split, hw_snd]
      _ = 2 * 2⁻¹ := by rw [add_zero, mul_inv_cancel₀ h2_ne]
  have hw_IB : ∑ i ∈ IB, w i = 2⁻¹ := by rwa [← sub_eq_zero.mp hw_snd]
  have hw_fst : ∑ i ∈ IA, w i • (z i).1 = ∑ i ∈ IB, w i • (-(z i).1) := by
    have h0 : ∑ i, w i • (z i).1 = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hw_eq
    rw [← hunion_I, Finset.sum_union hdisj_I] at h0
    have hIB_neg : ∑ i ∈ IB, w i • (-(z i).1) = -∑ i ∈ IB, w i • (z i).1 := by
      simp [smul_neg, Finset.sum_neg_distrib]
    rwa [hIB_neg, eq_neg_iff_add_eq_zero]
  let q : E := IA.centerMass w (fun i ↦ (z i).1)
  have hq_A₀ : q ∈ convexHull 𝔽 (A₀ : Set E) :=
    Finset.centerMass_mem_convexHull IA (fun i _ ↦ (hw_pos i).le)
      (by rw [hw_IA]; exact inv_pos.mpr zero_lt_two) (fun _ hi ↦ Finset.mem_image_of_mem _ hi)
  have hq_B₀ : q ∈ convexHull 𝔽 (B₀ : Set E) := by
    have hq_eq : q = IB.centerMass w (fun i ↦ -(z i).1) := by
      simp only [q, Finset.centerMass, hw_IA, hw_IB, hw_fst]
    rw [hq_eq]
    exact Finset.centerMass_mem_convexHull IB (fun i _ ↦ (hw_pos i).le)
      (by rw [hw_IB]; exact inv_pos.mpr zero_lt_two) (fun _ hi ↦ Finset.mem_image_of_mem _ hi)
  exact ⟨A₀, B₀, hA₀_sub, hB₀_sub, hcard_AB, Set.not_disjoint_iff.mpr ⟨q, hq_A₀, hq_B₀⟩⟩

end KirchbergerAlgebraic

section KirchbergerSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma strict_sep_iff_disjoint_convexHull {S U : Set E} (hS : IsCompact S)
    (hU : IsCompact U) :
    (∃ (f : StrongDual ℝ E) (c : ℝ), (∀ a ∈ S, f a < c) ∧ (∀ b ∈ U, c < f b)) ↔
      Disjoint (convexHull ℝ S) (convexHull ℝ U) := by
  refine ⟨?_, fun hdisj ↦ ?_⟩
  · rintro ⟨f, c, hSc, hcU⟩
    rw [Set.disjoint_left]
    intro x hxS hxU
    have hlt : f x < c :=
      convexHull_min (fun a ha ↦ hSc a ha) ((convex_Iio c).linear_preimage f.toLinearMap) hxS
    have hgt : c < f x :=
      convexHull_min (fun b hb ↦ hcU b hb) ((convex_Ioi c).linear_preimage f.toLinearMap) hxU
    linarith
  · obtain ⟨f, u, v, hSu, huv, hvU⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ S) hS.convexHull (convex_convexHull ℝ U) hU.convexHull.isClosed hdisj
    exact ⟨f, (u + v) / 2, fun a ha ↦ by linarith [hSu a (subset_convexHull ℝ S ha)],
      fun b hb ↦ by linarith [hvU b (subset_convexHull ℝ U hb)]⟩

/-- **Kirchberger's Theorem (Strict Hyperplane Separation Form)**: let $E$ be a finite-dimensional
real normed vector space of dimension $d = \dim_{\mathbb{R}} E$, and let $A, B \subseteq E$ be
compact subsets. There exist $f \in E^*$ and $c \in \mathbb{R}$ such that $f(a) < c < f(b)$ for
all $a \in A$ and $b \in B$ if and only if for every finite subset $T \subseteq A \cup B$
satisfying $|T| \le d + 2$, there exist $f_T \in E^*$ and $c_T \in \mathbb{R}$ such that
$f_T(a) < c_T < f_T(b)$ for all $a \in T \cap A$ and $b \in T \cap B$. -/
theorem kirchberger_strict_separation {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    (∃ (f : StrongDual ℝ E) (c : ℝ), (∀ a ∈ A, f a < c) ∧ (∀ b ∈ B, c < f b)) ↔
      ∀ T : Finset E, (T : Set E) ⊆ A ∪ B → T.card ≤ Module.finrank ℝ E + 2 →
        ∃ (f : StrongDual ℝ E) (c : ℝ),
          (∀ a ∈ (T : Set E) ∩ A, f a < c) ∧ (∀ b ∈ (T : Set E) ∩ B, c < f b) := by
  refine ⟨fun ⟨f, c, hAc, hcB⟩ T _ _ ↦ ⟨f, c, fun a ha ↦ hAc a ha.2, fun b hb ↦ hcB b hb.2⟩,
    fun hfin ↦ ?_⟩
  classical
  rw [strict_sep_iff_disjoint_convexHull hA hB, kirchberger_disjoint_convexHull]
  intro A₀ B₀ hA₀ hB₀ hcard
  let T : Finset E := A₀ ∪ B₀
  have hT_sub : (T : Set E) ⊆ A ∪ B := by
    rw [Finset.coe_union]
    exact Set.union_subset_union hA₀ hB₀
  obtain ⟨f, c, hfA, hfB⟩ := hfin T hT_sub ((Finset.card_union_le A₀ B₀).trans hcard)
  have hdisj_T : Disjoint (convexHull ℝ ((T : Set E) ∩ A)) (convexHull ℝ ((T : Set E) ∩ B)) :=
    (strict_sep_iff_disjoint_convexHull (T.finite_toSet.inter_of_left A).isCompact
      (T.finite_toSet.inter_of_left B).isCompact).mp ⟨f, c, hfA, hfB⟩
  exact hdisj_T.mono
    (convexHull_mono (Set.subset_inter (Finset.coe_subset.mpr Finset.subset_union_left) hA₀))
    (convexHull_mono (Set.subset_inter (Finset.coe_subset.mpr Finset.subset_union_right) hB₀))

end KirchbergerSeparation

section KirchbergerSharpness

/-- **Sharpness of Kirchberger's $d + 2$ Bound**: for every integer $d \ge 1$, there exist finite
disjoint subsets $A, B \subseteq \mathbb{R}^d$ with $|A| + |B| = d + 2$ whose convex hulls
intersect, while every pair of subsets $A_0 \subseteq A$, $B_0 \subseteq B$ satisfying
$|A_0| + |B_0| \le d + 1$ can be strictly separated by an affine hyperplane. -/
theorem exists_kirchberger_sharpness {d : ℕ} (hd : 1 ≤ d) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin d)),
      Disjoint A B ∧ A.card + B.card = d + 2 ∧
        ¬ Disjoint (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))))
            (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
        ∀ A₀ ⊆ A, ∀ B₀ ⊆ B, A₀.card + B₀.card ≤ d + 1 →
          ∃ (f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c : ℝ),
            (∀ a ∈ A₀, f a < c) ∧ (∀ b ∈ B₀, c < f b) := by
  classical
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Affine.Simplex.stdEuclideanVertices d
  have hv_aff : AffineIndependent ℝ v := (Affine.Simplex.stdEuclideanSimplex d).independent
  let A : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image v
  have hA_card : A.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hv_aff.injective, Finset.card_univ, Fintype.card_fin]
  let b : EuclideanSpace ℝ (Fin d) := Finset.univ.centroid ℝ v
  let B : Finset (EuclideanSpace ℝ (Fin d)) := {b}
  have hb_int : b ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range v)) :=
    hv_aff.centroid_mem_intrinsicInterior_convexHull
  have hb_not_proper {A₀ : Finset (EuclideanSpace ℝ (Fin d))} (hA₀ : A₀ ⊆ A)
      (hcard_lt : A₀.card < A.card) : b ∉ convexHull ℝ (A₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro hb_mem
    let s : Set (Fin (d + 1)) := v ⁻¹' (A₀ : Set (EuclideanSpace ℝ (Fin d)))
    have hs_sub : (A₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ v '' s := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hA₀ hx)
      exact ⟨i, hx, rfl⟩
    have huniv : s = Set.univ := hv_aff.eq_univ_of_mem_intrinsicInterior_convexHull hb_int
      (convexHull_mono hs_sub hb_mem)
    have hA_sub_A₀ : A ⊆ A₀ := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact show i ∈ s by rw [huniv]; trivial
    exact hcard_lt.not_ge (Finset.card_le_card hA_sub_A₀)
  have hb_not_A : b ∉ A := fun hbA ↦
    hb_not_proper (Finset.singleton_subset_iff.mpr hbA) (by simp [hA_card]; omega)
      (subset_convexHull ℝ _ (Finset.mem_singleton_self b))
  have hb_convA : b ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))) := by
    have hA_coe : (A : Set (EuclideanSpace ℝ (Fin d))) = Set.range v := by simp [A]
    exact hA_coe ▸ intrinsicInterior_subset hb_int
  refine ⟨A, B, Finset.disjoint_singleton_right.mpr hb_not_A, by simp [B, hA_card],
    Set.not_disjoint_iff.mpr ⟨b, hb_convA, subset_convexHull ℝ _ (by simp [B])⟩, ?_⟩
  intro A₀ hA₀ B₀ hB₀ hcard₀
  rcases Finset.subset_singleton_iff.mp hB₀ with rfl | rfl
  · exact ⟨0, 1, fun _ _ ↦ by simp, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩
  · have hb_not_conv := hb_not_proper hA₀ (by simp [hA_card] at hcard₀ ⊢; omega)
    obtain ⟨f, c, hf_lt, hc_lt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (A₀.finite_toSet.isClosed_convexHull ℝ) hb_not_conv
    refine ⟨f, c, fun a ha ↦ hf_lt a (subset_convexHull ℝ _ ha), fun x hx ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact hc_lt

end KirchbergerSharpness

end Convex
